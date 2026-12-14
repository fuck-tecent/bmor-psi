import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

-- The full-band estimates below are adapted from BandSimpleSingleHitLogMass.

open Filter Topology Finset Real
noncomputable section
namespace WideThirteen
def band (N : ℕ) := (Finset.Icc 2 N).filter (fun r => r.Prime ∧ ¬r∣N ∧ N ≤ r^42 ∧ r^24 ≤ N)
def BandSum : Prop :=
  Tendsto (fun N : ℕ => ∑ r ∈ band N, (1:ℝ)/((r:ℝ)-1)) atTop (𝓝 (Real.log (7/4)))
end WideThirteen
end

open Filter Topology Finset Real
open AnalyticNumberTheory.PrimeDistribution
noncomputable section
namespace WideThirteen
namespace Mert

def a (N : ℕ) := (N:ℝ)^(1/42:ℝ)
def b (N : ℕ) := (N:ℝ)^(1/24:ℝ)
def I (N : ℕ) := Nat.primesLE ⌊b N⌋₊ \ Nat.primesLE ⌊a N⌋₊
def T (N : ℕ) := ∑ r ∈ I N, (r:ℝ)⁻¹

theorem atop : Tendsto a atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/42)).comp tendsto_natCast_atTop_atTop

theorem btop : Tendsto b atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp tendsto_natCast_atTop_atTop

theorem apow (N : ℕ) : a N ^ 42 = (N:ℝ) := by
  unfold a
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem bpow (N : ℕ) : b N ^ 24 = (N:ℝ) := by
  unfold b
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem bounds {N : ℕ} (hn : 1 < (N:ℝ)) : a N ≤ b N ∧ b N ≤ N := by
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
  · simpa only [b, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le (show (1/24:ℝ) ≤ 1 by norm_num)

theorem memI {N r : ℕ} (ha : 1 < a N) (hb : a N ≤ b N) :
    r ∈ I N ↔ r.Prime ∧ a N < (r:ℝ) ∧ (r:ℝ) ≤ b N := by
  rw [I, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff (by linarith : 0 ≤ b N),
    Nat.le_floor_iff (by linarith : 0 ≤ a N)]
  grind

theorem terr (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun N => (∑ r ∈ Nat.primesLE ⌊f N⌋₊, (r:ℝ)⁻¹) -
      (Real.log (Real.log (f N)) + meisselMertensConstant)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((Real.tendsto_log_atTop.comp hf).const_div_atTop (2*mertensOneBound))
  filter_upwards [hf.eventually (eventually_ge_atTop 2)] with N hn
  simpa only [Function.comp_apply, sub_zero, Real.norm_eq_abs] using abs_mertens_two_sub_le hn

theorem tlim : Tendsto T atTop (𝓝 (Real.log (7/4))) := by
  have ht := ((terr b btop).sub (terr a atop)).add_const (Real.log (7/4))
  rw [sub_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with N hn
  have hsub : Nat.primesLE ⌊a N⌋₊ ⊆ Nat.primesLE ⌊b N⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans
      (Nat.floor_mono (bounds hn).1), (Nat.mem_primesLE.mp hp).2⟩
  have he : Real.log (Real.log (b N)) - Real.log (Real.log (a N)) = Real.log (7/4) := by
    have hn' : 0 < (N:ℝ) := by linarith
    have hl := Real.log_pos hn
    unfold a b
    rw [Real.log_rpow hn', Real.log_rpow hn', ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  unfold T I
  linarith only [he, Finset.sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) hsub]

theorem miss {N : ℕ} (hn : 1 < (N:ℝ)) (ha : 1 < a N) :
    (I N \ band N).card ≤ 42 := by
  obtain ⟨hab,hbn⟩ := bounds hn
  have hn0 : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith)
  have hsub : I N \ band N ⊆ N.primeFactors := by
    intro r hr
    obtain ⟨hi,hnot⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hp,hl,hu⟩ := (memI ha hab).mp hi
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,hn0.ne'⟩
    by_contra hh
    apply hnot
    have h1 := pow_le_pow_left₀ (show 0 ≤ a N by linarith) hl.le 42
    have h2 := pow_le_pow_left₀ (show 0 ≤ (r:ℝ) by positivity) hu 24
    rw [apow] at h1
    rw [bpow] at h2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, by exact_mod_cast hu.trans hbn⟩,
      hp,hh,by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans (Nat.prod_primeFactors_dvd N)
  apply (pow_le_pow_iff_right₀ ha).mp
  calc
    _ = ∏ _r ∈ I N \ band N, a N := by rw [prod_const]
    _ ≤ ∏ r ∈ I N \ band N, (r:ℝ) :=
      prod_le_prod₀ (fun _ _ => by linarith) (fun r hr =>
        ((memI ha hab).mp (Finset.mem_sdiff.mp hr).1).2.1.le)
    _ ≤ a N ^ 42 := by rw [apow, ← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hn0 hd

theorem memB {N r : ℕ} (ha : 1 < a N) (hb : a N ≤ b N) (hr : r ∈ band N) :
    r.Prime ∧ a N ≤ (r:ℝ) ∧ (r:ℝ) ≤ b N := by
  obtain ⟨_,hp,_,hl,hu⟩ := mem_filter.mp hr
  refine ⟨hp, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ a N) (by positivity : 0 ≤ (r:ℝ))
      (by decide : (42:ℕ) ≠ 0)).mp
    rw [apow]
    exact_mod_cast hl
  · apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (r:ℝ)) (by linarith : 0 ≤ b N)
      (by decide : (24:ℕ) ≠ 0)).mp
    rw [bpow]
    exact_mod_cast hu

theorem extra {N : ℕ} (hn : 1 < (N:ℝ)) (ha : 1 < a N) :
    (band N \ I N).card ≤ 1 := by
  have hab := (bounds hn).1
  have he : ∀ r ∈ band N \ I N, (r:ℝ) = a N := by
    intro r hr
    obtain ⟨hi,hnot⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hp,hl,hu⟩ := memB ha hab hi
    exact le_antisymm (le_of_not_gt (fun h => hnot ((memI ha hab).mpr ⟨hp,h,hu⟩))) hl
  exact card_le_one.mpr fun r hr p hp => by exact_mod_cast (he r hr).trans (he p hp).symm

theorem compare (s t : Finset ℕ) (x : ℝ) (hx : 0 < x)
    (h : ∀ r ∈ s, x ≤ (r:ℝ)) (k : ℕ) (hk : (s \ t).card ≤ k) :
    ∑ r ∈ s, (r:ℝ)⁻¹ ≤ ∑ r ∈ t, (r:ℝ)⁻¹ + (k:ℝ) / x := by
  have hsub : s ⊆ t ∪ (s \ t) := by grind
  calc
    _ ≤ ∑ r ∈ t ∪ (s \ t), (r:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity
    _ = (∑ r ∈ t, (r:ℝ)⁻¹) + ∑ r ∈ s \ t, (r:ℝ)⁻¹ := sum_union (by exact disjoint_left.mpr fun r hr hr' => (Finset.mem_sdiff.mp hr').2 hr)
    _ ≤ (∑ r ∈ t, (r:ℝ)⁻¹) + ∑ _r ∈ s \ t, x⁻¹ := by
      apply add_le_add le_rfl
      exact sum_le_sum fun r hr => by simpa only [one_div] using one_div_le_one_div_of_le hx (h r (Finset.mem_sdiff.mp hr).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))

theorem rawlim : Tendsto (fun N => ∑ r ∈ band N, (r:ℝ)⁻¹) atTop (𝓝 (Real.log (7/4))) := by
  have h1 := tlim.sub (atop.const_div_atTop (42:ℝ))
  have h2 := tlim.add (atop.const_div_atTop (1:ℝ))
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have hn := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))
  have ha := atop.eventually (eventually_gt_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hn,ha] with N hn ha
    have h := compare (I N) (band N) (a N) (by linarith)
      (fun r hr => ((memI ha (bounds hn).1).mp hr).2.1.le) 42 (miss hn ha)
    norm_num only [Nat.cast_ofNat] at h
    exact sub_le_iff_le_add.mpr h
  · filter_upwards [hn,ha] with N hn ha
    simpa only [T, Nat.cast_one] using compare (band N) (I N) (a N) (by linarith)
      (fun r hr => (memB ha (bounds hn).1 hr).2.1) 1 (extra hn ha)

end Mert
open Mert

theorem band_sum : BandSum := by
  have ha' : Tendsto (fun n => a n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [atop.eventually (eventually_ge_atTop (x+1))] with N h using by linarith
  have h2 := rawlim.mul ((ha'.const_div_atTop (1:ℝ)).const_add 1)
  rw [add_zero,mul_one] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' rawlim h2 ?_ ?_
  · filter_upwards with N
    apply sum_le_sum
    intro r hr
    have hp : 2 ≤ (r:ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1.two_le
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · filter_upwards [atop.eventually (eventually_gt_atTop 1),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with N ha hn
    rw [sum_mul]
    apply sum_le_sum
    intro r hr
    have hp := (memB ha (bounds hn).1 hr).2.1
    calc
      _ = (r:ℝ)⁻¹ * (1 + 1 / ((r:ℝ)-1)) := by
        have : 0 < (r:ℝ) := by linarith
        have : 0 < (r:ℝ)-1 := by linarith
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (one_div_le_one_div_of_le (by linarith) (by linarith))) (by positivity)

end WideThirteen
end
namespace WideThirteen
open Finset Real Filter Topology
noncomputable section
def a (r : ℕ) : ℝ := 1 / ((r:ℝ)-1)
def elem (N k : ℕ) : ℝ := ∑ S ∈ (band N).powersetCard k, ∏ r ∈ S, a r

lemma member {N r : ℕ} (hr : r ∈ band N) :
    r.Prime ∧ ¬r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N := (mem_filter.mp hr).2

lemma az {N r : ℕ} (hr : r ∈ band N) : 0 ≤ a r := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast (member hr).1.two_le
  unfold a
  exact div_nonneg zero_le_one (by linarith)

lemma al {N r : ℕ} (hn : 1 < N) (hr : r ∈ band N) : a r ≤ 42 / log N := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast (member hr).1.two_le
  have hl := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ (r:ℝ)^42 by exact_mod_cast (member hr).2.2.1)
  rw [log_pow] at hl
  norm_num at hl
  have hp := log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  rw [a,div_le_div_iff₀ (by linarith) hp]
  linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ) < r)]

lemma mark (N k : ℕ) :
    (∑ S ∈ (band N).powersetCard k, (∏ r ∈ S, a r) * ∑ i ∈ band N \ S, a i) =
      elem N (k+1) * (↑(k+1 : ℕ) : ℝ) := by
  let B := band N
  calc
    _ = ∑ S ∈ B.powersetCard k, ∑ i ∈ B \ S, a i * ∏ r ∈ S, a r := by
      simp only [B,mul_comm _ (∑ _ ∈ _, _), sum_mul]
    _ = ∑ T ∈ B.powersetCard (k+1), ∑ _i ∈ T, ∏ r ∈ T, a r := by
      rw [sum_sigma',sum_sigma']
      refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩)
        (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨S,i⟩ h
        obtain ⟨hS,hi⟩ := mem_sigma.mp h
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h1 hs,
          (card_insert_of_notMem h2).trans (by rw [hc])⟩,mem_insert_self _ _⟩
      · rintro ⟨T,i⟩ h
        obtain ⟨hT,hi⟩ := mem_sigma.mp h
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
          by rw [card_erase_of_mem hi,hc,Nat.add_sub_cancel]⟩,
          Finset.mem_sdiff.mpr ⟨hs hi,notMem_erase _ _⟩⟩
      · rintro ⟨S,i⟩ h
        simp only [erase_insert (Finset.mem_sdiff.mp (mem_sigma.mp h).2).2]
      · rintro ⟨T,i⟩ h
        simp only [insert_erase (mem_sigma.mp h).2]
      · rintro ⟨S,i⟩ h
        exact (prod_insert (Finset.mem_sdiff.mp (mem_sigma.mp h).2).2).symm
    _ = _ := by
      rw [elem,sum_mul]
      refine sum_congr rfl fun T h => ?_
      rw [sum_const,(mem_powersetCard.mp h).2,nsmul_eq_mul,mul_comm]

lemma bracket (N k : ℕ) (hn : 1 < N) :
    elem N k * ((∑ r ∈ band N, a r) - k * (42 / log N)) / (↑(k+1:ℕ) : ℝ) ≤ elem N (k+1) ∧
    elem N (k+1) ≤ elem N k * (∑ r ∈ band N, a r) / (↑(k+1:ℕ) : ℝ) := by
  have hp : (0:ℝ) < (↑(k+1:ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hp,le_div_iff₀ hp,← mark,elem,sum_mul,sum_mul]
  constructor
  · apply sum_le_sum
    intro S h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => az (hs hi))
    rw [sum_sdiff_eq_sub hs]
    apply sub_le_sub_left
    calc
      _ ≤ ∑ _r ∈ S, (42:ℝ) / log N := sum_le_sum fun _ hr => al hn (hs hr)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc]
  · apply sum_le_sum
    intro S h
    have hs := (mem_powersetCard.mp h).1
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => az (hs hi))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ hr _ => az hr)

lemma elem_lim (hB : BandSum) (k : ℕ) :
    Tendsto (fun N => elem N k) atTop (𝓝 (log (7/4)^k / (k.factorial : ℝ))) := by
  change Tendsto (fun N => ∑ r ∈ band N, a r) atTop (𝓝 (log (7/4))) at hB
  induction k with
  | zero => simp [elem]
  | succ k ih =>
    have h0 : Tendsto (fun N : ℕ => 42 / log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 := (ih.mul (hB.sub (h0.const_mul (k:ℝ)))).div_const (↑(k+1:ℕ) : ℝ)
    have h2 := (ih.mul hB).div_const (↑(k+1:ℕ) : ℝ)
    simp only [mul_zero,sub_zero] at h1
    have e : log (7/4)^k / (k.factorial : ℝ) * log (7/4) / (↑(k+1:ℕ) : ℝ) =
        log (7/4)^(k+1) / ((k+1).factorial : ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      ring
    rw [e] at h1 h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
      ((eventually_gt_atTop 1).mono fun N hn => (bracket N k hn).1)
      ((eventually_gt_atTop 1).mono fun N hn => (bracket N k hn).2)
end
end WideThirteen
namespace WideThirteen
def qprod (S : Finset ℕ) := ∏ r ∈ S, r
lemma qgood {S : Finset ℕ} {N : ℕ} (hs : S ⊆ band N) :
    0 < qprod S ∧ N.Coprime (qprod S) ∧ (qprod S).primeFactors = S := by
  have h : ∀ p ∈ S, p.Prime := fun p hp => (member (hs hp)).1
  exact ⟨prod_pos fun _ hp => (h _ hp).pos, Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((h p hp).coprime_iff_not_dvd.mpr (member (hs hp)).2.1).symm, Nat.primeFactors_prod h⟩
end WideThirteen

-- Specialize the Mertens and elementary symmetric sum arguments of
-- BandSimpleSingleHitLogMass to the smaller interval of primes.

open Filter Topology Finset Real
noncomputable section
namespace NarrowThirteen
def band (N : ℕ) := (Finset.Icc 2 N).filter (fun r => r.Prime ∧ ¬r∣N ∧ N ≤ r^25 ∧ r^24 ≤ N)
def BandSum : Prop :=
  Tendsto (fun N : ℕ => ∑ r ∈ band N, (1:ℝ)/((r:ℝ)-1)) atTop (𝓝 (Real.log (25/24)))
end NarrowThirteen
end

open Filter Topology Finset Real
open AnalyticNumberTheory.PrimeDistribution
noncomputable section
namespace NarrowThirteen
namespace Mert

def a (N : ℕ) := (N:ℝ)^(1/25:ℝ)
def b (N : ℕ) := (N:ℝ)^(1/24:ℝ)
def I (N : ℕ) := Nat.primesLE ⌊b N⌋₊ \ Nat.primesLE ⌊a N⌋₊
def T (N : ℕ) := ∑ r ∈ I N, (r:ℝ)⁻¹

theorem atop : Tendsto a atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/25)).comp tendsto_natCast_atTop_atTop

theorem btop : Tendsto b atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp tendsto_natCast_atTop_atTop

theorem apow (N : ℕ) : a N ^ 25 = (N:ℝ) := by
  unfold a
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem bpow (N : ℕ) : b N ^ 24 = (N:ℝ) := by
  unfold b
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem bounds {N : ℕ} (hn : 1 < (N:ℝ)) : a N ≤ b N ∧ b N ≤ N := by
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
  · simpa only [b, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le (show (1/24:ℝ) ≤ 1 by norm_num)

theorem memI {N r : ℕ} (ha : 1 < a N) (hb : a N ≤ b N) :
    r ∈ I N ↔ r.Prime ∧ a N < (r:ℝ) ∧ (r:ℝ) ≤ b N := by
  rw [I, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff (by linarith : 0 ≤ b N),
    Nat.le_floor_iff (by linarith : 0 ≤ a N)]
  grind

theorem terr (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun N => (∑ r ∈ Nat.primesLE ⌊f N⌋₊, (r:ℝ)⁻¹) -
      (Real.log (Real.log (f N)) + meisselMertensConstant)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((Real.tendsto_log_atTop.comp hf).const_div_atTop (2*mertensOneBound))
  filter_upwards [hf.eventually (eventually_ge_atTop 2)] with N hn
  simpa only [Function.comp_apply, sub_zero, Real.norm_eq_abs] using abs_mertens_two_sub_le hn

theorem tlim : Tendsto T atTop (𝓝 (Real.log (25/24))) := by
  have ht := ((terr b btop).sub (terr a atop)).add_const (Real.log (25/24))
  rw [sub_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with N hn
  have hsub : Nat.primesLE ⌊a N⌋₊ ⊆ Nat.primesLE ⌊b N⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans
      (Nat.floor_mono (bounds hn).1), (Nat.mem_primesLE.mp hp).2⟩
  have he : Real.log (Real.log (b N)) - Real.log (Real.log (a N)) = Real.log (25/24) := by
    have hn' : 0 < (N:ℝ) := by linarith
    have hl := Real.log_pos hn
    unfold a b
    rw [Real.log_rpow hn', Real.log_rpow hn', ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  unfold T I
  linarith only [he, Finset.sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) hsub]

theorem miss {N : ℕ} (hn : 1 < (N:ℝ)) (ha : 1 < a N) :
    (I N \ band N).card ≤ 25 := by
  obtain ⟨hab,hbn⟩ := bounds hn
  have hn0 : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith)
  have hsub : I N \ band N ⊆ N.primeFactors := by
    intro r hr
    obtain ⟨hi,hnot⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hp,hl,hu⟩ := (memI ha hab).mp hi
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,hn0.ne'⟩
    by_contra hh
    apply hnot
    have h1 := pow_le_pow_left₀ (show 0 ≤ a N by linarith) hl.le 25
    have h2 := pow_le_pow_left₀ (show 0 ≤ (r:ℝ) by positivity) hu 24
    rw [apow] at h1
    rw [bpow] at h2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, by exact_mod_cast hu.trans hbn⟩,
      hp,hh,by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans (Nat.prod_primeFactors_dvd N)
  apply (pow_le_pow_iff_right₀ ha).mp
  calc
    _ = ∏ _r ∈ I N \ band N, a N := by rw [prod_const]
    _ ≤ ∏ r ∈ I N \ band N, (r:ℝ) :=
      prod_le_prod₀ (fun _ _ => by linarith) (fun r hr =>
        ((memI ha hab).mp (Finset.mem_sdiff.mp hr).1).2.1.le)
    _ ≤ a N ^ 25 := by rw [apow, ← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hn0 hd

theorem memB {N r : ℕ} (ha : 1 < a N) (hb : a N ≤ b N) (hr : r ∈ band N) :
    r.Prime ∧ a N ≤ (r:ℝ) ∧ (r:ℝ) ≤ b N := by
  obtain ⟨_,hp,_,hl,hu⟩ := mem_filter.mp hr
  refine ⟨hp, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ a N) (by positivity : 0 ≤ (r:ℝ))
      (by decide : (25:ℕ) ≠ 0)).mp
    rw [apow]
    exact_mod_cast hl
  · apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (r:ℝ)) (by linarith : 0 ≤ b N)
      (by decide : (24:ℕ) ≠ 0)).mp
    rw [bpow]
    exact_mod_cast hu

theorem extra {N : ℕ} (hn : 1 < (N:ℝ)) (ha : 1 < a N) :
    (band N \ I N).card ≤ 1 := by
  have hab := (bounds hn).1
  have he : ∀ r ∈ band N \ I N, (r:ℝ) = a N := by
    intro r hr
    obtain ⟨hi,hnot⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hp,hl,hu⟩ := memB ha hab hi
    exact le_antisymm (le_of_not_gt (fun h => hnot ((memI ha hab).mpr ⟨hp,h,hu⟩))) hl
  exact card_le_one.mpr fun r hr p hp => by exact_mod_cast (he r hr).trans (he p hp).symm

theorem compare (s t : Finset ℕ) (x : ℝ) (hx : 0 < x)
    (h : ∀ r ∈ s, x ≤ (r:ℝ)) (k : ℕ) (hk : (s \ t).card ≤ k) :
    ∑ r ∈ s, (r:ℝ)⁻¹ ≤ ∑ r ∈ t, (r:ℝ)⁻¹ + (k:ℝ) / x := by
  have hsub : s ⊆ t ∪ (s \ t) := by grind
  calc
    _ ≤ ∑ r ∈ t ∪ (s \ t), (r:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity
    _ = (∑ r ∈ t, (r:ℝ)⁻¹) + ∑ r ∈ s \ t, (r:ℝ)⁻¹ := sum_union (by exact disjoint_left.mpr fun r hr hr' => (Finset.mem_sdiff.mp hr').2 hr)
    _ ≤ (∑ r ∈ t, (r:ℝ)⁻¹) + ∑ _r ∈ s \ t, x⁻¹ := by
      apply add_le_add le_rfl
      exact sum_le_sum fun r hr => by simpa only [one_div] using one_div_le_one_div_of_le hx (h r (Finset.mem_sdiff.mp hr).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))

theorem rawlim : Tendsto (fun N => ∑ r ∈ band N, (r:ℝ)⁻¹) atTop (𝓝 (Real.log (25/24))) := by
  have h1 := tlim.sub (atop.const_div_atTop (25:ℝ))
  have h2 := tlim.add (atop.const_div_atTop (1:ℝ))
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have hn := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))
  have ha := atop.eventually (eventually_gt_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hn,ha] with N hn ha
    have h := compare (I N) (band N) (a N) (by linarith)
      (fun r hr => ((memI ha (bounds hn).1).mp hr).2.1.le) 25 (miss hn ha)
    norm_num only [Nat.cast_ofNat] at h
    exact sub_le_iff_le_add.mpr h
  · filter_upwards [hn,ha] with N hn ha
    simpa only [T, Nat.cast_one] using compare (band N) (I N) (a N) (by linarith)
      (fun r hr => (memB ha (bounds hn).1 hr).2.1) 1 (extra hn ha)

end Mert
open Mert

theorem band_sum : BandSum := by
  have ha' : Tendsto (fun n => a n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [atop.eventually (eventually_ge_atTop (x+1))] with N h using by linarith
  have h2 := rawlim.mul ((ha'.const_div_atTop (1:ℝ)).const_add 1)
  rw [add_zero,mul_one] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' rawlim h2 ?_ ?_
  · filter_upwards with N
    apply sum_le_sum
    intro r hr
    have hp : 2 ≤ (r:ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1.two_le
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · filter_upwards [atop.eventually (eventually_gt_atTop 1),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with N ha hn
    rw [sum_mul]
    apply sum_le_sum
    intro r hr
    have hp := (memB ha (bounds hn).1 hr).2.1
    calc
      _ = (r:ℝ)⁻¹ * (1 + 1 / ((r:ℝ)-1)) := by
        have : 0 < (r:ℝ) := by linarith
        have : 0 < (r:ℝ)-1 := by linarith
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (one_div_le_one_div_of_le (by linarith) (by linarith))) (by positivity)

end NarrowThirteen
end
namespace NarrowThirteen
open Finset Real Filter Topology
noncomputable section
def a (r : ℕ) : ℝ := 1 / ((r:ℝ)-1)
def elem (N k : ℕ) : ℝ := ∑ S ∈ (band N).powersetCard k, ∏ r ∈ S, a r

lemma member {N r : ℕ} (hr : r ∈ band N) :
    r.Prime ∧ ¬r ∣ N ∧ N ≤ r^25 ∧ r^24 ≤ N := (mem_filter.mp hr).2

lemma az {N r : ℕ} (hr : r ∈ band N) : 0 ≤ a r := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast (member hr).1.two_le
  unfold a
  exact div_nonneg zero_le_one (by linarith)

lemma al {N r : ℕ} (hn : 1 < N) (hr : r ∈ band N) : a r ≤ 25 / log N := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast (member hr).1.two_le
  have hl := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ (r:ℝ)^25 by exact_mod_cast (member hr).2.2.1)
  rw [log_pow] at hl
  norm_num at hl
  have hp := log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  rw [a,div_le_div_iff₀ (by linarith) hp]
  linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ) < r)]

lemma mark (N k : ℕ) :
    (∑ S ∈ (band N).powersetCard k, (∏ r ∈ S, a r) * ∑ i ∈ band N \ S, a i) =
      elem N (k+1) * (↑(k+1 : ℕ) : ℝ) := by
  let B := band N
  calc
    _ = ∑ S ∈ B.powersetCard k, ∑ i ∈ B \ S, a i * ∏ r ∈ S, a r := by
      simp only [B,mul_comm _ (∑ _ ∈ _, _), sum_mul]
    _ = ∑ T ∈ B.powersetCard (k+1), ∑ _i ∈ T, ∏ r ∈ T, a r := by
      rw [sum_sigma',sum_sigma']
      refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩)
        (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨S,i⟩ h
        obtain ⟨hS,hi⟩ := mem_sigma.mp h
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h1 hs,
          (card_insert_of_notMem h2).trans (by rw [hc])⟩,mem_insert_self _ _⟩
      · rintro ⟨T,i⟩ h
        obtain ⟨hT,hi⟩ := mem_sigma.mp h
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
          by rw [card_erase_of_mem hi,hc,Nat.add_sub_cancel]⟩,
          Finset.mem_sdiff.mpr ⟨hs hi,notMem_erase _ _⟩⟩
      · rintro ⟨S,i⟩ h
        simp only [erase_insert (Finset.mem_sdiff.mp (mem_sigma.mp h).2).2]
      · rintro ⟨T,i⟩ h
        simp only [insert_erase (mem_sigma.mp h).2]
      · rintro ⟨S,i⟩ h
        exact (prod_insert (Finset.mem_sdiff.mp (mem_sigma.mp h).2).2).symm
    _ = _ := by
      rw [elem,sum_mul]
      refine sum_congr rfl fun T h => ?_
      rw [sum_const,(mem_powersetCard.mp h).2,nsmul_eq_mul,mul_comm]

lemma bracket (N k : ℕ) (hn : 1 < N) :
    elem N k * ((∑ r ∈ band N, a r) - k * (25 / log N)) / (↑(k+1:ℕ) : ℝ) ≤ elem N (k+1) ∧
    elem N (k+1) ≤ elem N k * (∑ r ∈ band N, a r) / (↑(k+1:ℕ) : ℝ) := by
  have hp : (0:ℝ) < (↑(k+1:ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hp,le_div_iff₀ hp,← mark,elem,sum_mul,sum_mul]
  constructor
  · apply sum_le_sum
    intro S h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => az (hs hi))
    rw [sum_sdiff_eq_sub hs]
    apply sub_le_sub_left
    calc
      _ ≤ ∑ _r ∈ S, (25:ℝ) / log N := sum_le_sum fun _ hr => al hn (hs hr)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc]
  · apply sum_le_sum
    intro S h
    have hs := (mem_powersetCard.mp h).1
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => az (hs hi))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ hr _ => az hr)

lemma elem_lim (hB : BandSum) (k : ℕ) :
    Tendsto (fun N => elem N k) atTop (𝓝 (log (25/24)^k / (k.factorial : ℝ))) := by
  change Tendsto (fun N => ∑ r ∈ band N, a r) atTop (𝓝 (log (25/24))) at hB
  induction k with
  | zero => simp [elem]
  | succ k ih =>
    have h0 : Tendsto (fun N : ℕ => 25 / log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 := (ih.mul (hB.sub (h0.const_mul (k:ℝ)))).div_const (↑(k+1:ℕ) : ℝ)
    have h2 := (ih.mul hB).div_const (↑(k+1:ℕ) : ℝ)
    simp only [mul_zero,sub_zero] at h1
    have e : log (25/24)^k / (k.factorial : ℝ) * log (25/24) / (↑(k+1:ℕ) : ℝ) =
        log (25/24)^(k+1) / ((k+1).factorial : ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      ring
    rw [e] at h1 h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
      ((eventually_gt_atTop 1).mono fun N hn => (bracket N k hn).1)
      ((eventually_gt_atTop 1).mono fun N hn => (bracket N k hn).2)
end
end NarrowThirteen

namespace NarrowThirteen
noncomputable section
def weight (S : Finset ℕ) : ℝ := 1 / ((S.prod id).totient : ℝ)

lemma included (N : ℕ) : band N ⊆ WideThirteen.band N := by
  intro r hr
  obtain ⟨hp, hd, hl, hu⟩ := member hr
  exact mem_filter.mpr ⟨(mem_filter.mp hr).1, hp, hd,
    hl.trans (Nat.pow_le_pow_right hp.pos (by decide : 25 ≤ 42)), hu⟩

lemma weight_eq {N : ℕ} {S : Finset ℕ} (hs : S ⊆ WideThirteen.band N) :
    weight S = ∏ i ∈ S, WideThirteen.a i := by
  obtain ⟨hp,_,hf⟩ := WideThirteen.qgood hs
  change 1 / ((WideThirteen.qprod S).totient : ℝ) = _
  rw [Nat.totient_eq_div_primeFactors_mul,hf,show (∏ i ∈ S, i) = WideThirteen.qprod S from rfl,
    Nat.div_self hp,one_mul,Nat.cast_prod,one_div,←prod_inv_distrib]
  apply prod_congr rfl
  intro i hi
  rw [WideThirteen.a,one_div,Nat.cast_sub (WideThirteen.member (hs hi)).1.one_le,Nat.cast_one]

lemma large {N : ℕ} (hn : 1 < N) {S : Finset ℕ} (hs : S ∈ (band N).powersetCard 13) :
    (N:ℝ) ^ (1/2 + 1/100 : ℝ) < (S.prod id : ℕ) := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
  have h : N ^ 13 ≤ (S.prod id)^25 := by
    calc
      N ^ 13 = ∏ _i ∈ S, N := by rw [prod_const,hcard]
      _ ≤ ∏ i ∈ S, i^25 := prod_le_prod fun i hi => (member (hsub hi)).2.2.1
      _ = (S.prod id)^25 := by rw [← prod_pow]; rfl
  have hN : 1 < (N:ℝ) := by exact_mod_cast hn
  apply lt_of_not_ge
  intro he
  have hu := pow_le_pow_left₀ (by positivity) he 25
  rw [← Real.rpow_mul_natCast (by positivity)] at hu
  have hlt : (N:ℝ) ^ ((1/2 + 1/100 : ℝ) * (↑(25:ℕ) : ℝ)) < (N:ℝ)^13 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
  exact (not_lt_of_ge (show (N:ℝ)^13 ≤ ((S.prod id:ℕ):ℝ)^25 by exact_mod_cast h)) (hu.trans_lt hlt)

lemma total (N : ℕ) :
    (∑ S ∈ (WideThirteen.band N).powersetCard 13, weight S) = WideThirteen.elem N 13 :=
  sum_congr rfl fun _ hs => weight_eq (mem_powersetCard.mp hs).1

lemma partial_bound {N : ℕ} (hn : 1 < N) :
    elem N 13 ≤ ∑ S ∈ ((WideThirteen.band N).powersetCard 13).filter
      (fun S => (N:ℝ) ^ (1/2 + 1/100 : ℝ) < ((S.prod id:ℕ):ℝ)), weight S := by
  have hsub : ∀ S ∈ (band N).powersetCard 13, S ⊆ WideThirteen.band N :=
    fun _ hs => (mem_powersetCard.mp hs).1.trans (included N)
  calc
    elem N 13 = ∑ S ∈ (band N).powersetCard 13, weight S := by
      symm
      exact sum_congr rfl fun S hs => weight_eq (hsub S hs)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro S hs
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub S hs, (mem_powersetCard.mp hs).2⟩,
          large hn hs⟩
      · intro S _ _
        unfold weight
        positivity

end
end NarrowThirteen

open NarrowThirteen



theorem Conjectures.Goldbach.RedThirteenthBandMassOverHalf : (by
  classical
  exact
    let R := fun N : ℕ => (Finset.Icc 2 N).filter fun r =>
      Nat.Prime r ∧ ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N

    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let F := (R N).powersetCard 13
      let w := fun T : Finset ℕ => 1 / (Nat.totient (T.prod id) : ℝ)
      let M := ∑ T ∈ F, w T
      0 < M ∧ c*M ≤ ∑ T ∈ F.filter (fun T => (N:ℝ)^(1/2+κ) < ((T.prod id:ℕ):ℝ)), w T) := by
  let l : ℝ := log (25/24)^13 / (↑(Nat.factorial 13) : ℝ)
  let u : ℝ := log (7/4)^13 / (↑(Nat.factorial 13) : ℝ)
  have hl : 0 < l := div_pos (pow_pos (Real.log_pos (by norm_num)) _) (by positivity)
  have hu : 0 < u := div_pos (pow_pos (Real.log_pos (by norm_num)) _) (by positivity)
  have h1 : Tendsto (fun N => elem N 13) atTop (𝓝 l) := elem_lim band_sum 13
  have h2 : Tendsto (fun N => WideThirteen.elem N 13) atTop (𝓝 u) :=
    WideThirteen.elem_lim WideThirteen.band_sum 13
  refine ⟨1/100, (l/2)/(2*u), by norm_num, by positivity, ?_⟩
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop 1, h1.eventually (lt_mem_nhds (show l/2 < l by linarith)),
    h2.eventually (lt_mem_nhds hu), h2.eventually (gt_mem_nhds (show u < 2*u by linarith))] with N hn hL hU hU'
  change 0 < (∑ S ∈ (WideThirteen.band N).powersetCard 13, weight S) ∧
    (l/2)/(2*u) * (∑ S ∈ (WideThirteen.band N).powersetCard 13, weight S) ≤ _
  rw [total]
  refine ⟨hU, le_trans ?_ (partial_bound hn)⟩
  calc
    _ ≤ (l/2)/(2*u) * (2*u) := mul_le_mul_of_nonneg_left (le_of_lt hU') (by positivity)
    _ = l/2 := div_mul_cancel₀ _ (by positivity)
    _ ≤ _ := le_of_lt hL
