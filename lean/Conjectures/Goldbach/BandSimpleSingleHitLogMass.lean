import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

open Filter Topology Finset Real
noncomputable section
namespace BandPrime
def band (N : ℕ) := (Finset.Icc 2 N).filter (fun r => r.Prime ∧ ¬r∣N ∧ N ≤ r^42 ∧ r^24 ≤ N)
def BandSum : Prop :=
  Tendsto (fun N : ℕ => ∑ r ∈ band N, (1:ℝ)/((r:ℝ)-1)) atTop (𝓝 (Real.log (7/4)))
end BandPrime
end

open Filter Topology Finset Real
open AnalyticNumberTheory.PrimeDistribution
noncomputable section
namespace BandPrime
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

end BandPrime
end

noncomputable section
namespace BandPrime
open Filter Topology Finset ArithmeticFunction Real

def primes (N : ℕ) := (Ioc (N/4) (2*(N/4))).filter Nat.Prime
def ap (N q : ℕ) := ∑ p ∈ (primes N).filter (fun p => p % q = N % q), Real.log p
def psi (N q X : ℕ) :=
  ∑ p ∈ (range (X+1)).filter (fun p => p % q = N % q), vonMangoldt p

lemma pp (N q : ℕ) (hN : 1 ≤ N) :
    |(psi N q (2*(N/4)) - psi N q (N/4)) - ap N q| ≤ 2 * √(N:ℝ) * Real.log N := by
  let T := (Ioc (N/4) (2*(N/4))).filter (fun p => p % q = N % q)
  have hT : T = ((range (2*(N/4)+1)).filter (fun p => p % q = N % q)) \
      ((range (N/4+1)).filter (fun p => p % q = N % q)) := by
    ext p
    simp only [T,mem_filter,mem_Ioc,Finset.mem_sdiff,mem_range]
    omega
  have hs : (range (N/4+1)).filter (fun p => p % q = N % q) ⊆
      (range (2*(N/4)+1)).filter (fun p => p % q = N % q) :=
    filter_subset_filter _ (range_mono (by omega))
  have hab : (primes N).filter (fun p => p % q = N % q) = T.filter Nat.Prime := by
    ext p
    simp only [primes,T,mem_filter]
    tauto
  have ht : (∑ p ∈ T, vonMangoldt p) = psi N q (2*(N/4)) - psi N q (N/4) := by
    rw [hT,sum_sdiff_eq_sub hs]
    rfl
  rw [← ht,ap,hab,←sum_filter_add_sum_filter_not T Nat.Prime vonMangoldt]
  have he : ∑ p ∈ T.filter Nat.Prime, vonMangoldt p = ∑ p ∈ T.filter Nat.Prime, Real.log p :=
    sum_congr rfl fun p hp => vonMangoldt_apply_prime (mem_filter.mp hp).2
  rw [he,add_sub_cancel_left,abs_of_nonneg (sum_nonneg fun _ _ => by simp)]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x := N) (by exact_mod_cast hN))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hu,hp⟩ := mem_filter.mp hp
    have h := mem_Ioc.mp (mem_filter.mp hu).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hp⟩
  · intros; simp

lemma logSq {N q X : ℕ} (hn : 2 ≤ N) (hq : 0 < q) (hq' : q ≤ N) (hx : 2 ≤ X) (hx' : X ≤ N) :
    Real.log (2 * (q:ℝ) * (X:ℝ)) ^ 2 ≤ 9 * Real.log (N:ℝ) ^ 2 := by
  have a : (2:ℝ) ≤ N := by exact_mod_cast hn
  have b : (1:ℝ) ≤ q := by exact_mod_cast hq
  have c : (2:ℝ) ≤ X := by exact_mod_cast hx
  have d : 0 ≤ Real.log (2 * (q:ℝ) * (X:ℝ)) := log_nonneg (by nlinarith)
  have h : 2 * (q:ℝ) * (X:ℝ) ≤ (N:ℝ)^3 := by
    rw [show (N:ℝ)^3 = N*N*(N:ℝ) by ring]
    gcongr
  have hh := log_le_log (by positivity) h
  rw [log_pow] at hh
  norm_num at hh
  nlinarith

theorem ap_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N → N.Coprime q →
      |ap N q - (↑(N/4 : ℕ) : ℝ) / q.totient| ≤ C * √(N:ℝ) * Real.log N ^ 2 := by
  obtain ⟨D,hD,hg⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨18*D+2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 8,((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1))] with N hN hlog
  change 1 ≤ Real.log (N:ℝ) at hlog
  intro q hq hqn hcop
  have bound (X : ℕ) (hX : 2 ≤ X) (hX' : X ≤ N) :
      |psi N q X - X/(q.totient:ℝ)| ≤ D * √(N:ℝ) * (9 * Real.log N ^ 2) := by
    refine (hg q N X hq hcop hX).trans ?_
    apply mul_le_mul _ (logSq (by omega) hq hqn hX hX') (sq_nonneg _) (by positivity)
    gcongr
  have h1 := abs_le.mp (bound (N/4) (by omega) (by omega))
  have h2 := abs_le.mp (bound (2*(N/4)) (by omega) (by omega))
  have h3 := abs_le.mp (pp N q (by omega))
  push_cast at h2
  rw [mul_div_assoc] at h2
  have h4 := mul_le_mul_of_nonneg_left (show Real.log (N:ℝ) ≤ Real.log N ^ 2 by nlinarith)
    (sqrt_nonneg (N:ℝ))
  rw [abs_le]
  constructor <;> linarith
end BandPrime
end

namespace BandPrime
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
end BandPrime

noncomputable section
namespace BandPrime
open Filter Finset Real Topology
def factors (N p : ℕ) := (N-p).primeFactors.filter fun r =>
  ¬r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N
def mom (N j : ℕ) := ∑ p ∈ primes N, log p * ((factors N p).card.choose j : ℝ)
def qprod (S : Finset ℕ) := ∏ r ∈ S, r

lemma inband (N p : ℕ) : factors N p ⊆ band N := by
  intro r hr
  obtain ⟨h,h'⟩ := mem_filter.mp hr
  have hp := Nat.prime_of_mem_primeFactors h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_mem_primeFactors h).trans
    (Nat.sub_le _ _)⟩,hp,h'⟩

lemma qgood {S : Finset ℕ} {N : ℕ} (hs : S ⊆ band N) :
    0 < qprod S ∧ N.Coprime (qprod S) ∧ (qprod S).primeFactors = S := by
  have h : ∀ p ∈ S, p.Prime := fun p hp => (member (hs hp)).1
  exact ⟨prod_pos fun _ hp => (h _ hp).pos, Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((h p hp).coprime_iff_not_dvd.mpr (member (hs hp)).2.1).symm, Nat.primeFactors_prod h⟩

lemma eql {S : Finset ℕ} {N p : ℕ} (hp : p < N) (hs : S ⊆ band N) :
    S ⊆ factors N p ↔ p % qprod S = N % qprod S := by
  rw [show (p % qprod S = N % qprod S) ↔ qprod S ∣ N-p from Nat.modEq_iff_dvd' hp.le]
  have hd : (∏ r ∈ (qprod S).primeFactors, r) ∣ N-p ↔ (qprod S).primeFactors ⊆ (N-p).primeFactors :=
    Nat.prod_primeFactors_dvd_iff (by omega)
  rw [(qgood hs).2.2] at hd
  rw [qprod,hd]
  exact ⟨fun h _ hr => (mem_filter.mp (h hr)).1,fun h _ hr =>
    mem_filter.mpr ⟨h hr,(member (hs hr)).2⟩⟩

lemma expand (N j : ℕ) (_hn : 0 < N) :
    mom N j = ∑ S ∈ (band N).powersetCard j, ap N (qprod S) := by
  unfold ap mom
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p < N := by
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    omega
  have he : ((band N).powersetCard j).filter (fun S => p % qprod S = N % qprod S) =
      (factors N p).powersetCard j := by
    ext S
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    exact ⟨fun h => ⟨(eql hp' h.1.1).mpr h.2,h.1.2⟩,fun h =>
      ⟨⟨h.1.trans (inband N p),h.2⟩,(eql hp' (h.1.trans (inband N p))).mp h.1⟩⟩
  rw [←sum_filter,he,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

lemma qphi {S : Finset ℕ} {N : ℕ} (hs : S ⊆ band N) :
    (↑(N/4 : ℕ) : ℝ) / (qprod S).totient = (↑(N/4 : ℕ) : ℝ) * ∏ i ∈ S, a i := by
  obtain ⟨hp,_,hf⟩ := qgood hs
  rw [Nat.totient_eq_div_primeFactors_mul,hf,show (∏ i ∈ S, i) = qprod S from rfl,
    Nat.div_self hp,one_mul,Nat.cast_prod,div_eq_mul_inv,←prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [a,one_div,Nat.cast_sub (member (hs hi)).1.one_le,Nat.cast_one]

lemma qle {S : Finset ℕ} {N j : ℕ} (hn : 0 < N) (hj : j ≤ 12)
    (h : S ∈ (band N).powersetCard j) : qprod S ≤ N := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  have ht : (qprod S)^24 ≤ N^24 := by
    calc
      _ = ∏ i ∈ S, i^24 := (prod_pow _ _ _).symm
      _ ≤ ∏ _i ∈ S, N := prod_le_prod fun i hi => (member (hs hi)).2.2.2
      _ ≤ N^24 := by rw [prod_const,hc]; exact Nat.pow_le_pow_right hn (by omega)
  exact le_of_pow_le_pow_left₀ (by decide : (24:ℕ) ≠ 0) (by omega) ht

lemma card_log {N j : ℕ} (hn : 1 < N) (hl : 1 ≤ log (N:ℝ)) (hj : j ≤ 12) :
    (((band N).powersetCard j).card : ℝ) * log N ^ 3 ≤ 200^12 * √(N:ℝ) := by
  let R := (N:ℝ) ^ ((↑(24:ℕ) : ℝ)⁻¹)
  have hp : 0 < R := by unfold R; positivity
  have hr : R^24 = (N:ℝ) := rpow_inv_natCast_pow (by positivity) (by decide)
  have hlr : log (N:ℝ) ≤ 200*R := by
    have e := congrArg Real.log hr
    rw [log_pow] at e
    norm_num at e
    linarith [log_le_sub_one_of_pos hp]
  have hsub : band N ⊆ (Ioc 0 ⌊R⌋₊).filter Nat.Prime := by
    intro p h
    have hh := member h
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.1.pos,Nat.le_floor ?_⟩,hh.1⟩
    apply le_of_pow_le_pow_left₀ (by decide : (24:ℕ) ≠ 0) hp.le
    rw [hr]
    exact_mod_cast hh.2.2.2
  have hcard : ((band N).card : ℝ) * log N ≤ 200 * R := by
    calc
      _ = ∑ _p ∈ band N, log (N:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ band N, 42 * log (p:ℝ) := by
        refine sum_le_sum fun p h => ?_
        have he := log_le_log (by positivity : (0:ℝ) < N)
          (show (N:ℝ) ≤ (p:ℝ)^42 by exact_mod_cast (member h).2.2.1)
        rw [log_pow] at he
        norm_num at he
        exact he
      _ ≤ 42 * Chebyshev.theta R := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
          log_nonneg (by exact_mod_cast (mem_filter.mp hi).2.one_le)
      _ ≤ 200 * R := by
        have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
        nlinarith [Chebyshev.theta_le_log4_mul_x hp.le]
  let M := max ((band N).card : ℝ) 1
  have hM : M * log N ≤ 200*R := by
    unfold M
    rw [max_mul_of_nonneg _ _ (by linarith : 0 ≤ log (N:ℝ))]
    exact max_le hcard (by simpa using hlr)
  have he : R^12 = √(N:ℝ) := by
    have h : (R^12)^2 = (N:ℝ) := by rw [← pow_mul];exact hr
    rw [←h,sqrt_sq (by positivity)]
  calc
    _ ≤ M^12 * log N ^ 12 := by
      apply mul_le_mul _ (pow_le_pow_right₀ hl (by decide : (3:ℕ) ≤ 12)) (by positivity) (by unfold M; positivity)
      rw [card_powersetCard]
      exact (show (((band N).card.choose j:ℕ):ℝ) ≤ ((band N).card:ℝ)^j by
        exact_mod_cast Nat.choose_le_pow (band N).card j).trans
        ((pow_le_pow_left₀ (by positivity) (le_max_left _ (1:ℝ)) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) hj))
    _ = (M * log N)^12 := (mul_pow _ _ _).symm
    _ ≤ (200*R)^12 := pow_le_pow_left₀ (mul_nonneg (by unfold M; positivity) (by linarith)) hM _
    _ = _ := by rw [mul_pow,he]

lemma mom_err (j : ℕ) (hj : j ≤ 12) :
    Tendsto (fun N : ℕ => mom N j / (↑(N/4 : ℕ) : ℝ) - elem N j) atTop (𝓝 0) := by
  obtain ⟨C,hC,hg⟩ := ap_uniform
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => 8 * C * 200^12 / log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hg,eventually_ge_atTop 8,hl.eventually (eventually_ge_atTop 1)] with N h hN hL
  have hl' : 0 < log (N:ℝ) := by linarith
  let X : ℝ := ↑(N/4 : ℕ)
  have hx : 0 < X := by unfold X; exact_mod_cast (show 0 < N/4 by omega)
  have aux : (N:ℝ) ≤ 8 * X := by unfold X; exact_mod_cast (show N ≤ 8*(N/4) by omega)
  let U := (band N).powersetCard j
  have hbound : |mom N j - X * elem N j| ≤ (U.card:ℝ) * (C * √(N:ℝ) * log N ^ 2) := by
    rw [expand _ _ (by omega),elem,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro S hs
    have sub := (mem_powersetCard.mp hs).1
    obtain ⟨hp,hc,_⟩ := qgood sub
    unfold X
    rw [← qphi sub]
    exact h _ hp (qle (by omega) hj hs) hc
  rw [Real.norm_eq_abs]
  change |mom N j / X - elem N j| ≤ _
  rw [div_sub' hx.ne',abs_div,abs_of_pos hx,div_le_div_iff₀ hx hl']
  calc
    _ ≤ (U.card:ℝ) * (C * √(N:ℝ) * log N ^ 2) * log N := by
      exact mul_le_mul_of_nonneg_right hbound hl'.le
    _ = ((U.card:ℝ) * log N ^ 3) * (C * √(N:ℝ)) := by ring
    _ ≤ (200^12 * √(N:ℝ)) * (C * √(N:ℝ)) :=
      mul_le_mul_of_nonneg_right (card_log (by omega) hL hj) (by positivity)
    _ = C * 200^12 * N := by
      rw [show (200:ℝ)^12 * √(N:ℝ) * (C * √(N:ℝ)) = C * 200^12 * (√(N:ℝ))^2 by ring,
        sq_sqrt (by positivity)]
    _ ≤ C * 200^12 * (8 * X) := mul_le_mul_of_nonneg_left aux (by positivity)
    _ = _ := by ring

theorem moments (hB : BandSum) (j : ℕ) (hj : j ≤ 12) :
    Tendsto (fun N : ℕ => mom N j / (↑(N/4 : ℕ) : ℝ)) atTop
      (𝓝 (log (7/4)^j / (j.factorial : ℝ))) := by
  simpa only [sub_add_cancel,zero_add] using (mom_err j hj).add (elem_lim hB j)

end BandPrime
end


open Filter Topology Finset Real
noncomputable section
namespace BandPrime.Single

def ps (N : ℕ) := (Finset.Ioc (N/4) (2*(N/4))).filter Nat.Prime

def rf (N p : ℕ) := (N-p).primeFactors.filter fun r =>
  ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N

def ok (N p : ℕ) := ∃ r : ℕ, rf N p = {r} ∧ ¬ r^2 ∣ N-p ∧ r^20 ≤ (N-p)/r

def sq (N r : ℕ) := (ps N).filter fun p => r^2 ∣ N-p

theorem sq_card {N r : ℕ} (hn : 4 ≤ N) (hr : r ∈ band N) :
    (sq N r).card ≤ N / r^2 := by
  have hr0 := (mem_filter.mp hr).2.1.pos
  have h2 : 0 < r^2 := by positivity
  have h : ∀ p ∈ sq N r, p < N ∧ (N-p)/r^2*r^2 = N-p := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have hh := (mem_Ioc.mp (mem_filter.mp hp).1).2
    exact ⟨by omega,Nat.div_mul_cancel h⟩
  have hle : (sq N r).card ≤ (Finset.Ioc 0 (N / r^2)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (N-p)/r^2)
    · intro p hp
      change p ∈ sq N r at hp
      obtain ⟨hlt,he⟩ := h p hp
      refine mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (Nat.sub_le N p)⟩
      by_contra! he'
      rw [Nat.eq_zero_of_le_zero he',zero_mul] at he
      omega
    · intro p hp q hq he
      obtain ⟨hl,hl'⟩ := h p hp
      obtain ⟨hu,hu'⟩ := h q hq
      change (N-p)/r^2 = (N-q)/r^2 at he
      rw [he,hu'] at hl'
      omega
  simpa using hle

theorem rsuff {N p : ℕ} (hp : p ∈ ps N) {r : ℕ} (hr : r ∈ rf N p) :
    r ∈ band N ∧ r^20 ≤ (N-p)/r := by
  obtain ⟨hf,hd,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hpr,hdiv,hne⟩ := Nat.mem_primeFactors.mp hf
  have hr2 := hpr.two_le
  have hu' : r ≤ N := (Nat.le_of_dvd (by omega : 0 < N-p) hdiv).trans (Nat.sub_le _ _)
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr2,hu'⟩,hpr,hd,hl,hu⟩,?_⟩
  have hh := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hk : r^21 * 2 ≤ N := by
    calc
      _ ≤ r^21 * r^3 := Nat.mul_le_mul_left _ (by have := Nat.pow_le_pow_left hr2 3; omega)
      _ = r^24 := (pow_add r 21 3).symm
      _ ≤ _ := hu
  rw [Nat.le_div_iff_mul_le hpr.pos,← pow_succ]
  change r^21 ≤ N-p
  omega

theorem small (k : ℕ) (hk : k ≠ 1) : k.choose 1 ≤ 2 * k.choose 2 := by
  rw [Nat.choose_one_right,Nat.choose_two_right,mul_comm 2,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)]
  by_cases h : k = 0
  · simp [h]
  · exact Nat.le_mul_of_pos_right k (by omega)

open scoped Classical in
theorem point {N p : ℕ} (hp : p ∈ ps N) :
    Real.log p * ((rf N p).card.choose 1 : ℝ) - 2 * (Real.log p * ((rf N p).card.choose 2 : ℝ)) ≤
      (if ok N p then Real.log p else 0) +
        ∑ r ∈ band N, if r^2 ∣ N-p then Real.log p else 0 := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  have hnn : 0 ≤ ∑ r ∈ band N, if r^2 ∣ N-p then Real.log p else 0 :=
    sum_nonneg fun r _ => by split <;> simp [hlog]
  by_cases h : (rf N p).card = 1
  · rw [h]
    norm_num
    by_cases ho : ok N p
    · rw [ite_eq_left ho]
      linarith
    rw [ite_eq_right ho,zero_add]
    obtain ⟨r,hr⟩ := card_eq_one.mp h
    obtain ⟨hmem,hs⟩ := rsuff hp (r:=r) (by simp [hr])
    have hd : r^2 ∣ N-p := Classical.byContradiction fun hh => ho ⟨r,hr,hh,hs⟩
    exact (ite_eq_left hd : (if r^2 ∣ N-p then Real.log p else 0) = _).symm.le.trans
      (single_le_sum (f := fun r : ℕ => if r^2 ∣ N-p then Real.log p else 0)
        (fun r _ => by split <;> simp [hlog]) hmem)
  · have hk : ((rf N p).card.choose 1 : ℝ) ≤ 2 * ((rf N p).card.choose 2 : ℝ) :=
      by exact_mod_cast small _ h
    have hh := mul_le_mul_of_nonneg_left hk hlog
    split <;> linarith

def err (N : ℕ) := 8 * (Real.log N / Mert.a N) * (∑ r ∈ band N, (1:ℝ)/((r:ℝ)-1))

theorem err_lim : Tendsto err atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => Real.log N / Mert.a N) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/42)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hB := band_sum
  unfold BandSum at hB
  unfold err
  simpa only [mul_zero,zero_mul] using (h.const_mul 8).mul hB

theorem sq_bound {N r : ℕ} (hn : 8 ≤ N) (ha : 1 < Mert.a N) (hr : r ∈ band N) :
    (∑ p ∈ sq N r, Real.log p) ≤
      8 * (Real.log N / Mert.a N) * (1/((r:ℝ)-1)) * (↑(N/4 : ℕ) : ℝ) := by
  have hn' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := (Real.log_pos hn').le
  have hle := (Mert.memB ha (Mert.bounds hn').1 hr).2.1
  have hr1 : 0 < (r:ℝ)-1 := by linarith
  have hr0 : 0 < (r:ℝ) := by linarith
  have hcard : ((sq N r).card : ℝ) * (r:ℝ)^2 ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right (r^2) (sq_card (by omega) hr)).trans (Nat.div_mul_le_self N (r^2))
  have hh : ((sq N r).card : ℝ) * Mert.a N * ((r:ℝ)-1) ≤ 8 * (↑(N/4 : ℕ) : ℝ) := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hcard.trans ?_)
    · rw [pow_two]
      exact mul_le_mul hle (by linarith) hr1.le hr0.le
    · exact_mod_cast (show N ≤ 8 * (N/4) by omega)
  calc
    _ ≤ ∑ _p ∈ sq N r, Real.log N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hx,hp⟩ := mem_filter.mp (mem_filter.mp hp).1
      apply Real.log_le_log (by exact_mod_cast hp.pos)
      exact_mod_cast (show p ≤ N by have := (mem_Ioc.mp hx).2; omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have ha' : 0 < Mert.a N := by linarith
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hh hlog]

open scoped Classical in
theorem finish (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (log (7/4)-log (7/4)^2-ε) * (↑(N/4 : ℕ) : ℝ) ≤
       ∑ p ∈ (ps N).filter (ok N), Real.log p := by
  have ht := ((moments band_sum 1 (by decide)).sub
    ((moments band_sum 2 (by decide)).const_mul 2)).sub err_lim
  have hl : log (7/4)-log (7/4)^2-ε <
      log (7/4)^1 / ((1:ℕ).factorial : ℝ) - 2 * (log (7/4)^2 / ((2:ℕ).factorial : ℝ)) - 0 := by
    norm_num [Nat.factorial]
    linarith
  filter_upwards [ht.eventually (lt_mem_nhds hl),eventually_ge_atTop 8,
    Mert.atop.eventually (eventually_gt_atTop 1)] with N h hn ha
  let X : ℝ := ↑(N/4 : ℕ)
  have hx : 0 < X := by unfold X; exact_mod_cast (show 0 < N/4 by omega)
  have hmain : (log (7/4)-log (7/4)^2-ε + err N) * X ≤ mom N 1 - 2 * mom N 2 := by
    apply (le_div_iff₀ hx).mp
    rw [sub_div,mul_div_assoc]
    exact le_sub_iff_add_le.mp h.le
  have hsum := Finset.sum_le_sum (s:=ps N) (fun p hp => point hp)
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_filter, sum_comm
    (s:=ps N) (t:=band N)] at hsum
  have hb : (∑ r ∈ band N, ∑ p ∈ ps N, if r^2 ∣ N-p then Real.log p else 0) ≤ err N * X := by
    unfold err
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro r hr
    rw [← sum_filter]
    exact sq_bound hn ha hr
  have hs : mom N 1 - 2 * mom N 2 ≤ (∑ p ∈ (ps N).filter (ok N), Real.log p) + err N * X :=
    hsum.trans (add_le_add le_rfl hb)
  rw [add_mul] at hmain
  exact le_of_add_le_add_right (hmain.trans hs)
end BandPrime.Single
end

theorem Conjectures.Goldbach.BandSimpleSingleHitLogMass : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →

    let X := N/4
    let P := (Finset.Ioc X (2*X)).filter Nat.Prime
    let R := fun p : ℕ => (N-p).primeFactors.filter fun r =>
      ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N
    let μ := Real.log (7/4)

    let good := P.filter fun p => ∃ r : ℕ, R p = {r} ∧
      ¬ r^2 ∣ (N-p) ∧ r^20 ≤ (N-p)/r
    (μ-μ^2-ε) * X ≤ ∑ p ∈ good, Real.log p) := by
  classical
  intro ε hε
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (BandPrime.Single.finish ε hε)
  exact ⟨n,fun N hN _ => hn N hN⟩
