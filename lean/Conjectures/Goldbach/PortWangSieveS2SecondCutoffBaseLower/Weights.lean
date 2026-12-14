import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Integral
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Sieve
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Setup
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Packing
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Continuous
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Products
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Volumes
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Distribution

section

/-! Ordinary lower Rosser weights for the second cutoff. The seed
correction uses a shorter upper sieve, with total exponent .49. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open ArithmeticFunction (vonMangoldt)

def z : ℝ := 31/200

def Q (η : ℝ) (N : ℕ) : Finset ℕ := band η z N

def level (d : ℝ) (N : ℕ) := ⌊(N:ℝ)^d⌋₊

def lo (d η : ℝ) (N : ℕ) :=
  rosserArithmeticWeight (Q η N) (level d N) false

def hi (η : ℝ) (N : ℕ) :=
  rosserArithmeticWeight (Q η N) (level (49/100) N) true

def weight (η : ℝ) (N : ℕ) (aL aU L : ArithmeticFunction ℝ) :=
  presievedLower aL aU L (hi η N)

def rate (d : ℝ) : ℝ := 4/d * Real.log (d/z-1)

def sifted (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * sieveSetIndicator (primeSet z N) (N-n)

def goal : ℝ := 215509262438483/31000000000000

def SiftedLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (goal-ε)*base N ≤ sifted N

end WangS2
end

end

section

/-! A numerical interface between lower Rosser profiles and the
four factors of the distribution theorem. The first coordinate
includes the upper bound for the small-prime seed. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass term acc)
open Goldbach.Dyadic2k.HighModulus (hbSplit)

abbrev Gate := ℝ → ℝ → ℝ → ℝ → ℝ → Prop

def hybrid (ν q x y u : ℝ) : Prop :=
  (x + y/2 ≤ 49997/100000 - ν ∨ x = 0 ∧ y = 0) ∧
    u + y/2 ≤ 8305/100000 ∧ q+x+y+u ≤ 58250/100000

structure Profile {α : Type*} (A : ℝ) (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ z
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ A
  cube : ∀ i : ℕ, Odd i → acc v xs i + 3 * term v xs i ≤ A

def Packed {α : Type*} (G : Gate) (v : α → ℝ) (xs : List α) (ν : ℝ) : Prop :=
  ∃ q x y u : List α, xs.Perm (q++x++y++u) ∧
    mass v q + 1/100000 ≤ hbSplit ν ∧
    mass v x + mass v y + mass v u ≤ WangS7.span ν ∧
    G ν (mass v q + 1/100000) (mass v x) (mass v y) (mass v u)

def Geometry (d : ℝ) (G : Gate) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ) (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    Profile (d+1/100000) v (List.finRange r) →
    49998/100000 ≤ mass v (List.finRange r) → Packed G v (List.finRange r) ν

def Fits (k : ℕ) (x : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n, f n ≠ 0 → 0 < n ∧ (n:ℝ) ≤ (2^k:ℝ)^x

def Realizes (shape : WangS7.Shape) (G : Gate) (k : ℕ) : Prop :=
  ∀ ν q x y u, G ν q x y u → ∀ f W T U,
    Fits k q f → Fits k x W → Fits k y T → Fits k u U →
    shape (2^k) ν f W T U

end WangS2.Bins
end

end

section

/-! Pointwise bounds with an arbitrary defect on the large-prime
side. The defect is multiplied only by the upper small-prime seed. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open FIGold (upperSum)

variable {η e d : ℝ} {N D m : ℕ} {aL aU L : ArithmeticFunction ℝ}

theorem lo_prime : HasPrimeSupport (Q η N) (lo d η N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem hi_prime : HasPrimeSupport (Q η N) (hi η N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem lo_support : Supported (level d N) (lo d η N) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem hi_support : Supported (level (49/100) N) (hi η N) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem hi_le (hN : 1 ≤ N) (hd : 49/100 ≤ d) : level (49/100) N ≤ level d N :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hd)

theorem weight_support (hN : 1 ≤ N) (hd : 49/100 ≤ d)
    (hl : Seed η N aL) (hu : Seed η N aU) (hL : Supported (level d N) L)
    (hD : smallLevel N * level d N ≤ D) : Supported D (weight η N aL aU L) := by
  intro n hn
  exact (presievedRosser_support aL aU L (hi η N) hD hl.support hu.support hL
    (rosser_support (fun _ hp => band_info hp) (hi_le hN hd)) n hn).1

theorem eventual_cut (hd : z < d) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ level d N ∧ ∀ η : ℝ, ∀ p ∈ Q η N, p < level d N := by
  have hz : 0 < z := by norm_num [z]
  filter_upwards [cut_level hz.le zero_lt_one (by simpa using hd : z*1 < d),
    (floor_power_tendsto (hz.trans hd)).eventually_ge_atTop 2] with N hcut h₂
  rw [div_one, Real.rpow_one] at hcut
  exact ⟨h₂,fun _ _ hp =>
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)⟩

theorem eventual_hi :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ m ≠ 0, sieveSetIndicator (Q η N) m ≤
      divisorSum (hi η N) m := by
  filter_upwards [eventual_cut (by norm_num [z] : z < 49/100)] with N hc η m hm
  exact (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) (hc.2 η) hc.1).2

theorem eventual_lo (hd : z < d) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ m ≠ 0, divisorSum (lo d η N) m ≤
      sieveSetIndicator (Q η N) m := by
  filter_upwards [eventual_cut hd] with N hc η m hm
  exact (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) (hc.2 η) hc.1).1

theorem weight_pointwise (hN : 1 ≤ N) (hη : η ≤ z)
    (hs : SeedPair η e N aL aU) (hp : HasPrimeSupport (Q η N) L)
    (hm : m ≠ 0) (hu : sieveSetIndicator (Q η N) m ≤ divisorSum (hi η N) m)
    {E : ℝ} (hl : divisorSum L m ≤ sieveSetIndicator (Q η N) m + E) :
    divisorSum (weight η N aL aU L) m ≤ sieveSetIndicator (primeSet z N) m +
      divisorSum aU m * E := by
  have hd : Disjoint (primeSet η N) (Q η N) := band_disjoint _ _ _
  have h₁ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hd hs.upper.prime hp) hm
  have h₂ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hd
      (WangSieve.prime_support_sub hs.lower.prime hs.upper.prime) hi_prime) hm
  have he : divisorSum (weight η N aL aU L) m =
      divisorSum aU m * divisorSum L m +
        (divisorSum aL m - divisorSum aU m) * divisorSum (hi η N) m := by
    change (∑ d ∈ m.divisors, ((aU * L) + (aL - aU) * hi η N) d) = _
    simp only [add_apply,sum_add_distrib]
    change divisorSum (↑(aU*L) : ℕ → ℝ) m +
      divisorSum (↑((aL - aU) * hi η N) : ℕ → ℝ) m = _
    rw [h₁,h₂]
    simp only [divisorSum,sub_apply,sum_sub_distrib]
  have prod : sieveSetIndicator (primeSet z N) m =
      sieveSetIndicator (Q η N) m * sieveSetIndicator (primeSet η N) m := by
    rw [← band_union hN hη]
    unfold Q sieveSetIndicator
    simp only [mem_union,or_imp,forall_and]
    split_ifs <;> norm_num <;> tauto
  have ind (P : Finset ℕ) : 0 ≤ sieveSetIndicator P m := by
    unfold sieveSetIndicator
    split <;> norm_num
  rw [he,prod]
  have h := vector_sieve_lower (ind (Q η N))
    (ind (primeSet η N)) (sub_le_iff_le_add.mpr hl) hu
    (hs.pointwise m hm).1 (hs.pointwise m hm).2
  linear_combination h

theorem weight_sum (hN : 1 ≤ N) (hη : η ≤ z)
    (hs : SeedPair η e N aL aU) (hp : HasPrimeSupport (Q η N) L)
    (hu : ∀ m ≠ 0, sieveSetIndicator (Q η N) m ≤ divisorSum (hi η N) m)
    {E : ℕ → ℝ} (hl : ∀ m ≠ 0, divisorSum L m ≤ sieveSetIndicator (Q η N) m + E m) :
    upperSum N (weight η N aL aU L) ≤ sifted N +
      ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * (divisorSum aU (N-n) * E (N-n)) := by
  rw [sifted,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hm := Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (weight_pointwise hN hη hs hp hm (hu _ hm) (hl _ hm)) vonMangoldt_nonneg

end WangS2
end

end

section

/-! Evaluation of the lower sieve on the logarithmic interval. The
floor in the sieve level is harmless by approaching the exponent
from below before choosing the seed tolerance. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Topology

theorem z_pos : 0 < z := by norm_num [z]

theorem factor_value {d : ℝ} (hd : 2*z < d) (hd' : d ≤ 4*z) :
    densityLimit z * suzukiContinuousLowerFactor (d/z) = rate d := by
  have hz := z_pos
  have hp : 0 < d := by linarith
  have h := suzuki_delay.minus_first (d/z) ((le_div_iff₀ hz).mpr hd.le)
    ((div_le_iff₀ hz).mpr hd')
  rw [rosserSieveAmplitude_eq] at h
  change d/z * suzukiContinuousLowerFactor (d/z) = _ at h
  unfold densityLimit rate
  rw [Real.exp_neg]
  field_simp
  field_simp at h
  linarith only [h]

theorem rate_pos {d : ℝ} (hd : 2*z < d) : 0 < rate d := by
  have hz := z_pos
  have hp : 0 < d := by linarith
  exact mul_pos (by positivity) (Real.log_pos (by linarith only [(lt_div_iff₀ hz).mpr hd]))

theorem rate_continuous {d : ℝ} (hd : 2*z < d) : ContinuousAt rate d := by
  have hz := z_pos
  have hp : 0 < d := by linarith
  have ht : 0 < d/z-1 := by linarith only [(lt_div_iff₀ hz).mpr hd]
  unfold rate
  fun_prop (disch := first | exact ht.ne' | positivity)

theorem choose_s {d ε : ℝ} (hd : 2*z < d) (hd' : d < 4*z) (he : 0 < ε) :
    ∃ s : ℝ, 2 < s ∧ z*s < d ∧ 0 < suzukiContinuousLowerFactor s ∧
      rate d - ε < densityLimit z * suzukiContinuousLowerFactor s := by
  have h₀ : ∀ᶠ x : ℝ in 𝓝[<] d, x < d := self_mem_nhdsWithin
  have h₁ : ∀ᶠ x : ℝ in 𝓝[<] d, 2*z < x :=
    (lt_mem_nhds hd).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ x : ℝ in 𝓝[<] d, rate d - ε < rate x :=
    ((rate_continuous hd).eventually (lt_mem_nhds (sub_lt_self _ he))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨x,hx,hy,hr⟩ := (h₀.and (h₁.and h₂)).exists
  have h := factor_value hy (hx.trans hd').le
  refine ⟨x/z,(lt_div_iff₀ z_pos).mpr hy,?_,?_,hr.trans_eq h.symm⟩
  · have hz := z_pos
    rwa [show z * (x/z) = x by field_simp]
  · apply pos_of_mul_pos_right (show 0 < densityLimit z * suzukiContinuousLowerFactor (x/z)
      by rw [h]; exact rate_pos hy)
    unfold densityLimit
    exact div_nonneg (by positivity) z_pos.le

theorem choose_error {f R : ℝ} (hf : 0 < f) (hR : R < densityLimit z * f) :
    ∃ e : ℝ, 0 < e ∧ 0 ≤ f - e ∧ 0 ≤ cleanRate f e ∧
      R ≤ (densityLimit z - e) * cleanRate f e := by
  have hc : Continuous (cleanRate f) := by unfold cleanRate; fun_prop
  have hc0 : cleanRate f 0 = f := by simp [cleanRate]
  have ho : Continuous (fun e : ℝ => (densityLimit z - e) * cleanRate f e) := by fun_prop
  have h₀ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have h₁ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < f :=
    (gt_mem_nhds hf).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < cleanRate f e :=
    (hc.continuousAt.eventually (lt_mem_nhds (show 0 < cleanRate f 0 by rwa [hc0]))).filter_mono
      nhdsWithin_le_nhds
  have h₃ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), R < (densityLimit z - e) * cleanRate f e := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ho.continuousAt.eventually
    exact lt_mem_nhds (show R < (densityLimit z - 0) * cleanRate f 0 by rwa [sub_zero,hc0])
  obtain ⟨e,h₀,h₁,h₂,h₃⟩ := (h₀.and (h₁.and (h₂.and h₃))).exists
  exact ⟨e,h₀,sub_nonneg.mpr h₁.le,h₂.le,h₃.le⟩

end WangS2
end

end

section

/-! Transfer a lower bound for the weighted, closed-cutoff count to the
two strict cutoffs. The error from prime divisors and higher powers is
negligible for every positive tolerance. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Filter Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical


def survived (N m : ℕ) : Prop :=
  ∀ q ∈ allowed N, (q:ℝ) < (N:ℝ)^z → ¬ q ∣ m

def flag (N p : ℕ) : ℝ :=
  if p ∈ primeInputs N ∧ hasSurvived N (N-p) then
    if survived N (N-p) then 1 else 0
  else 0

def normalized (N : ℕ) := (∑ n ∈ range N, flag N n) / H N

theorem covers {N m : ℕ} (hN : 1 ≤ N)
    (h : ∀ p ∈ primeSet z N, ¬p ∣ m) : hasSurvived N m ∧ survived N m := by
  have hs : survived N m := by
    intro p hp hb
    obtain ⟨_,hpr,h2,hn⟩ := mem_filter.mp hp
    exact h p (primeSet_mem.mpr ⟨hpr,hpr.odd_of_ne_two (by omega),hn,hb.le⟩)
  have hl := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ) ≤ N)
    (by norm_num [z] : 9/100 ≤ z)
  exact ⟨fun p hp hb => hs p hp (hb.trans_le hl),hs⟩

theorem flag_nonneg (N p : ℕ) : 0 ≤ flag N p := by
  unfold flag
  split_ifs <;> norm_num

private theorem per_term {N n : ℕ} (hn : n ∈ Ico 1 N) :
    vonMangoldt n * sieveSetIndicator (primeSet z N) (N-n) ≤
      Real.log N * flag N n +
      (if n.Prime ∧ n ∣ N then Real.log n else 0) +
      (if ¬n.Prime then vonMangoldt n else 0) := by
  have hlt := (mem_Ico.mp hn).2
  have hln := Real.log_natCast_nonneg n
  have hflag := mul_nonneg (Real.log_natCast_nonneg N) (flag_nonneg N n)
  unfold sieveSetIndicator
  split
  · rename_i ht
    rw [mul_one]
    by_cases hp : n.Prime
    · rw [vonMangoldt_apply_prime hp]
      by_cases hd : n ∣ N
      · simp only [hp,hd, and_self, ite_true,not_true_eq_false,ite_false,add_zero]
        linarith only [hflag]
      obtain ⟨hs,hs'⟩ := covers (by omega) ht
      simpa [flag,primeInputs,hd,hp,hlt,hs,hs'] using
        Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hp.pos)
          (Nat.cast_le (α := ℝ) |>.mpr hlt.le)
    · simpa [hp] using hflag
  · rw [mul_zero]
    exact add_nonneg (add_nonneg hflag (ite_nonneg hln le_rfl))
      (ite_nonneg vonMangoldt_nonneg le_rfl)

theorem compare {N : ℕ} (hN : 0 < N) :
    sifted N ≤ Real.log N * (∑ n ∈ range N, flag N n) +
      Real.log N + 2 * Real.sqrt N * Real.log N := by
  have hsum := sum_le_sum (s := (Ico 1 N).filter Odd)
    (fun n hn => per_term (mem_filter.mp hn).1)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hsum
  refine hsum.trans (add_le_add (add_le_add ?_ (WangSieve.prime_divisor_sum hN)) (WangSieve.nonprime_sum hN))
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2)
      (fun n _ _ => flag_nonneg N n)) (Real.log_natCast_nonneg _)

theorem negligible {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Real.log N + 2 * Real.sqrt N * Real.log N ≤ e * base N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (show 0 < e/6 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_gt_atTop 1] with N hs hN
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hr : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hn
  have hsq : Real.log N ^ 2 ≤ e/6 * Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    simp only [Real.rpow_two,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/2))] at hs
    exact (le_abs_self _).trans hs
  rw [base, ← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = (1 + 2 * Real.sqrt N) * Real.log N ^ 2 := by ring
    _ ≤ 3 * Real.sqrt N * (e/6 * Real.sqrt N) :=
      mul_le_mul (by linarith only [hr]) hsq (sq_nonneg _) (by positivity)
    _ = e * (1/2 * N) := by
      rw [show 3 * Real.sqrt N * (e/6 * Real.sqrt N) =
        e * (1/2 * Real.sqrt N ^ 2) by ring, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ e * (sing N * N) := by gcongr; exact sing_half _

theorem lower_normalized (hs : SiftedLower) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → goal - ε ≤ normalized N := by
  have hε : 0 < ε/2 := half_pos he
  filter_upwards [hs _ hε,negligible hε,eventually_gt_atTop 1] with N hm hn hN heven
  have hv := (hm heven).trans (compare (by omega))
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hH : 0 < H N := by
    have h₀ := base_pos universal_half hN
    rw [base_eq hN] at h₀
    exact pos_of_mul_pos_right h₀ hl.le
  rw [normalized,le_div_iff₀ hH]
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc,mul_comm (Real.log _),mul_assoc,← base_eq hN]
  linarith only [hn,hv]

theorem frozen (hs : SiftedLower) : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let primeInputs : ℕ → Finset ℕ := fun N =>
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    let allowed : ℕ → Finset ℕ := fun N =>
      (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
    let hasSurvived : ℕ → ℕ → Prop := fun N m =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
    let _interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
      m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
    let survivedAt : ℕ → ℕ → ℝ → Prop := fun N m t =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ t → ¬ q ∣ m
    let normalized := fun (weight : ℕ → ℕ → ℝ) (N : ℕ) =>
      (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
        (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
          (Classical.propDecidable (hasSurvived N (N - p))))
        (weight N (N - p)) 0)) / H N
    let lower := fun (a : ℝ) (f : ℕ → ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → a - ε ≤ f N
    let _upper := fun (a : ℝ) (f : ℕ → ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → f N ≤ a + ε
    show Prop from
      lower (215509262438483 / 31000000000000)
        (normalized fun N m => @ite ℝ (survivedAt N m (31 / 200))
          (Classical.propDecidable _) 1 0)) := by
  change ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → goal - ε ≤ normalized N
  exact fun ε he => eventually_atTop.mp (lower_normalized hs ε he)

end WangS2
end

end

section

/-! Numerical budget for both available spectral bounds. After
collecting the terms in the second bound, the coefficient of the
left logarithm is positive, so individual upper bounds suffice. -/
noncomputable section
namespace WangS2.Bins
open Goldbach.Dyadic2k.HighModulus Filter

def wideGate : Gate := fun ν q x y u =>
  (2*x+y ≤ 1-2*ν-6/100000 ∨ x=0 ∧ y=0) ∧
  (u+y/2 ≤ 8305/100000 ∨
    (u+y/2 ≤ 12400/100000 ∧
      u+y/2 + 2*(q+x+y+u) - 1 + 3/2*(ν-q) ≤ 24886/100000)) ∧
  q+x+y+u ≤ 58250/100000

variable {k n : ℕ} {x : ℝ} {f : ℕ → ℝ}

theorem Fits.log_bound (h : Fits k x f) (hk : 0 < k) (hn : f n ≠ 0) :
    r6Log (2^k) n ≤ x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (h n hn).1
  have hh : (1:ℝ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have ht := Real.log_le_log hp (h n hn).2
  rw [Real.log_rpow (by positivity)] at ht
  rw [r6Log,Nat.cast_pow,Nat.cast_ofNat]
  exact (div_le_iff₀ (Real.log_pos hh)).mpr ht

theorem Fits.unit (h : Fits k 0 f) (hn : f n ≠ 0) : n = 1 := by
  obtain ⟨hp,hu⟩ := h n hn
  rw [Real.rpow_zero] at hu
  exact le_antisymm (by exact_mod_cast hu) hp

theorem wide_realizes (hk : 0 < k) : Realizes WangS7.hybridShape wideGate k := by
  intro ν q x y u hg f W T U hf hw ht hu i a b c hi ha hb hc
  obtain ⟨hl,hr,hc'⟩ := hg
  have h₁ := hf.log_bound hk hi
  have h₂ := hw.log_bound hk ha
  have h₃ := ht.log_bound hk hb
  have h₄ := hu.log_bound hk hc
  refine ⟨?_,?_,by linarith only [h₁,h₂,h₃,h₄,hc']⟩
  · rcases hl with hl | ⟨rfl,rfl⟩
    · exact Or.inl (by linarith only [hl,h₂,h₃])
    exact Or.inr ⟨hw.unit ha,ht.unit hb⟩
  rcases hr with hr | ⟨hr,hs⟩
  · exact Or.inl (by linarith only [hr,h₃,h₄])
  exact Or.inr ⟨by linarith only [hr,h₃,h₄],by linarith only [hs,h₁,h₂,h₃,h₄]⟩

theorem eventual_wide : ∀ᶠ k : ℕ in atTop, Realizes WangS7.hybridShape wideGate k :=
  (eventually_gt_atTop 0).mono fun _ hk => wide_realizes hk

end WangS2.Bins
end

end

section

/-! An admissible profile is selected using the tags of the ordered
primes. This interface allows deleting arbitrary whole branches of
the lower sieve. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass)
open WangSieve (Covered)

def tag (k j : ℕ) : ℝ := min z (((j+1:ℕ):ℝ) / k)
def bin (k p : ℕ) := tag k (Nat.log 2 p)

abbrev Policy := ∀ {r : ℕ}, (Fin r → ℝ) → Prop
abbrev Bad := Fin 4 → Finset ℕ → Prop

def SafeGeometry (d : ℝ) (G : Gate) (S : Policy) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ) (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    Profile (d+1/100000) v (List.finRange r) → S v →
    49998/100000 ≤ mass v (List.finRange r) → Packed G v (List.finRange r) ν

def Matches (k : ℕ) (B : Bad) (S : Policy) : Prop :=
  ∀ {r : ℕ} (x : Fin r → ℕ), StrictAnti x →
    (¬ Covered B (Finset.univ.image x) ↔ S (fun i => bin k (x i)))

def all : Policy := fun _ => True
def none : Bad := fun _ _ => False

theorem matches_none (k : ℕ) : Matches k none all := by
  intro r x _
  simp [none,all,Covered]

theorem Geometry.safe {d : ℝ} {G : Gate} (h : Geometry d G) (S : Policy) :
    SafeGeometry d G S :=
  fun v ν hν hν' hp _ => h v ν hν hν' hp

end WangS2.Bins
end

end

section

/-! Main-term lower bound uniform over all choices of the seed and
all supported lower weights whose totient mass dominates the ordinary
one. In particular this applies after removal of negative branches. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem lo_mass {d s e : ℝ} (hs : 2 ≤ s) (hgap : z*s < d) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      rosserDensityProduct (Q η N) * (suzukiContinuousLowerFactor s - e) ≤
        oddTotientMass (level d N) (lo d η N) := by
  have hs0 : 0 < s := by linarith only [hs]
  have hd : 0 < d := (mul_pos z_pos hs0).trans hgap
  filter_upwards [band_cut z_pos.le hs0 hgap,
    (floor_power_tendsto hd).eventually (rosser_lower_density hs he)] with N hc hr η
  exact hr _ (fun _ hp => band_gt hp) (hc η)

theorem hi_mass {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass (level (49/100) N) (hi η N) ≤
        rosserDensityProduct (Q η N) * (upperThree + e) :=
  band_upper_mass z_pos (by norm_num [z]) he

variable {N D : ℕ} {d f e η : ℝ} {aL aU L : ArithmeticFunction ℝ}

theorem weight_density (hd : 49/100 ≤ d) (hN : 1 ≤ N) (hη : η ≤ z)
    (he : 0 < e) (hf : 0 ≤ f - e) (hs : SeedPair η e N aL aU)
    (hp : HasPrimeSupport (Q η N) L) (hr : Supported (level d N) L)
    (hl : rosserDensityProduct (Q η N) * (f-e) ≤ oddTotientMass (level d N) L)
    (hu : oddTotientMass (level (49/100) N) (hi η N) ≤
      rosserDensityProduct (Q η N) * (upperThree + e))
    (hD : smallLevel N * level d N ≤ D) :
    rosserDensityProduct (primeSet z N) * cleanRate f e ≤
      oddTotientMass D (weight η N aL aU L) := by
  have hiS : Supported (level d N) (hi η N) :=
    rosser_support (fun _ h => band_info h) (hi_le hN hd)
  have h := presievedRosser_totient_mass (band_disjoint η z N) aL aU L (hi η N)
    hs.lower.prime hs.upper.prime hp hi_prime hD
    hs.lower.support hs.upper.support hr hiS
  rw [weight,h.1,oddMass_extend (hi_le hN hd) (hi_support (η := η)),← density_split hN hη]
  exact (presievedRosser_density_bounds (density_nonneg η N) (density_band_nonneg η z N)
    hf (add_nonneg upperThree_pos.le he.le) hs.massL hs.massU hs.massV hs.massLU hl hu).1

theorem main_mass {d ε : ℝ} (hd : 49/100 ≤ d) (hd' : d < 4*z) (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ N : ℕ in atTop, ∀ η ≤ z,
      ∀ aL aU : ArithmeticFunction ℝ, SeedPair η e N aL aU →
      ∀ L : ArithmeticFunction ℝ, HasPrimeSupport (Q η N) L → Supported (level d N) L →
      oddTotientMass (level d N) (lo d η N) ≤ oddTotientMass (level d N) L →
      ∀ D : ℕ, smallLevel N * level d N ≤ D →
        (rate d - ε)*base N ≤ (N:ℝ)*oddTotientMass D (weight η N aL aU L) := by
  obtain ⟨s,hs,hgap,hf,hm⟩ := choose_s (show 2*z < d by unfold z; linarith only [hd]) hd' he
  obtain ⟨e,hep,hfe,hclean,hmargin⟩ := choose_error hf hm
  refine ⟨e,hep,?_⟩
  filter_upwards [lo_mass hs.le hgap hep,hi_mass hep,
    densityRatio_bounds z_pos (by norm_num [z]) hep,eventually_gt_atTop 1]
    with N hl hu hratio hN η hη aL aU hseed L hp hsupport htotal D hD
  have hw := weight_density hd hN.le hη hep hfe hseed hp hsupport ((hl η).trans htotal) (hu η) hD
  have h := hmargin.trans (mul_le_mul_of_nonneg_right hratio.1 hclean)
  refine (mul_le_mul_of_nonneg_right h (base_pos universal_half hN).le).trans ?_
  rw [mul_right_comm (densityRatio _ _),densityRatio_eq hN,mul_assoc (N:ℝ)]
  exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

end WangS2
end

end

section

/-! Rational certificates for the margin above the required main term. -/
noncomputable section
namespace WangS2
open Finset

theorem rate_bound {d : ℝ} (hd : 2*z ≤ d) (n : ℕ) :
    8/d * (∑ i ∈ range n, ((d-2*z)/d) ^ (2*i+1) / (2*(i:ℝ)+1)) ≤ rate d := by
  have hz := z_pos
  have h : 0 < d := by linarith only [hz,hd]
  have h₀ : 0 ≤ (d-2*z)/d := div_nonneg (sub_nonneg.mpr hd) h.le
  have h₁ : (d-2*z)/d < 1 := by rw [div_lt_one h]; linarith only [hz]
  have hx := Real.sum_range_le_log_div h₀ h₁ n
  have hy : (1+(d-2*z)/d)/(1-(d-2*z)/d) = d/z - 1 := by
    rw [div_eq_iff (by linarith only [h₁] : 1-(d-2*z)/d ≠ 0)]
    field_simp
    ring
  rw [hy] at hx
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 8/d)).trans_eq ?_
  unfold rate
  ring

theorem margin_58245 : goal + 14607/1000000 ≤ rate (58245/100000) := by
  apply le_trans _ (rate_bound (by norm_num [z] : 2*z ≤ 58245/100000) 12)
  norm_num [goal,z,sum_range_succ]

theorem margin_5828 : goal + 160408/10000000 ≤ rate (5828/10000) := by
  apply le_trans _ (rate_bound (by norm_num [z] : 2*z ≤ 5828/10000) 12)
  norm_num [goal,z,sum_range_succ]

end WangS2
end

end

section

/-! A numerical allowance for one exceptional row. Each row may
contain prefixes of several different odd lengths. The parameter t
bounds the exponent of the prime product, u is the cutoff for the
remaining sieve and b is the level exponent of the upper weight. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Dyadic2k.RI

abbrev Row := ℕ → Finset ℕ → Prop

def sets (R : Row) (k N : ℕ) (η : ℝ) :=
  badSets (fun _ => R k) 0 (Q η N)

def mass (R : Row) (k N : ℕ) (η : ℝ) :=
  ∑ s ∈ sets R k N η, ∏ p ∈ s, phiWeight p

structure Scale where
  t : ℝ
  u : ℝ
  b : ℝ
  ht : 0 ≤ t
  hu : 0 < u
  hz : u ≤ z
  hg : u*3 < b
  fit : t+b+1/100000 ≤ WangS7.limit

def Low (X : Scale) : Prop := X.t+X.b+1/100000 ≤ 49999/100000

def Legal (R : Row) (X : Scale) (k N : ℕ) (η : ℝ) : Prop :=
  ∀ s ∈ sets R k N η, ((s.prod id : ℕ) : ℝ) ≤ ((2^k:ℕ):ℝ)^X.t ∧
    ∀ p ∈ s, (N:ℝ)^X.u < p

def Fit (R : Row) (X : Scale) (M : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k → ∀ η : ℝ,
    Legal R X k N η ∧ mass R k N η ≤ M

def Covers {ι : Type*} (B : ℕ → Bins.Bad) (R : ι → Row) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ i s, B k i s → ∃ l, R l k s

end WangS2.Repair
end

end

section

/-! Convert the four numerical colours into a decomposition of the
Fourier summands. The distribution shape remains a parameter. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass)
open WangS4.Pack
open WangS7 (Shape FourPlan APFactor FourChoice conv3)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k : ℕ} {x ν : ℝ} {f seed : ArithmeticFunction ℂ} {G : Gate} {sh : Shape}

structure Placed (sh : Shape) (M k : ℕ) (ν : ℝ) (f W T U : ArithmeticFunction ℂ) : Prop where
  α : Bounded M f
  w : Bounded M W
  t : Bounded M T
  u : Bounded M U
  left : Length k (hbSplit ν) f
  roughW : Rough k W
  roughT : Rough k T
  roughU : Rough k U
  size : ∀ a b c, W a ≠ 0 → T b ≠ 0 → U c ≠ 0 →
    ((a*(b*c):ℕ):ℝ) ≤ (2^k:ℝ)^WangS7.span ν
  shape : ∀ i j l m, sh (2^k) ν (coord i f) (coord j W) (coord l T) (coord m U)

theorem fits_coord (h : Length k x f) (i : Bool) : Fits k x (coord i f) := by
  intro n hn
  have hf := coord_zero i hn
  exact ⟨Nat.pos_of_ne_zero (fun he => hf (by simp [he])),h n hf⟩

theorem place {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    (hsh : Realizes sh G k) (hg : Rows k v g) (hs : Bounded 1 seed)
    (hl : Length k (1/100000) seed) (hp : Packed G v xs ν) :
    ∃ f W T U : ArithmeticFunction ℂ, Placed sh (xs.length+2) k ν f W T U ∧
      f * (W*(T*U)) = seed * (xs.map g).prod := by
  obtain ⟨q,w,t,u,he,ha,hb,hcase⟩ := hp
  let F := seed * (q.map g).prod
  let W := (w.map g).prod
  let T := (t.map g).prod
  let U := (u.map g).prod
  have hlen : q.length + w.length + t.length + u.length = xs.length := by
    simpa [add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+2) F := by
    have ht : Bounded (1+q.length+1) F :=
      convolution_norm_le_divisors_pow hs (hg.bound_list q)
    exact ht.mono (by omega)
  have hf' : Length k (mass v q + 1/100000) F := by
    rw [add_comm]
    exact hl.mul (hg.length_list q)
  have hw : Length k (mass v w) W := hg.length_list w
  have ht : Length k (mass v t) T := hg.length_list t
  have hu : Length k (mass v u) U := hg.length_list u
  refine ⟨F,W,T,U,⟨hf,(hg.bound_list w).mono (by omega),
    (hg.bound_list t).mono (by omega),(hg.bound_list u).mono (by omega),
    hf'.mono ha,hg.rough_list w,hg.rough_list t,hg.rough_list u,?_,?_⟩,?_⟩
  · intro i j l hi hj hl'
    exact (size_mul (hw i hi) (size_mul (ht j hj) (hu l hl'))).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        (by rwa [← add_assoc]))
  · exact fun i j l m => hsh _ _ _ _ _ hcase _ _ _ _
      (fits_coord hf' i) (fits_coord hw j) (fits_coord ht l) (fits_coord hu m)
  · have hh := (he.map g).prod_eq
    simp only [List.map_append,List.prod_append] at hh
    unfold F W T U
    rw [hh]
    simp only [mul_assoc]

end WangS2.Bins
end

end

section

/-! Upper tags and initial segment inequalities at the second cutoff. Adapted
from WangS1.Split in the Wang S4 development, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI
open WangS1.Split (acc term acc_zero acc_succ acc_fin term_fin term_out initial mem_initial)

variable {r k D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ}

theorem bin_nonneg (k p : ℕ) : 0 ≤ bin k p :=
  le_min (by norm_num [z]) (by positivity)

theorem bin_le (k p : ℕ) : bin k p ≤ z := min_le_left _ _

theorem bin_mono (k : ℕ) : Monotone (bin k) := by
  intro p q hp
  unfold bin tag
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hp)) (by positivity))

theorem bin_covers {p : ℕ} (hk : 0 < k)
    (hp : (p:ℝ) ≤ (2^k : ℝ) ^ z) :
    (p:ℝ) ≤ (2^k : ℝ) ^ bin k p := by
  unfold bin tag
  rcases min_choice z (((Nat.log 2 p + 1 : ℕ) : ℝ) / k) with h | h
  · rwa [h]
  rw [h,← Real.rpow_natCast_mul (by norm_num),mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_natCast]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le

theorem bin_log {p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    bin k p * Real.log (2^k : ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 p)
    (by exact_mod_cast Nat.pow_log_le_self 2 hp.ne' : (2:ℝ)^Nat.log 2 p ≤ p)
  rw [Real.log_pow] at hs ⊢
  have h := mul_le_mul_of_nonneg_right
    (min_le_right z (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k:ℝ)))
    (by positivity : (0:ℝ) ≤ k)
  rw [div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),Nat.cast_add,Nat.cast_one] at h
  rw [← mul_assoc,bin,tag,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right h h2.le).trans ?_
  linarith

theorem prefix_log_bound {δ : ℝ} (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^δ)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ δ + 1/100000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/100000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 100000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*100000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log hk0 (hp j)]

theorem mk_profile {A : ℝ} (hA : 2*z ≤ A) (hpos : ∀ i : ℕ, 0 ≤ term v (List.finRange r) i)
    (hcap : ∀ i : ℕ, term v (List.finRange r) i ≤ z)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ i : ℕ, i < r → Odd i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ A) :
    Profile A v (List.finRange r) := by
  have hs (i : ℕ) :
      acc v (List.finRange r) i + 2 * term v (List.finRange r) i ≤ A := by
    induction i with
    | zero => rw [acc_zero]; linarith [hcap 0]
    | succ i ih =>
      by_cases h : i+1 < r
      · by_cases he : Odd (i+1)
        · linarith [hc _ h he,hpos (i+1)]
        have ho : Odd i := by rw [Nat.odd_add_one] at he; exact of_not_not he
        rw [acc_succ]
        linarith [hc i (by omega) ho,hm (Nat.le_succ i)]
      rw [term_out (le_of_not_gt h),acc_succ]
      linarith [hpos i]
  refine ⟨hpos,hcap,hm,hs,?_⟩
  intro i ho
  by_cases h : i < r
  · exact hc i h ho
  have hh := hs i
  rw [term_out (le_of_not_gt h)] at hh ⊢
  linarith

theorem bin_profile {d : ℝ} (hd : 2*z ≤ d) (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^d) (h : tupleRosserCut D false x) :
    Profile (d+1/100000) (fun j => bin k (x j)) (List.finRange r) := by
  have hpos (i : ℕ) : 0 ≤ term (fun j => bin k (x j)) (List.finRange r) i := by
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt hi)]
  apply mk_profile (by linarith only [hd]) hpos
  · intro i
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_le _ _
    rw [term_out (le_of_not_gt hi)]; norm_num [z]
  · intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ (h.1.antitone hij)
    rw [term_out (le_of_not_gt hj)]
    exact hpos i
  · intro i hi ho
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j (by simpa [j,Nat.even_add_one])
    have he : Iic j = initial r (i+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
    rw [he] at hj
    have h₀ := prefix_log_bound hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [term_fin hi]
    change acc _ _ _ + 3 * bin k (x j) ≤ _
    linarith

end WangS2.Bins

end
end

section

/-! Assembly of the moving-level progression estimate and a separately
charged pointwise defect. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open ArithmeticFunction (vonMangoldt)
open FIGold (upperSum)
open private FIGold.upper_brun_weights from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.UpperWeights

def charge (N : ℕ) (aU : ArithmeticFunction ℝ) (E : ℕ → ℝ) :=
  ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * (divisorSum aU (N-n) * E (N-n))

structure CapSeed (η e : ℝ) (N : ℕ) (aU : ArithmeticFunction ℝ) : Prop where
  seed : Seed η N aU
  nonneg : ∀ m ≠ 0, 0 ≤ divisorSum aU m
  positive : 0 ≤ oddTotientMass (smallLevel N) aU
  mass : oddTotientMass (smallLevel N) aU ≤
    rosserDensityProduct (primeSet η N) * Real.exp e

theorem step_cost {f e : ℝ} (hf : 0 ≤ f) (h : f ≤ e) :
    f * Real.exp f ≤ e * Real.exp e :=
  mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (hf.trans h)

theorem upper_seed {η f e : ℝ} {N : ℕ} {aL aU : ArithmeticFunction ℝ}
    (hs : SeedPair η f N aL aU) (h : f ≤ e) : CapSeed η e N aU := by
  refine ⟨hs.upper,?_,(density_nonneg _ _).trans hs.massV,
    hs.massU.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (density_nonneg _ _))⟩
  intro m hm
  refine le_trans ?_ (hs.pointwise m hm).2
  unfold sieveSetIndicator
  split <;> norm_num

theorem seed_mono {η f e : ℝ} {N : ℕ} {aL aU : ArithmeticFunction ℝ}
    (hs : SeedPair η f N aL aU) (hf : 0 ≤ f) (h : f ≤ e) : SeedPair η e N aL aU :=
  ⟨hs.lower,hs.upper,hs.pointwise,
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (step_cost hf h) _) (density_nonneg _ _)).trans
      hs.massL,(upper_seed hs h).mass,hs.massV,hs.massLU⟩

def Estimates (d cost : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f η₀ : ℝ, 0 < f ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → η < 1/100000 →
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ aL aU : ArithmeticFunction ℝ, Seed η N aL → CapSeed η f N aU →
      ∃ (L : ArithmeticFunction ℝ) (D : ℕ) (E : ℕ → ℝ),
        HasPrimeSupport (Q η N) L ∧ Supported (level d N) L ∧
        oddTotientMass (level d N) (lo d η N) ≤ oddTotientMass (level d N) L ∧
        smallLevel N * level d N ≤ D ∧
        (∀ m ≠ 0, divisorSum L m ≤ sieveSetIndicator (Q η N) m + E m) ∧
        (N:ℝ) * oddTotientMass D (weight η N aL aU L) ≤
          upperSum N (weight η N aL aU L) + δ * base N ∧
        charge N aU E ≤ (cost + δ) * base N

/-- The Brun seed may be taken below any prescribed positive threshold.
Adapted from WangSieve.exists_seed_pair and the Apache-2.0 UpperBrun
construction of FouvryIwaniec1983GoldbachUpperBound34over9. -/
theorem small_seed {e η₀ : ℝ} (he : 0 < e) (hη₀ : 0 < η₀) :
    ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η < 1/100000 ∧
      ∀ᶠ N : ℕ in atTop, ∃ aL aU, SeedPair η e N aL aU := by
  obtain ⟨M,hM,hsmall⟩ := FIGold.upper_brun_weights e he
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  let η := min (η₀/2) ((1/200000)/(M:ℝ))
  have hη : 0 < η := lt_min (half_pos hη₀) (by positivity)
  have hηM : η ≤ (1/200000)/(M:ℝ) := min_le_right _ _
  have hη' : η < 1/100000 :=
    hηM.trans_lt ((div_le_self (by norm_num : (0:ℝ) ≤ 1/200000) hm').trans_lt (by norm_num))
  refine ⟨η,hη,(min_le_left _ _).trans_lt (half_lt_self hη₀),hη',?_⟩
  filter_upwards [(floor_power_tendsto hη).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hz hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbudget : ⌊(N:ℝ)^η⌋₊ ^ M ≤ smallLevel N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^η)) M).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (((le_div_iff₀ hm).mp hηM).trans (by norm_num))
  have hp : primeSet η N ⊆ oddPrimesUpTo ⌊(N:ℝ)^η⌋₊ := filter_subset _ _
  obtain ⟨aL,aU,hs,hb,hpr,hpt,hL,hU,hV,hLU⟩ := hsmall _ _ hz hbudget _ hp
  refine ⟨aL,aU,⟨fun n hn => (hs n hn).1,fun n => (hb n).1,?_⟩,
    ⟨fun n hn => (hs n hn).2,fun n => (hb n).2,?_⟩,hpt,hL,hU,hV,hLU⟩
  · exact fun n hn p hp' => Classical.byContradiction (fun h => hn (hpr n p hp' h).1)
  · exact fun n hn p hp' => Classical.byContradiction (fun h => hn (hpr n p hp' h).2)

theorem close {d cost : ℝ} (hd : 49/100 ≤ d) (hd' : d < 4*z)
    (hcost : goal + cost ≤ rate d) (est : Estimates d cost) : SiftedLower := by
  intro ε he
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨e,hep,hmass⟩ := main_mass hd hd' hδ
  obtain ⟨f,η₀,hf,hη₀,hest⟩ := est _ hδ
  have hef := lt_min hep hf
  obtain ⟨η,hη,hlow,hη',hseed⟩ := small_seed hef hη₀
  have hηz : η ≤ z := hη'.le.trans (by norm_num [z])
  apply eventually_of_block
  filter_upwards [hest η hη hlow hη',eventually_on_block hmass,
    eventually_on_block hseed,eventually_on_block eventual_hi,
    eventually_on_block (eventually_gt_atTop 1)] with k hwork hmain hsmall hu hnum N hl hr heven
  have hN : 1 < N := hnum N hl
  obtain ⟨aL,aU,hs⟩ := hsmall N hl
  obtain ⟨L,D,E,hp,hS,hb,hD,hpoint,hAP,hfee⟩ :=
    hwork N heven hl hr aL aU hs.lower (upper_seed hs (min_le_right _ _))
  have hm := hmain N hl η hηz aL aU (seed_mono hs hef.le (min_le_left _ _)) L hp hS hb D hD
  have hweight := weight_sum hN.le hηz hs hp (hu N hl η) hpoint
  have hc := mul_le_mul_of_nonneg_right hcost (base_pos universal_half hN).le
  unfold charge at hfee
  linarith only [hm,hAP,hweight,hfee,hc]

theorem close_5828 {cost : ℝ} (hc : cost ≤ 160408/10000000)
    (est : Estimates (5828/10000) cost) : SiftedLower :=
  close (by norm_num) (by norm_num [z]) ((add_le_add le_rfl hc).trans margin_5828) est

theorem margin_5792 : goal + 9883/10000000 ≤ rate (5792/10000) := by
  apply le_trans _ (rate_bound (by norm_num [z] : 2*z ≤ 5792/10000) 12)
  norm_num [goal,z,sum_range_succ]

theorem close_5792 {cost : ℝ} (hc : cost ≤ 9883/10000000)
    (est : Estimates (5792/10000) cost) : SiftedLower :=
  close (by norm_num) (by norm_num [z]) ((add_le_add le_rfl hc).trans margin_5792) est

end WangS2
end

end

section

/-! Elementary facts on the product of the marked primes and on the
short upper sieve. Based on WangSieve.Marked, Support and Mass (Apache-2.0). -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Dyadic2k.RI
open WangS7 (FlexSplit FourChoice Shape hbMax)

def marks (R : Row) (k N : ℕ) (η : ℝ) :=
  marked (fun _ => R k) 0 (Q η N)

def short (X : Scale) (N : ℕ) (η : ℝ) :=
  rosserArithmeticWeight (band η X.u N) (level X.b N) true

def rest (R : Row) (X : Scale) (k N : ℕ) (η : ℝ) :=
  marks R k N η * short X N η

def full (R : Row) (X : Scale) (k N : ℕ) (η : ℝ) (seed : ArithmeticFunction ℝ) :=
  seed * rest R X k N η

def bound (X : Scale) (k : ℕ) := ⌊((2^k:ℕ):ℝ)^X.t⌋₊

def Split (sh : Shape) (R : Row) (X : Scale) : Prop :=
  ∀ η : ℝ, 0 < η → η < X.u → η < 1/100000 →
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ seed, Seed η N seed →
      FlexSplit (FourChoice sh) J k (↑(full R X k N η seed) : ℕ → ℝ)

variable {R : Row} {X : Scale} {k N n q : ℕ} {η : ℝ}

theorem marks_data (h : Legal R X k N η) (hn : marks R k N η n ≠ 0) :
    n ∈ ((Q η N).prod id).divisors ∧ Odd n ∧ n ≤ bound X k := by
  obtain ⟨hd,ho,_⟩ := marked_nonzero (fun _ hp => band_info hp) hn
  refine ⟨hd,ho,?_⟩
  obtain ⟨s,hs,rfl⟩ := marked_support hn
  exact Nat.le_floor (h s hs).1

theorem marks_mass (h : Legal R X k N η) :
    oddTotientMass (bound X k) (marks R k N η) = mass R k N η := by
  have hp (p) (hq : p ∈ Q η N) := (band_info hq).1
  rw [oddMass_on_sets hp _ (fun _ hn => marks_data h hn), mass, sets, badSets, sum_filter]
  apply sum_congr rfl
  intro s hs
  rw [marks,marked_prod hp (mem_powerset.mp hs)]
  split <;> simp

theorem mass_nonneg (R : Row) (k N : ℕ) (η : ℝ) : 0 ≤ mass R k N η := by
  refine sum_nonneg fun s hs => prod_nonneg fun p hp => ?_
  exact (phiWeight_bounds (band_gt ((mem_badSets.mp hs).1 hp)).2).1

theorem marks_short (h : Legal R X k N η)
    (hn : marks R k N η n ≠ 0) (hq : short X N η q ≠ 0) :
    Nat.Coprime n q := by
  obtain ⟨_,_,hsub,hb,_⟩ := marked_nonzero (fun _ hp => band_info hp) hn
  obtain ⟨_,_,_,hdsub⟩ := rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hq
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpn,show n ≠ 0 by rintro rfl; simp at hn⟩
  have hq' := Nat.mem_primeFactors.mpr ⟨hp,hpq,show q ≠ 0 by rintro rfl; simp at hq⟩
  exact ((h _ (mem_badSets.mpr ⟨hsub,hb⟩)).2 p hp').not_ge (band_mem.mp (hdsub hq')).2.2.2.2

theorem short_sub (hN : 1 ≤ N) : band η X.u N ⊆ Q η N := by
  exact sdiff_subset_sdiff (primeSet_mono hN X.hz) (Subset.refl _)

theorem rest_prime (hN : 1 ≤ N) :
    HasPrimeSupport (Q η N) (rest R X k N η) := by
  apply prime_support_mul
  · exact fun _ hn => (marked_nonzero (fun _ hp => band_info hp) hn).2.2.1
  · exact fun _ hn => (rosserArithmeticWeight_support _ _ _
      (fun _ hp => band_info hp) hn).2.2.2.trans (short_sub hN)

theorem marks_support (h : Legal R X k N η) :
    Supported (bound X k) (marks R k N η) := by
  intro n h'
  by_contra hn
  exact h' (marks_data h hn).2

theorem short_support : Supported (level X.b N) (short X N η) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem rest_support (h : Legal R X k N η) :
    Supported (bound X k * level X.b N) (rest R X k N η) :=
  oddSupport_convolution le_rfl (marks_support h) short_support

theorem full_prime {seed : ArithmeticFunction ℝ} (hN : 1 ≤ N)
    (hη : η ≤ z) (hs : Seed η N seed) :
    HasPrimeSupport (primeSet z N) (full R X k N η seed) := by
  rw [← band_union hN hη]
  exact prime_support_mul (prime_support_le hs.prime subset_union_left)
    (prime_support_le (rest_prime hN) subset_union_right)

theorem full_size {seed : ArithmeticFunction ℝ} (hs : Seed η N seed) (n : ℕ) :
    |full R X k N η seed n| ≤ (n.divisors.card:ℝ)^2 := by
  unfold full rest
  refine convolution_abs_le_divisors_pow (J := 0) (K := 1)
    (fun n => by simpa only [pow_zero] using hs.bounded n) ?_ n
  refine convolution_abs_le_divisors_pow (J := 0) (K := 0) ?_ ?_
  · intro d
    rw [pow_zero]
    exact marked_bounded (fun _ hp => band_info hp) d
  · intro d
    rw [pow_zero]
    exact rosserArithmeticWeight_abs_le_one _ _ _ _

end WangS2.Repair
end

end

section

/-! Splitting the real parts of four complex arithmetic functions.
Derived from the Wang S7 real expansion and the Wang S4 Fourier
decomposition, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS4.Pack
open WangS7 (Shape FourPlan APFactor FourChoice conv3 PrimeSupport)

variable {sh : Shape}

abbrev Bits := Bool × WangS4.Pack.Choice

def signed4 (v : Bits) (z : ℂ) := signed v.2 (z * WangS4.Pack.unit v.1)

theorem real_four (z a b c d : ℂ) :
    (z * (a * (b*(c*d)))).re =
      ∑ v : Bits, signed4 v z *
        (comp v.1 a * (comp v.2.1 b * (comp v.2.2.1 c * comp v.2.2.2 d))) := by
  unfold Bits
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold signed4
  have h (i : Bool) :
      (∑ v : WangS4.Pack.Choice, signed v (z * WangS4.Pack.unit i) *
        (comp i a * (comp v.1 b * (comp v.2.1 c * comp v.2.2 d)))) =
      comp i a * ((z * WangS4.Pack.unit i) * (b*(c*d))).re := by
    rw [real_triple,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,h]
  simp [comp,WangS4.Pack.unit,Complex.mul_re,Complex.mul_im]
  ring

theorem signed4_le (v : Bits) (z : ℂ) : |signed4 v z| ≤ ‖z‖ := by
  refine (signed_le _ _).trans_eq ?_
  rw [norm_mul]
  cases h : v.1 <;> simp [WangS4.Pack.unit]

variable {k M J : ℕ} {ν : ℝ} {f W T U : ArithmeticFunction ℂ}

def right (v : Bits) (W T U : ArithmeticFunction ℂ) : ℕ → ℝ :=
  conv3 (coord v.2.1 W) (coord v.2.2.1 T) (coord v.2.2.2 U)

theorem conv4_coord (v : Bits) (z : ℂ) (n : ℕ) :
    signed4 v z * divisorConvolution (coord v.1 f) (right v W T U) n =
    ∑ a ∈ n.divisors, ∑ b ∈ (n/a).divisors, ∑ c ∈ (n/a/b).divisors,
      signed4 v z * (comp v.1 (f a) *
        (comp v.2.1 (W b) * (comp v.2.2.1 (T c) * comp v.2.2.2 (U (n/a/b/c))))) := by
  simp only [divisorConvolution,right,conv3,coord,mul_sum]
  rfl

theorem real_coord (z : ℂ) (n : ℕ) :
    (z * (f*(W*(T*U))) n).re =
      ∑ v : Bits, signed4 v z * divisorConvolution (coord v.1 f) (right v W T U) n := by
  simp_rw [conv4_coord]
  rw [convolution_apply,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  exact sum_congr rfl fun c _ => real_four _ _ _ _ _

theorem real_plan (h : Placed sh M k ν f W T U) (hM : M ≤ J) (v : Bits) :
    FourPlan sh (2^k) J ν (coord v.1 f) (coord v.2.1 W) (coord v.2.2.1 T)
      (coord v.2.2.2 U) := by
  refine ⟨h.shape _ _ _ _, fun n => ⟨coord_le _ (h.w.mono hM) n,coord_le _ (h.t.mono hM) n,
      coord_le _ (h.u.mono hM) n⟩,?_⟩
  intro a b c ha hb hc
  have hw := coord_zero _ ha
  have ht := coord_zero _ hb
  have hu := coord_zero _ hc
  exact ⟨PrimeSupport.mul (h.roughW _ hw) (PrimeSupport.mul (h.roughT _ ht) (h.roughU _ hu)),
    by simpa using h.size a b c hw ht hu⟩

theorem real_pair (h : Placed sh M k ν f W T U) (hJ : M+M+1+(M+M+1)+1 ≤ J) (v : Bits) :
    APFactor J k ν (coord v.1 f) (right v W T U) ∧
    FourChoice sh (2^k) J ν (coord v.1 f) (right v W T U) := by
  have hM : M ≤ J := by omega
  have hp := real_plan h hM v
  have hr (n : ℕ) : |right v W T U n| ≤ (n.divisors.card:ℝ)^J := by
    have hs (m : ℕ) := convolution_abs_le_divisors_pow
      (coord_le v.2.2.1 h.t) (coord_le v.2.2.2 h.u) m
    have ht := convolution_abs_le_divisors_pow (coord_le v.2.1 h.w) hs n
    have he : right v W T U n =
        (coord v.2.1 W * (coord v.2.2.1 T * coord v.2.2.2 U)) n := by
      simp only [right,conv3,divisorConvolution,convolution_apply]
    rw [he]
    by_cases hn : n = 0
    · subst n; simp
    have hc : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
    exact ht.trans (pow_le_pow_right₀ hc (by omega))
  refine ⟨⟨fun n => ⟨coord_le _ (h.α.mono hM) n,hr n⟩,?_⟩,_,_,_,hp,rfl⟩
  intro n
  constructor
  · intro he
    by_contra hn
    exact he.not_ge (Nat.le_floor (by simpa using h.left _ (coord_zero _ hn)))
  · intro he
    by_contra hn
    exact he.not_ge (Nat.le_floor (hp.right hn).2)

end WangS2.Bins
end

end

section

/-! Restrict the expansion to whole dyadic tuples. The use of the
actual prime sets here preserves the condition on initial segments.
Based on WangS4.Pack.SafeBox (Apache-2.0). -/
noncomputable section
namespace WangS2.Bins
open WangSieve Finset Dyadic2k.RI
open scoped Classical

structure Frame (k D : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ D
  level_cap : D ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^z
  cap' : ∀ p ∈ P, p ≤ 2^k

variable {r k D R : ℕ} {η d : ℝ} {x j : Fin r → ℕ} {P : Finset ℕ}
  {S : Policy} {B : Bad}

def kept (S : Policy) (k D r : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r D false).filter fun j => S (fun t => tag k (j t))

def selected (S : Policy) (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ j ∈ kept S k D r P, rosserBoxCount P j D false d

theorem weight_eq (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) :
    (fun i => bin k (x i)) = (fun i => tag k (j i)) := by
  funext i
  rw [bin,(mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2]

theorem profile_of_box (f : Frame k D P) (hd : 2*z ≤ d) (hk : (r+2)*100000 ≤ k)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^d) (hj : j ∈ boxProfiles P (2^k) r D false) :
    Profile (d+1/100000) (fun i => tag k (j i)) (List.finRange r) := by
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  rw [← weight_eq hx]
  exact bin_profile hd hk
    (fun i => (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) hD ht

theorem flag_iff (f : Frame k D P) (hb : Matches k B S) {n : ℕ}
    (hne : rosserBoxCount P j D false n ≠ 0) :
    ¬ Covered B n.primeFactors ↔ S (fun i => tag k (j i)) := by
  unfold rosserBoxCount at hne
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  have ht : tupleRosserCut D false x ∧ (∏ t,x t) = n := by
    by_contra h
    exact hn (ite_eq_right h)
  have hm (i : Fin r) : x i ∈ P := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hs := (tuple_primes_facts ht.1.1 (fun i => f.prime _ (hm i))).1
  rw [ht.2] at hs
  rw [hs,← weight_eq hx]
  exact hb x ht.1.1

theorem selected_eq (f : Frame k D P) (hb : Matches k B S) (n : ℕ) :
    selected S k D r P n = if Covered B n.primeFactors then 0
      else rosserDegreeCount P r D false n := by
  rw [selected,kept,sum_filter,rosserDegreeCount,rosser_group_by_bins P (2^k) r D n false f.cap']
  by_cases hc : Covered B n.primeFactors
  · rw [ite_eq_left hc]
    apply sum_eq_zero
    intro j _
    by_cases he : rosserBoxCount P j D false n = 0
    · simp [he]
    exact ite_eq_right (fun h => ((flag_iff f hb he).mpr h) hc)
  rw [ite_eq_right hc]
  apply sum_congr rfl
  intro j _
  by_cases he : rosserBoxCount P j D false n = 0
  · simp [he]
  exact ite_eq_left ((flag_iff f hb he).mp hc)

theorem rank_expansion (f : Frame k D P) (hb : Matches k B S)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (d : ℕ) :
    goodLower B P D d =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (selected S k D r.val P d).re := by
  rw [goodLower_apply]
  simp_rw [selected_eq f hb d]
  by_cases hc : Covered B d.primeFactors
  · simp [hc]
  simp only [ite_eq_right hc]
  simp_rw [← rosser_degree_eq_count P D _ d false f.prime]
  change mainRosser P D false d = _
  by_cases hd : rosserPermitted P D false d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]

end WangS2.Bins
end

end

section

/-! Uniform Mertens control on all prime labels with tag at least
one thousandth. Adapted from WangSieve.Harmonic and the Wang S7
interval placement construction, Apache-2.0. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve
open WangS2.Bins (bin bin_le bin_log bin_covers bin_mono)
open WangS7.Poly.Transfer (Regular)

private theorem bin_lower_log {k p : ℕ} {a : ℝ} (hk : 0 < k) (hp : 2 < p)
    (ha : a ≤ bin k p) :
    a * ((k:ℝ) * Real.log 2) ≤ Real.log ((p-1:ℕ):ℝ) + 2 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have h₂ : Real.log p ≤ Real.log 2 + Real.log ((p-1:ℕ):ℝ) := by
    rw [← Real.log_mul (by norm_num) h₀.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show p ≤ 2*(p-1) by omega))
  have h := bin_log hk (show 0 < p by omega)
  rw [Real.log_pow] at h
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans (by linarith only [h,h₂])

private theorem bin_upper_log {k p : ℕ} {b : ℝ} (hk : 0 < k) (hp : 2 < p)
    (hb : bin k p ≤ b) (hc : (p:ℝ) ≤ (2^k:ℝ)^z) :
    Real.log p ≤ b * ((k:ℝ) * Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h := Real.log_le_log hp0 (bin_covers hk hc)
  rw [Real.log_rpow (by positivity), Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))

private theorem harmonic_ratio {X Y : ℕ} {a b δ t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hx : 0 < Real.log X) (hy : 0 < Real.log Y)
    (hl : a*t ≤ Real.log X + 2 * Real.log 2) (hu : Real.log Y ≤ b*t)
    (he : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t)) :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (b/a) + δ := by
  have hb := ha.trans_le hab
  have hx' : a*t ≤ (1+δ)*Real.log X := by
    linarith only [he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+δ)]
  have hratio : Real.log Y / Real.log X ≤ b / a * (1+δ) := by
    rw [div_le_iff₀ hx, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hx' hb.le, mul_le_mul_of_nonneg_right hu ha.le]
  have h := Real.log_le_log (div_pos hy hx) hratio
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]

theorem prime_harmonic (ε a₀ : ℝ) (he : 0 < ε) (ha₀ : 0 < a₀) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ 2 < p) → ∀ a b : ℝ, a₀ ≤ a → a ≤ b → b ≤ 1 →
    (∀ p ∈ Q, a ≤ bin k p ∧ bin k p ≤ b ∧ (p:ℝ) ≤ (2^k:ℝ)^z) →
    (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM,hgap⟩ := phiWeight_gap hδ
  let C := max (Real.log M + 2 * Real.log 2) (2 * Real.log 2 * (1+δ) / δ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (C / (a₀*Real.log 2)), eventually_gt_atTop 0] with k hbig hk Q hp a b h₀ hab _ hb
  have ha := ha₀.trans_le h₀
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) he.le
  let p := Q.min' hne
  let Y := Q.max' hne
  let X := p-1
  have hmin : p ∈ Q := Q.min'_mem hne
  have hmax : Y ∈ Q := Q.max'_mem hne
  have hpx := (hp p hmin).2
  have hpy := (hp Y hmax).2
  have hx : 0 < Real.log X := Real.log_pos
    (by exact_mod_cast (show 1 < X by unfold X; omega))
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let t := (k:ℝ) * Real.log 2
  have hc : C ≤ a*t := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < a₀ * Real.log 2)).mp hbig
    calc
      _ ≤ a₀ * t := h₁.trans_eq (by unfold t; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₀ (by unfold t; positivity)
  have hlo := bin_lower_log hk hpx (hb p hmin).1
  have hhi := bin_upper_log hk hpy (hb Y hmax).2.1 (hb Y hmax).2.2
  have hMX : M ≤ X := by
    have h₁ : Real.log M + 2 * Real.log 2 ≤ a*t := (le_max_left _ _).trans hc
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by unfold X; omega)
    refine (Nat.cast_le (α := ℝ)).mp ((Real.log_le_log_iff hM0 hX0).mp ?_)
    exact le_of_add_le_add_right (h₁.trans hlo)
  have hXY : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hmin)
  have hlow (r) (hr : r ∈ Q) : X < r :=
    lt_of_lt_of_le (Nat.sub_lt (by omega : 0 < p) (by decide : 0 < 1)) (Q.min'_le r hr)
  have hratio : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hc)
  have h₁ := harmonic_ratio ha hab hδ hx hy hlo hhi hratio
  have h₂ := hgap X Y hMX hXY Q hp hlow (fun r hr => Q.le_max' r hr)
  unfold δ at *
  linarith only [h₁,h₂]

theorem regular_general {ε a : ℝ} (hε : 0 < ε) (ha : ε < a) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, N ≤ 2^k → ∀ η : ℝ,
      Regular ((Q η N).filter fun p => a ≤ bin k p) (bin k) phiWeight ε := by
  filter_upwards [prime_harmonic ε a hε (hε.trans ha)] with k hk N hN η
  let S := (Q η N).filter fun p => a ≤ bin k p
  have hb (p : ℕ) (hp : p ∈ S) : a ≤ bin k p ∧ bin k p ≤ 1 :=
    ⟨(mem_filter.mp hp).2,(bin_le _ _).trans (by norm_num [z])⟩
  have hp (p : ℕ) (h : p ∈ S) := band_gt (mem_filter.mp h).1
  have hc (p : ℕ) (h : p ∈ S) : (p:ℝ) ≤ (2^k:ℝ)^z :=
    (band_mem.mp (mem_filter.mp h).1).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num [z]))
  refine ⟨bin_mono k,hε.le,fun p h => ⟨ha.trans_le (hb p h).1,(hb p h).2⟩,
    fun p h => (phiWeight_bounds (hp p h).2).1,?_⟩
  intro P ht l u hl hlu hh
  rcases P.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div hl).mpr hlu)) hε.le
  obtain ⟨p,hp'⟩ := hne
  have h₀ : max l a ≤ min u 1 :=
    (max_le (hh p hp').1 (hb p (ht hp')).1).trans (le_min (hh p hp').2 (hb p (ht hp')).2)
  refine (hk P (fun p h => hp p (ht h)) _ _ (le_max_right _ _) h₀ (min_le_right _ _)
    (fun q hq => ⟨max_le (hh q hq).1 (hb q (ht hq)).1,
      le_min (hh q hq).2 (hb q (ht hq)).2,hc q (ht hq)⟩)).trans ?_
  have hn := hl.trans_le (le_max_left l a)
  have hu := hn.trans_le h₀
  exact add_le_add (Real.log_le_log (div_pos hu hn) (div_le_div₀
    (hl.trans_le hlu).le (min_le_left _ _) hl (le_max_left _ _))) le_rfl

theorem regular :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, N ≤ 2^k → ∀ η : ℝ,
      Regular ((Q η N).filter fun p => 1/1000 ≤ bin k p) (bin k) phiWeight (1/10000000) :=
  regular_general (by norm_num) (by norm_num)

end WangS2.Repair
end

end

section

/-! Progression transfer for the three terms of a presieved lower
weight. The seed correction is supported below the high-modulus
window, hence needs no splitting certificate. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open WangS7 (Choice hbMax limit r7Above FlexSplit)
open FIGold (upperSum)

theorem margin_5824 : goal + 144016/10000000 ≤ rate (5824/10000) := by
  apply le_trans _ (rate_bound (by norm_num [z] : 2*z ≤ 5824/10000) 12)
  norm_num [goal,z,sum_range_succ]

theorem close_5824 {cost : ℝ} (hc : cost ≤ 144016/10000000)
    (est : Estimates (5824/10000) cost) : SiftedLower :=
  close (by norm_num) (by norm_num [z]) ((add_le_add le_rfl hc).trans margin_5824) est

namespace AP
variable {d η δ t : ℝ} {k N J : ℕ} {ch : Choice}
  {aL aU a L : ArithmeticFunction ℝ}

def Lower (ch : Choice) (J k N : ℕ) (δ : ℝ) : Prop :=
  ∀ w : ArithmeticFunction ℝ, Supported (hbMax k) w →
    (∀ r, w r ≠ 0 → Nat.Coprime N r) → (∀ r, |w r| ≤ (r.divisors.card : ℝ)^1) →
    FlexSplit ch J k (↑w : ℕ → ℝ) →
    (N:ℝ) * oddTotientMass (hbMax k) w ≤ upperSum N w + δ*base N

theorem budget (hu : N ≤ 2^k) (hd : 0 ≤ d) (ht : 1/100000+d ≤ t) :
    smallLevel N * level d N ≤ ⌊((2^k:ℕ):ℝ)^t⌋₊ := by
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have h₁ := dyadic_one k
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^d :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn hd)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le h₁)]
      exact Real.rpow_le_rpow_of_exponent_le h₁ ht

theorem quiet (hu : N ≤ 2^k) (ha : Seed η N a) :
    FlexSplit ch J k (↑(a*hi η N) : ℕ → ℝ) := by
  have h := oddSupport_convolution
    (budget hu (by norm_num : (0:ℝ) ≤ 49/100)
      (by norm_num : (1:ℝ)/100000+49/100 ≤ 49999/100000)) ha.support (hi_support (η := η))
  intro ν _ _
  refine ⟨0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,?_,fun i => Fin.elim0 i,?_⟩
  · simp only [abs_zero,sum_const_zero]
    positivity
  · intro n hn
    have hl := (mem_Ioc.mp (mem_filter.mp hn).1).1
    simpa using h n (fun hr => hl.not_ge hr.2)

theorem single (hd : 0 ≤ d) (hd' : 1/100000+d ≤ limit) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hη : η ≤ z) (ha : Seed η N a) (hp : HasPrimeSupport (Q η N) L)
    (hS : Supported (level d N) L) (hb : ∀ n, |L n| ≤ 1)
    (h : Lower ch J k N δ) (hsp : FlexSplit ch J k (↑(a*L) : ℕ → ℝ)) :
    (N:ℝ) * oddTotientMass (hbMax k) (a*L) ≤ upperSum N (a*L) + δ * base N := by
  have hpr : HasPrimeSupport (primeSet z N) (a*L) := by
    rw [← band_union hN hη]
    exact prime_support_mul (prime_support_le ha.prime subset_union_left)
      (prime_support_le hp subset_union_right)
  refine h _ (oddSupport_convolution (budget hu hd hd') ha.support hS) ?_ ?_ hsp
  · exact fun _ hn => prime_support_coprime (fun _ hm => (primeSet_mem.mp hm).2.2.1) hpr hn
  · exact convolution_abs_le_divisors_pow (J := 0) (K := 0)
      (fun n => by simpa only [pow_zero] using ha.bounded n)
      (fun n => by simpa only [pow_zero] using hb n)

theorem negative (ha : Seed η N a) : Seed η N (-a) := by
  refine ⟨fun n hn => ?_,fun n => ?_,fun n hn => ha.prime n ?_⟩
  · simp only [neg_apply,ha.support n hn,neg_zero]
  · simpa only [neg_apply,abs_neg] using ha.bounded n
  · simpa only [neg_apply,neg_ne_zero] using hn

theorem seed_error (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hη : η ≤ z) (ha : Seed η N a) (h : Lower ch J k N δ) :
    (N:ℝ) * oddTotientMass (hbMax k) (a*hi η N) ≤
      upperSum N (a*hi η N) + δ * base N :=
  single (by norm_num : (0:ℝ) ≤ 49/100) (by norm_num [WangS7.limit]) hu hN hη ha hi_prime
    hi_support (fun _ => rosserArithmeticWeight_abs_le_one _ _ _ _) h (quiet hu ha)

private theorem mass_add (D : ℕ) (f g : ArithmeticFunction ℝ) :
    oddTotientMass D (f+g) = oddTotientMass D f + oddTotientMass D g := by
  simp only [oddTotientMass,add_apply,add_div,sum_add_distrib]

private theorem weighted_add (N : ℕ) (f g : ArithmeticFunction ℝ) :
    upperSum N (f+g) = upperSum N f + upperSum N g := by
  simp only [upperSum,divisorSum,add_apply,sum_add_distrib,mul_add]

theorem assemble (hd : 0 ≤ d) (hd' : 1/100000+d ≤ limit)
    (hu : N ≤ 2^k) (hN : 1 ≤ N) (hη : η ≤ z)
    (hl : Seed η N aL) (hr : Seed η N aU) (hp : HasPrimeSupport (Q η N) L)
    (hS : Supported (level d N) L) (hb : ∀ n, |L n| ≤ 1)
    (h : Lower ch J k N (δ/3)) (hsp : FlexSplit ch J k (↑(aU*L) : ℕ → ℝ)) :
    (N:ℝ) * oddTotientMass (hbMax k) (weight η N aL aU L) ≤
      upperSum N (weight η N aL aU L) + δ * base N := by
  have hm := single hd hd' hu hN hη hr hp hS hb h hsp
  have h₁ := seed_error hu hN hη hl h
  have h₂ := seed_error hu hN hη (negative hr) h
  unfold weight presievedLower
  rw [sub_eq_add_neg,add_mul,mass_add,mass_add,weighted_add,weighted_add]
  linarith only [hm,h₁,h₂]

end AP
end WangS2
end

end

section

/-! Dyadic support of all repaired weights, with an automatic
decomposition when the full exponent is at most 0.49999. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Dyadic2k.RI
open WangS7 (FourChoice FlexSplit Shape hbMax limit)

variable {R : Row} {X : Scale} {k N : ℕ} {η e M : ℝ}
  {seed : ArithmeticFunction ℝ} {sh : Shape}

theorem Scale.b_pos (X : Scale) : 0 < X.b := by linarith [X.hu,X.hg]

theorem budget (hu : N ≤ 2^k) {t : ℝ} (h : X.t+X.b+1/100000 ≤ t) :
    smallLevel N * (bound X k * level X.b N) ≤ ⌊((2^k:ℕ):ℝ)^t⌋₊ := by
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have h₁ := dyadic_one k
  have h₀ := zero_lt_one.trans_le h₁
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) *
          (((2^k:ℕ):ℝ)^X.t * ((2^k:ℕ):ℝ)^X.b) :=
      mul_le_mul
        ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
          (Real.rpow_le_rpow (by positivity) hn (by norm_num)))
        (mul_le_mul (Nat.floor_le (by positivity))
          ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^X.b)).trans
            (Real.rpow_le_rpow (by positivity) hn X.b_pos.le))
          (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h₀,← Real.rpow_add h₀,add_comm (1/100000:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le h₁ h

theorem full_support (hu : N ≤ 2^k) (h : Legal R X k N η)
    (hs : Seed η N seed) : Supported (hbMax k) (full R X k N η seed) :=
  oddSupport_convolution (budget hu X.fit) hs.support (rest_support h)

theorem low_split (h : Fit R X M) (hlow : Low X) : Split sh R X := by
  intro η _ _ _
  refine ⟨0,?_⟩
  filter_upwards [h] with k hh N _ hl hu s hs ν _ _
  have hsupp := oddSupport_convolution (budget hu hlow) hs.support (rest_support (hh N hl hu η).1)
  refine ⟨0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,?_,fun i => Fin.elim0 i,?_⟩
  · simp only [abs_zero,sum_const_zero]
    positivity
  intro n hn
  have hlt := (mem_Ioc.mp (mem_filter.mp hn).1).1
  simpa [full] using hsupp n (fun hr => hlt.not_ge hr.2)

theorem mass_eq (hu : N ≤ 2^k) (hN : 1 ≤ N) (hs : Seed η N seed)
    (h : Legal R X k N η) :
    oddTotientMass (hbMax k) (full R X k N η seed) =
      oddTotientMass (smallLevel N) seed *
        (mass R k N η * oddTotientMass (level X.b N) (short X N η)) := by
  have he := oddTotientMass_convolution (budget hu X.fit) hs.support
    (rest_support h) (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η z N)
      hs.prime (rest_prime hN))
  have hr := oddTotientMass_convolution (le_refl (bound X k * level X.b N))
    (marks_support h) (short_support (X := X) (η := η))
    (fun _ _ => marks_short h)
  rw [marks_mass h] at hr
  exact he.trans (congrArg (fun x : ℝ => oddTotientMass (smallLevel N) seed * x) hr)

def rate (X : Scale) (M e : ℝ) :=
  (densityLimit X.u + e) * (Real.exp e * (M * (upperThree + e)))

theorem rate_zero (X : Scale) (M : ℝ) : rate X M 0 = 4 / (3*X.u) * M := by
  have h := X.hu
  unfold rate densityLimit upperThree
  rw [Real.exp_neg, Real.exp_zero]
  field_simp
  ring

theorem upper_ratio (X : Scale) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass (level X.b N) (short X N η) ≤
          rosserDensityProduct (band η X.u N) * (upperThree + e) ∧
      densityRatio X.u N ≤ densityLimit X.u + e := by
  filter_upwards [band_upper_mass X.hu X.hg he,
    densityRatio_bounds X.hu (X.hz.trans (by norm_num [z])) he] with N hm hr η
  exact ⟨hm η,hr.2⟩

theorem full_density (hη : η ≤ X.u) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hs : CapSeed η e N seed) (he : 0 < e)
    (hleg : Legal R X k N η) (hm : mass R k N η ≤ M)
    (hr : oddTotientMass (level X.b N) (short X N η) ≤
      rosserDensityProduct (band η X.u N) * (upperThree + e)) :
    oddTotientMass (hbMax k) (full R X k N η seed) ≤
      rosserDensityProduct (primeSet X.u N) * (Real.exp e * (M * (upperThree + e))) := by
  rw [mass_eq hu hN hs.seed hleg,← density_split hN hη]
  have hQ := density_band_nonneg η X.u N
  have h3 := add_nonneg upperThree_pos.le he.le
  have h₁ := (mul_le_mul_of_nonneg_left hr (mass_nonneg R k N η)).trans
    (mul_le_mul_of_nonneg_right hm (mul_nonneg hQ h3))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs.positive
  have h₃ := mul_le_mul_of_nonneg_right hs.mass
    (mul_nonneg ((mass_nonneg R k N η).trans hm) (mul_nonneg hQ h3))
  refine (h₂.trans h₃).trans_eq ?_
  ring

theorem full_main (hη : η ≤ X.u) (hu : N ≤ 2^k) (hN : 1 < N)
    (hs : CapSeed η e N seed) (he : 0 < e)
    (hleg : Legal R X k N η) (hm : mass R k N η ≤ M)
    (hr : oddTotientMass (level X.b N) (short X N η) ≤
        rosserDensityProduct (band η X.u N) * (upperThree + e) ∧
      densityRatio X.u N ≤ densityLimit X.u + e) :
    (N:ℝ) * oddTotientMass (hbMax k) (full R X k N η seed) ≤ rate X M e * base N := by
  have hd := full_density hη hu hN.le hs he hleg hm hr.1
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ),← densityRatio_eq hN,mul_right_comm (densityRatio _ _)]
  apply mul_le_mul_of_nonneg_right _ (base_pos universal_half hN).le
  exact mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (Real.exp_pos e).le
    (mul_nonneg ((mass_nonneg R k N η).trans hm) (add_nonneg upperThree_pos.le he.le)))

end WangS2.Repair
end

end

section

/-! Pairing at the least prime gives a charge for each exceptional
initial segment. Any finite covering collection of repair rows is allowed.
Adapted from WangSieve.Pairing and Pointwise, Apache-2.0. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Dyadic2k.RI
open FIGold (upperSum)
open scoped Classical

variable {ι : Type*} [Fintype ι]
theorem mask_cover {bad : Bins.Bad} {Q S : Finset ℕ} {f : Finset ℕ → ℝ}
    (h : MaskData bad Q f) (hS : S ⊆ Q) (A : ι → Finset ℕ → Prop) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcover : ∀ q ∈ S, (∀ p ∈ S, q ≤ p) →
      ∀ i s, s ⊆ S → bad i s → q ∈ s → ∃ j, A j s ∧ 1 ≤ C j) :
    ∑ s ∈ S.powerset, mask bad f s ≤ (if S = ∅ then (1:ℝ) else 0) +
      ∑ i, ((badSets (fun _ => A i) 0 S).card : ℝ) * C i := by
  let loss := fun s : Finset ℕ => ∑ i, if A i s then C i else 0
  have hl (s : Finset ℕ) : 0 ≤ loss s := by
    apply sum_nonneg
    intro i _
    split
    · exact hC i
    · exact le_rfl
  have heq : ∑ s ∈ S.powerset, loss s =
      ∑ i, ((badSets (fun _ => A i) 0 S).card : ℝ) * C i := by
    unfold loss
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [← heq, ← sub_le_iff_le_add, ← sum_sub_distrib]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [powerset_empty, sum_singleton, ite_true]
    have h0 := h.le_one ∅ (empty_subset _)
    have h1 := hl ∅
    rw [mask, ite_eq_right (by simp [Covered])]
    linarith
  rw [ite_eq_right hne.ne_empty]
  let q := S.min' hne
  have hq : q ∈ S := S.min'_mem hne
  have hqmin : ∀ p ∈ S, q ≤ p := fun p hp => S.min'_le p hp
  rw [← insert_erase hq, sum_powerset_insert (notMem_erase q S), ← sum_add_distrib]
  apply sum_nonpos
  intro s hs
  have hs' := mem_powerset.mp hs
  have hsS := hs'.trans (erase_subset q S)
  have hsQ := hsS.trans hS
  have hmin : ∀ p ∈ s, q < p := by
    intro p hp
    obtain ⟨hnep,hpS⟩ := mem_erase.mp (hs' hp)
    exact lt_of_le_of_ne (hqmin p hpS) hnep.symm
  have ha := hl s
  have hb := hl (insert q s)
  by_cases h₁ : Covered bad s
  · have h₂ := (covered_insert hmin).mpr (Or.inl h₁)
    simp only [mask, ite_eq_left h₁, ite_eq_left h₂]
    linarith only [ha, hb]
  · by_cases h₂ : Covered bad (insert q s)
    · obtain ⟨i,hi⟩ := ((covered_insert hmin).mp h₂).resolve_left h₁
      obtain ⟨j,hj,hi1⟩ := hcover q hq hqmin i _ (insert_subset hq hsS) hi (mem_insert_self _ _)
      have hi2 : C j ≤ loss (insert q s) := by
        have ht : 0 ≤ (fun i => if A i (insert q s) then C i else 0) := by
          intro i
          simp only [Pi.zero_apply]
          split
          · exact hC i
          · exact le_rfl
        simpa only [ite_eq_left hj] using single_le_sum
          (f := fun i => if A i (insert q s) then C i else 0) (fun i _ => ht i) (mem_univ j)
      simp only [mask, ite_eq_right h₁, ite_eq_left h₂]
      linarith only [ha, hi1, hi2, h.le_one s hsQ]
    · simp only [mask, ite_eq_right h₁, ite_eq_right h₂]
      linarith only [ha, hb, h.pair q (hS hq) s hsQ hmin]


variable {B : Bins.Bad} {R : ι → Row} {X : ι → Scale} {k N m : ℕ} {d η : ℝ}

def defect (R : ι → Row) (X : ι → Scale) (k N : ℕ) (η : ℝ) (m : ℕ) :=
  ∑ i, divisorSum (rest (R i) (X i) k N η) m

theorem rest_sum {r : Row} {x : Scale} (h : Legal r x k N η) (hm : m ≠ 0) :
    divisorSum (rest r x k N η) m =
      ((badSets (fun _ => r k) 0 (Q η N ∩ m.primeFactors)).card : ℝ) *
        divisorSum (short x N η) m := by
  rw [rest, divisorSum_convolution_of_coprime
    (f := marks r k N η) (g := short x N η) (fun _ _ => marks_short h) hm]
  exact congrArg (fun a : ℝ => a * divisorSum (short x N η) m)
    (sum_marked (Q := Q η N) (bad := fun _ => r k) (i := 0)
      (fun _ h => (band_info h).1) hm)

theorem corrected (hN : 1 ≤ N) (ho : ∀ i s, B i s → Odd s.card)
    (hc : ∀ i s, B i s → ∃ j, R j k s)
    (hleg : ∀ i, Legal (R i) (X i) k N η)
    (hcut : ∀ p ∈ Q η N, p < level d N)
    (hup : ∀ i m, m ≠ 0 → sieveSetIndicator (band η (X i).u N) m ≤
      divisorSum (short (X i) N η) m) (hm : m ≠ 0) :
    divisorSum (goodLower B (Q η N) (level d N)) m ≤ sieveSetIndicator (Q η N) m +
      defect R X k N η m := by
  let S := Q η N ∩ m.primeFactors
  have hS : S ⊆ Q η N := inter_subset_left
  have hEmpty : S = ∅ ↔ ∀ p ∈ Q η N, ¬p ∣ m := by
    constructor
    · intro he p hp hd
      have h : p ∈ S := mem_inter.mpr
        ⟨hp, Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hd,hm⟩⟩
      rw [he] at h
      exact notMem_empty _ h
    · intro he
      exact eq_empty_iff_forall_notMem.mpr fun p hp =>
        he p (mem_inter.mp hp).1 (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2)
  have hI : sieveSetIndicator (Q η N) m = if S = ∅ then 1 else 0 := by
    rw [sieveSetIndicator]
    exact if_congr hEmpty.symm rfl rfl
  have hzero (i : ι) : 0 ≤ divisorSum (short (X i) N η) m := by
    refine le_trans ?_ (hup i m hm)
    unfold sieveSetIndicator
    split <;> norm_num
  have hd := lower_mask_data (fun _ hp => (band_info hp).1) hcut ho
  rw [good_on_divisors (Q := Q η N) (fun _ hp => band_info hp) hm, hI, defect]
  simp_rw [fun i => rest_sum (hleg i) hm]
  refine mask_cover hd hS (fun i => R i k) (fun i => divisorSum (short (X i) N η) m) hzero ?_
  intro q _ hmin i s hs hb hq
  obtain ⟨j,hj⟩ := hc i s hb
  refine ⟨j,hj,?_⟩
  have hz := (hleg j s (mem_badSets.mpr ⟨hs.trans hS,hj⟩)).2 q hq
  have hm' : ∀ p ∈ band η (X j).u N, ¬p ∣ m := by
    intro p hp hpm
    have hpS : p ∈ S := mem_inter.mpr
      ⟨short_sub hN hp,Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hpm,hm⟩⟩
    exact ((band_mem.mp hp).2.2.2.2.trans_lt hz).not_ge (Nat.cast_le.mpr (hmin _ hpS))
  have h := hup j m hm
  rwa [sieveSetIndicator,ite_eq_left hm'] at h

theorem charge_eq {seed : ArithmeticFunction ℝ} (hN : 1 ≤ N) (hs : Seed η N seed)
    (R : ι → Row) (X : ι → Scale) :
    charge N seed (defect R X k N η) = ∑ i, upperSum N (full (R i) (X i) k N η seed) := by
  unfold charge upperSum defect
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  refine sum_congr rfl (fun n hn => ?_)
  have hm := Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2
  rw [full,divisorSum_convolution_of_coprime (f := seed)
    (g := rest (R i) (X i) k N η)
    (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η z N)
      hs.prime (rest_prime hN)) hm]

theorem eventual_short (x : Scale) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ m ≠ 0,
      sieveSetIndicator (band η x.u N) m ≤ divisorSum (short x N η) m := by
  have hxb : x.u < x.b := by linarith [x.hu,x.hg]
  filter_upwards [cut_level x.hu.le zero_lt_one (by simpa using hxb : x.u*1 < x.b),
    (floor_power_tendsto (x.hu.trans hxb)).eventually_ge_atTop 2] with N hcut h2 η n hn
  rw [div_one, Real.rpow_one] at hcut
  have hD (p) (hp : p ∈ band η x.u N) : p < ⌊(N:ℝ)^x.b⌋₊ :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  exact (rosser_divisor_sum_sandwich _ _ hn (fun _ hp => (band_info hp).1) hD h2).2

end WangS2.Repair
end

end

section

/-! Join real Fourier packets whose coefficients agree on the high
moduli. Adapted from the Wang S7 packet calculus, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (mass)
open WangS4.Pack
open WangS7 (APFactor FourChoice Shape r7Above)

def Expansion (sh : Shape) (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor J k ν (α i) (β i) ∧ FourChoice sh (2^k) J ν (α i) (β i)) ∧
    ∀ r ∈ r7Above (49999/100000) k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {sh : Shape} {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem Expansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor J k ν (α i) (β i) ∧ FourChoice sh (2^k) J ν (α i) (β i))
    (he : ∀ r ∈ r7Above (49999/100000) k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    Expansion sh k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,β ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r hr
  exact (he r hr).trans (e.sum_comp (fun i => b i * divisorConvolution (α i) (β i) r)).symm

theorem Expansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, Expansion sh k J ν (a i) (d i)) :
    Expansion sh k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A B hb hf he using h
  apply Expansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r hr
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r hr

theorem Expansion.transfer (h : Expansion sh k J ν c C) (hle : C ≤ C')
    (he : ∀ n ∈ r7Above (49999/100000) k, c' n = c n) : Expansion sh k J ν c' C' := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  exact ⟨N,b,A,B,hb.trans hle,hf,fun n hn => (he n hn).trans (heq n hn)⟩

theorem Expansion.scale (h : Expansion sh k J ν c C) (s : ℝ) (hs : |s| = 1) :
    Expansion sh k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,B,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r hr
  simp only [heq r hr,mul_sum,mul_assoc]

theorem Expansion.vanish (hC : 0 ≤ C) (hz : ∀ n ∈ r7Above (49999/100000) k, c n = 0) :
    Expansion sh k J ν c C := by
  refine ⟨0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,by simpa using hC,fun i => Fin.elim0 i,?_⟩
  intro n hn
  simp [hz _ hn]

theorem packet {M : ℕ} {f W T U : ArithmeticFunction ℂ}
    (h : Placed sh M k ν f W T U) (hJ : M+M+1+(M+M+1)+1 ≤ J) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * (f*(W*(T*U))) n).re) (16*‖z‖) := by
  refine Expansion.mk (fun v : Bits => signed4 v z) (fun v => coord v.1 f)
    (fun v => right v W T U) ?_ (real_pair h hJ) (fun n _ => real_coord z n)
  refine (sum_le_sum (fun i _ => signed4_le i z)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  norm_num [Bits,WangS4.Pack.Choice,Fintype.card_prod]

theorem quiet {m : ℝ} {f : ArithmeticFunction ℂ} (hf : Length k m f)
    (hm : m ≤ 49999/100000) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * f n).re) (16*‖z‖) := by
  refine Expansion.vanish (by positivity) ?_
  intro n hn
  have hl := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have he : f n = 0 := by
    by_contra hb
    exact hl.not_ge (Nat.le_floor (by simpa using hf.mono hm n hb))
  simp [he]

def Allowed {ι : Type*} (G : Gate) (v : ι → ℝ) (xs : List ι) (ν : ℝ) :=
  49998/100000 ≤ mass v xs → Packed G v xs ν

theorem allocated {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    {seed : ArithmeticFunction ℂ} {G : Gate} (hsh : Realizes sh G k)
    (hg : Rows k v g) (hs : Bounded 1 seed) (hl : Length k (1/100000) seed)
    (hp : Allowed G v xs ν) (hJ : 4*(xs.length+2)+3 ≤ J) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * (seed * (xs.map g).prod) n).re) (16*‖z‖) := by
  by_cases hθ : 49998/100000 ≤ mass v xs
  · obtain ⟨f,W,T,U,h,he⟩ := place hsh hg hs hl (hp hθ)
    rw [← he]
    exact packet h (by omega) z
  exact quiet (hl.mul (hg.length_list xs)) (by linarith only [hθ]) z

end WangS2.Bins
end

end

section

/-! An upper estimate with arbitrary slack, obtained by applying
the low and high modulus lower estimate to a negated weight. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve
open WangS7 (FlexSplit FourChoice Shape hbMax LowerAt)
open FIGold (upperSum)
open Dyadic2k.RI hiding DirichletGRH

variable {J k N : ℕ} {η M e δ : ℝ} {sh : Shape}
    {seed : ArithmeticFunction ℝ} {R : Row} {X : Scale}

theorem split_neg {w : ArithmeticFunction ℝ}
    (hf : FlexSplit (FourChoice sh) J k (↑w : ℕ → ℝ)) :
    FlexSplit (FourChoice sh) J k (↑(-w) : ℕ → ℝ) := by
  intro ν hν hν'
  obtain ⟨n,b,α,β,hb,hα,he⟩ := hf ν hν hν'
  refine ⟨n,fun i => -b i,α,β,by simpa only [abs_neg],hα,?_⟩
  intro r hr
  simp only [neg_apply,he _ hr,neg_mul,Finset.sum_neg_distrib]

theorem upper_at (h : LowerAt (FourChoice sh) J k δ)
    (hev : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hη : η ≤ z) (hs : Seed η N seed) (hleg : Legal R X k N η)
    (hf : FlexSplit (FourChoice sh) J k (↑(full R X k N η seed) : ℕ → ℝ)) :
    upperSum N (full R X k N η seed) ≤
      (N:ℝ)*oddTotientMass (hbMax k) (full R X k N η seed) + δ*base N := by
  let w := full R X k N η seed
  have hsup : Supported (hbMax k) (-w) := by
    intro n hn
    rw [neg_apply,show w n = 0 from full_support hu hleg hs n hn,neg_zero]
  have hc : ∀ r, (-w) r ≠ 0 → N.Coprime r := by
    intro r hr
    rw [neg_apply,neg_ne_zero] at hr
    exact prime_support_coprime (fun _ hm => (primeSet_mem.mp hm).2.2.1)
      (full_prime hN hη hs) hr
  have hb : WangS7.SmallDivisors (-w) := by
    refine ⟨2,by decide,?_⟩
    intro n
    rw [neg_apply,abs_neg]
    exact full_size hs n
  have hneg := h N hev hl hu (-w) hsup hc hb (split_neg hf)
  have hm : oddTotientMass (hbMax k) (-w) = - oddTotientMass (hbMax k) w := by
    simp only [oddTotientMass,neg_apply,neg_div,Finset.sum_neg_distrib]
  have hsum : upperSum N (-w) = -upperSum N w := by
    simp only [upperSum,divisorSum,neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [hm,hsum] at hneg
  change upperSum N w ≤ (N:ℝ)*oddTotientMass (hbMax k) w + δ*base N
  linarith only [hneg]

def Progressions (sh : Shape) : Prop :=
  ∀ (J : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ k : ℕ in atTop, LowerAt (FourChoice sh) J k δ

theorem eventual_payment (he : 0 < e) (hη : 0 < η)
    (hη' : η < X.u) (hη₀ : η < 1/100000) (h : Progressions sh)
    (hfit : Fit R X M) (hsplit : Split sh R X) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
      Legal R X k N η ∧ ∀ seed, CapSeed η e N seed →
        upperSum N (full R X k N η seed) ≤ (rate X M e + e)*base N := by
  obtain ⟨J,hJ⟩ := hsplit η hη hη' hη₀
  filter_upwards [h J e he,hfit,hJ,eventually_on_block (upper_ratio X he),
    eventually_on_block (eventually_gt_atTop 1)]
    with k hp hf hj hr hn N heven hl hu
  obtain ⟨hleg,hm⟩ := hf N hl hu η
  refine ⟨hleg,?_⟩
  intro a ha
  have hN := hn N hl
  have hmain := full_main hη'.le hu hN ha he hleg hm (hr N hl η)
  have hap := upper_at hp heven hl hu hN.le (hη'.le.trans X.hz)
    ha.seed hleg (hj N heven hl hu _ ha.seed)
  rw [add_mul]
  exact hap.trans (add_le_add hmain le_rfl)

end WangS2.Repair
end

end

section

/-!
The retained Rosser terms are a polynomially bounded superposition of four-colour products.
Adapted from the Wang S4 tables and Wang S7 decomposition, Apache-2.0.
-/

noncomputable section
namespace WangS2.Bins
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
open WangS4.Pack
open WangS7 (Shape)


variable {k r D R J : ℕ} {ν d η : ℝ} {P : Finset ℕ} {s : ArithmeticFunction ℂ}
variable {G : Gate} {sh : Shape}

theorem rows_of_tag {j : Fin r → ℕ} (f : Frame k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tag k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hh := bin_covers hk (f.cap n hp)
    rw [bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

variable {E : ℕ} {t : Bool}
  {B : Finset (Fin r → ℕ)} {A : (Fin r → ℝ) → Prop}

theorem tagged_series (f : Frame k D P) (hk : 0 < k)
    (h₂ : 2 ≤ E) (hE : E ≤ 2^k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hB : B ⊆ boxProfiles P (2^k) r E t)
    (hA : ∀ j ∈ B, A (fun a => tag k (j a))) :
    Series k r A (fun d => ∑ j ∈ B, rosserBoxCount P j E t d) := by
  choose w g hw hg he using fourier_tuple (r := r) h₂ hE f.prime f.cap' t
  let F := ↥B × Grid k r
  refine ⟨F,inferInstance,fun a => w a.1.val a.2,
    fun a b => tag k (a.1.val b),fun a => g a.1.val a.2,?_,?_,?_⟩
  · have hcnt : B.card ≤ (Nat.log 2 (2^k)+1)^r := by
      refine (card_le_card hB).trans ((card_le_card (filter_subset ..)).trans_eq ?_)
      simp [Fintype.card_piFinset,prod_const]
    have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
    unfold F
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum (fun j _ => hw j.val)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,rosserExpansionCost]
    refine mul_le_mul (by exact_mod_cast hcnt) ?_ (by positivity) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · exact fun a => ⟨rows_of_tag f hk hrough (hg a.1.val a.2),hA _ a.1.property⟩
  intro d
  dsimp only
  unfold F
  rw [Fintype.sum_prod_type,← sum_attach B]
  exact sum_congr rfl fun j _ => he j.val d

theorem series_piece {a : ℕ → ℂ} (hsh : Realizes sh G k)
    (h : Series k r (fun v => Allowed G v (List.finRange r) ν) a)
    (hs : Bounded 1 s) (hl : Length k (1/100000) s)
    (hJ : 4*(r+2)+3 ≤ J) :
    Expansion sh k J ν (fun n => (∑ d ∈ n.divisors, s d * a (n/d)).re)
      (16 * rosserExpansionCost (2^k) r) := by
  obtain ⟨ι,hι,w,v,g,hw,hg,he⟩ := h
  let piece (i : ι) (n : ℕ) := (w i * (s * ∏ j, g i j) n).re
  have hp (i : ι) : Expansion sh k J ν (piece i) (16 * ‖w i‖) := by
    simpa [piece,Fin.prod_univ_def] using allocated (xs:=List.finRange r) hsh (hg i).1 hs hl (hg i).2
      (J := J) (by simpa) (w i)
  apply (Expansion.sum piece _ hp).transfer
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n _
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [show piece i n = (w i * (s * ∏ j, g i j) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem separate {B : Bad} {S : Policy} (f : Frame k D P)
    (hb : Matches k B S) (hg : SafeGeometry d G S) (hsh : Realizes sh G k)
    (hd : 2*z ≤ d) (hD : (D:ℝ) ≤ (2^k:ℝ)^d)
    (hk : (R+2)*100000 ≤ k) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (hr : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(R+2)+3 ≤ J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 1 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s))
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Expansion sh k J ν (↑(s * goodLower B P D) : ℕ → ℝ)
      (∑ r : Fin (R+1), 16 * rosserExpansionCost (2^k) r.val) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected S k D r.val P (n/d)).re
  have ht (r : Fin (R+1)) : (r.val+2)*100000 ≤ k :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt_succ r.isLt) _)).trans hk
  have hx (r : Fin (R+1)) :
      Series k r.val (fun v => Allowed G v (List.finRange _) ν) (selected S k D r.val P) := by
    refine tagged_series f (by omega) f.level₂ f.level_cap hr
      (show kept S k D r.val P ⊆ boxProfiles P (2^k) r.val D false from
        filter_subset _ _) ?_
    intro z hz
    exact hg _ ν hν hν' (profile_of_box f hd (ht r) hD (mem_filter.mp hz).1)
      (mem_filter.mp hz).2
  have he (r : Fin (R+1)) : Expansion sh k J ν (c r)
      (16 * rosserExpansionCost (2^k) r.val) :=
    (series_piece hsh (hx r) hs hl (by omega)).scale _ (by simp [abs_pow])
  apply (Expansion.sum c _ he).transfer le_rfl
  intro n _
  rw [convolution_apply]
  simp_rw [rank_expansion f hb hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show liftSeed s d = (s d : ℂ) from rfl,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end WangS2.Bins

end
end

section

/-! A uniform polynomial cost for all retained lower-sieve profiles.
The estimates for the seed and the dyadic cutoff are from the
Wang S4 budget calculation, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS4.Pack
open WangS7 (Shape FlexSplit FourChoice)

def fee (R k : ℕ) := ∑ r : Fin (R+1), 16 * rosserExpansionCost (2^k) r.val

theorem fee_le (R : ℕ) :
    ∃ J : ℕ, 4*(R+2)+3 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      fee R k ≤ (1+(k:ℝ))^J := by
  obtain ⟨j,_,h⟩ := block_cost R
  refine ⟨max (4*(R+2)+3) (j+1),le_max_left ..,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hk hk'
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  rw [fee,← mul_sum]
  calc
    _ = 2*(8*(∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val)) := by ring
    _ ≤ 2*(1+(k:ℝ))^j := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ ≤ (1+(k:ℝ))^(j+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (le_max_right ..)

variable {k N R J : ℕ} {d η : ℝ} {seed : ArithmeticFunction ℝ}
    {sh : Shape} {G : Gate} {S : Policy}

theorem frame (h2 : 2 ≤ N) (hu : N ≤ 2^k)
    (hd : d ≤ 1) (hD : 2 ≤ level d N) : Frame k (level d N) (Q η N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs {a : ℝ} (ha : a ≤ 1) : (N:ℝ)^a ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  have hdn : level d N ≤ N := Nat.floor_le_of_le (hs hd)
  refine ⟨hD,hdn.trans hu,fun p h => (band_info h).1,?_,?_⟩
  · exact fun p h => (band_mem.mp h).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num [z]))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp
    ((band_mem.mp hp).2.2.2.2.trans (hs (by norm_num [z])))).trans hu

theorem seed_length (hu : N ≤ 2^k) (hs : Seed η N seed) :
    Length k (1/100000) (liftSeed seed) := by
  intro n hn
  have he : n ≤ smallLevel N := le_of_not_gt (fun h => hn (by
    simp [liftSeed,hs.support n (fun hw => h.not_ge hw.2)]))
  exact (Nat.cast_le.mpr he).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

theorem split_cell {B : Bad} (hb : Matches k B S) (hg : SafeGeometry d G S)
    (hsh : Realizes sh G k) (hd : 2*z ≤ d) (hd' : d ≤ 1)
    (hk : (R+2)*100000 ≤ k) (hη : 0 < η) (hR : ⌈1/(η/2)⌉₊ ≤ R)
    (hr : (ablRoughPrimeBound ((2^k:ℕ) : ℝ) : ℝ) ≤ ((2^k:ℕ) : ℝ)^(η/2))
    (hJ : 4*(R+2)+3 ≤ J) (hc : fee R k ≤ (1+(k:ℝ))^J)
    (h2 : 2 ≤ N) (hL : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hs : Seed η N seed) (hD : 2 ≤ level d N) :
    FlexSplit (FourChoice sh) J k
      (↑(seed * goodLower B (Q η N) (level d N)) : ℕ → ℝ) := by
  intro ν hν hν'
  have hp (p : ℕ) (h : p ∈ Q η N) : ((2^k:ℕ):ℝ)^(η/2) < p :=
    (block_half h2 hL hη.le).trans_lt (band_mem.mp h).2.2.2.1
  have hrough (p : ℕ) (h : p ∈ Q η N) (he : p ∈ r3Primes (2^k)) : False :=
    (hr.trans_lt (hp p h)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  have hpos : 0 ≤ d := (by norm_num [z] : 0 ≤ 2*z).trans hd
  have hpow : (level d N:ℝ) ≤ (N:ℝ)^d := Nat.floor_le (by positivity)
  have hpow' := hpow.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hu : (N:ℝ) ≤ (2^k:ℝ)) hpos)
  obtain ⟨n,b',α,β,hc',hα,he⟩ := separate (frame h2 hu hd' hD) hb hg hsh hd hpow'
    hk (half_pos hη) hR (fun p h => (hp p h).le) hrough hJ seed
    ((lift_bound hs.bounded).mono (by decide)) (seed_length hu hs) hν hν'
  exact ⟨n,b',α,β,hc'.trans hc,hα,he⟩

def Splittable (d : ℝ) (sh : Shape) (B : ℕ → Bad) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
    ∀ seed, Seed η N seed → FlexSplit (FourChoice sh) J k
      (↑(seed * goodLower (B k) (Q η N) (level d N)) : ℕ → ℝ)

theorem splittable {B : ℕ → Bad} (hd : 2*z ≤ d) (hd' : d ≤ 1)
    (hb : ∀ᶠ k : ℕ in atTop, Matches k (B k) S)
    (hg : SafeGeometry d G S) (hsh : ∀ᶠ k : ℕ in atTop, Realizes sh G k) :
    Splittable d sh B := by
  intro η hη
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hc⟩ := fee_le R
  have hd₀ := lt_of_lt_of_le (by norm_num [z] : z < 2*z) hd
  refine ⟨J,?_⟩
  filter_upwards [hb,hsh,hc,rough_cut (half_pos hη),eventually_ge_atTop ((R+2)*100000),
    eventually_on_block (eventual_cut hd₀),eventually_on_block (eventually_ge_atTop 2)]
    with k hb' hf hc' hr hk hh hN N hL hu seed hs
  exact split_cell hb' hg hf hd hd' hk hη (le_refl R) hr hJ hc' (hN N hL) hL hu hs (hh N hL).1

end WangS2.Bins
end

end

section

/-! A marked row of fixed length is expressible by the existing
Fourier boxes. At the enlarged level 2^k all the Rosser cuts of
a legal mark are automatic, including its last two powers. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Dyadic2k.RI
open WangS4.Pack (Series Grid boxes_real)
open WangS7 (FlexSplit FourChoice Shape)
open Goldbach.Dyadic2k.HighModulus (r3Primes)
open scoped Classical

variable {R : Row} {X : Scale} {k N n r : ℕ} {η : ℝ} {A : (Fin r → ℝ) → Prop}

def Fixed (R : Row) (r : ℕ) := ∀ k s, R k s → s.card = r

def Tagged (R : Row) (A : (Fin r → ℝ) → Prop) :=
  ∀ k (x : Fin r → ℕ), StrictAnti x →
    (R k (univ.image x) ↔ A (fun i => Bins.bin k (x i)))

theorem full_frame (h2 : 2 ≤ N) (hu : N ≤ 2^k) :
    Bins.Frame k (2^k) (Q η N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine ⟨h2.trans hu,le_rfl,fun _ h => (band_info h).1,?_,?_⟩
  · intro p h
    exact (band_mem.mp h).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num [z]))
  intro p h
  have hv := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [z] : z ≤ 1)
  rw [Real.rpow_one] at hv
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp h).2.2.2.2.trans hv)).trans hu

theorem legal_cut (f : Bins.Frame k (2^k) (Q η N))
    (h : Legal R X k N η) (hn : marks R k N η n ≠ 0) :
    rosserPermitted (Q η N) (2^k) false n := by
  have hk : (1:ℝ) < ((2^k:ℕ):ℝ) := by exact_mod_cast (show 1 < 2^k from f.level₂)
  have ht : X.t + z*2 < 1 := by
    have hh := X.fit
    unfold WangS7.limit at hh
    unfold z
    linarith [X.b_pos]
  have ht' : X.t < 1 := by unfold z at ht; linarith
  have hdiv := (marks_data h hn).1
  obtain ⟨s,hs,rfl⟩ := marked_support hn
  have hsize := (h s hs).1
  have hp : s ⊆ Q η N := (mem_badSets.mp hs).1
  refine ⟨hdiv,?_,?_⟩
  · exact (Nat.cast_lt (α := ℝ)).mp (hsize.trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt hk ht').trans_eq (Real.rpow_one _)))
  change LowerRosserAdmissibleSet (2^k) (s.prod id).primeFactors
  rw [primeSet_factors (fun _ hm => f.prime _ (hp hm))]
  intro p hp' _
  have hbase : (p:ℝ) ≤ ((2^k:ℕ):ℝ)^z := by simpa using f.cap p (hp hp')
  have hs0 := primeSet_prod_pos (fun _ hm => f.prime _ (hp hm))
  have hle := Nat.le_of_dvd hs0 (prod_dvd_prod_of_subset _ _ id
    (filter_subset (fun q => p ≤ q) s))
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul ((Nat.cast_le.mpr hle).trans hsize)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 2) (by positivity) (by positivity)).trans_lt ?_
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
  push_cast
  simpa using (Real.rpow_lt_rpow_of_exponent_lt hk ht).trans_eq (Real.rpow_one _)

theorem mark_value (f : Bins.Frame k (2^k) (Q η N)) (h : Legal R X k N η)
    (hr : Fixed R r) (n : ℕ) :
    marks R k N η n = if R k n.primeFactors then
      (rosserDegreeCount (Q η N) r (2^k) false n).re else 0 := by
  by_cases hh : R k n.primeFactors
  · rw [ite_eq_left hh]
    have hcnt := rosser_degree_eq_count (Q η N) (2^k) r n false f.prime
    have hcard := hr _ _ hh
    rw [ite_eq_left hcard,rosser_signed_indicator,hcard] at hcnt
    apply mul_left_cancel₀ (pow_ne_zero _ (by norm_num) : (-1:ℝ)^r ≠ 0)
    rw [← hcnt]
    by_cases hc : rosserPermitted (Q η N) (2^k) false n
    · obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hc.1
      have he := Nat.primeFactors_prod f.prime
      have hp : n.primeFactors ⊆ Q η N := by
        have := Nat.primeFactors_mono hd hne
        rwa [he] at this
      have hs : Squarefree (∏ p ∈ Q η N,p) := by
        have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ Q η N,p)
        rwa [he] at hsq
      have hm : marks R k N η n = 1 := by
        have heq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree
          (hs.squarefree_of_dvd hd)
        unfold marks
        rw [← heq,marked_prod f.prime hp,ite_eq_left hh]
      rw [hm,mul_one,ite_eq_left hc]
    have hz : marks R k N η n = 0 := by
      by_contra hne
      exact hc (legal_cut f h hne)
    rw [hz,mul_zero,ite_eq_right hc]
  rw [ite_eq_right hh]
  by_contra hne
  exact hh (marked_nonzero (fun _ hp => band_info hp) hne).2.2.2.1

def boxes (A : (Fin r → ℝ) → Prop) (k : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r (2^k) false).filter (fun j => A (fun i => Bins.tag k (j i)))

theorem box_tag (f : Bins.Frame k (2^k) (Q η N)) (hb : Tagged R A)
    {j : Fin r → ℕ} (hne : rosserBoxCount (Q η N) j (2^k) false n ≠ 0) :
    R k n.primeFactors ↔ A (fun i => Bins.tag k (j i)) := by
  unfold rosserBoxCount at hne
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  have ht : tupleRosserCut (2^k) false x ∧ (∏ t,x t) = n := by
    by_contra h
    exact hn (ite_eq_right h)
  have hm (i : Fin r) : x i ∈ Q η N := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hs := (tuple_primes_facts ht.1.1 (fun i => f.prime _ (hm i))).1
  rw [ht.2] at hs
  rw [hs,← Bins.weight_eq hx]
  exact hb _ x ht.1.1

theorem marked_boxes (f : Bins.Frame k (2^k) (Q η N)) (h : Legal R X k N η)
    (hr : Fixed R r) (hb : Tagged R A) (n : ℕ) :
    (marks R k N η n : ℂ) =
      ∑ j ∈ boxes A k (Q η N), rosserBoxCount (Q η N) j (2^k) false n := by
  apply Complex.ext
  · rw [Complex.ofReal_re,mark_value f h hr n,rosserDegreeCount,
      rosser_group_by_bins (Q η N) (2^k) r (2^k) n false f.cap',
      boxes,sum_filter, Complex.re_sum,Complex.re_sum]
    by_cases hc : R k n.primeFactors
    · rw [ite_eq_left hc]
      refine sum_congr rfl fun j _ => ?_
      by_cases hz : rosserBoxCount (Q η N) j (2^k) false n = 0
      · simp [hz]
      rw [ite_eq_left ((box_tag f hb hz).mp hc)]
    rw [ite_eq_right hc]
    symm
    apply sum_eq_zero
    intro j _
    by_cases hz : rosserBoxCount (Q η N) j (2^k) false n = 0
    · simp [hz]
    rw [ite_eq_right (mt (box_tag f hb hz).mpr hc),Complex.zero_re]
  rw [Complex.ofReal_im,boxes_real]

theorem marks_series (f : Bins.Frame k (2^k) (Q η N)) (h : Legal R X k N η)
    (hr : Fixed R r) (hb : Tagged R A) (hk : 0 < k)
    (hrp : ∀ p ∈ Q η N, p ∉ r3Primes (2^k)) :
    Series k r A (fun n => (marks R k N η n : ℂ)) := by
  have h₁ := Bins.tagged_series (A := A) f hk f.level₂ f.level_cap hrp
    (show boxes A k (Q η N) ⊆ boxProfiles (Q η N) (2^k) r (2^k) false from
      filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)
  rwa [show (fun n => (marks R k N η n : ℂ)) =
    (fun n => ∑ j ∈ boxes A k (Q η N), rosserBoxCount (Q η N) j (2^k) false n)
    from funext (marked_boxes f h hr hb)]

end WangS2.Repair
end

end

section

/-! Assembly of the ordinary S2 lower bound, allowing arbitrary many
odd-length exceptional prefixes and an arbitrary pointwise repair. -/
noncomputable section
namespace WangS2.Bins
open Finset Filter WangSieve Dyadic2k.RI
open WangS7 (Shape FourChoice hbMax limit)

def Uniform (sh : Shape) : Prop :=
  ∀ (J : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N →
    2^k ≤ 2*N → N ≤ 2^k → AP.Lower (FourChoice sh) J k N δ

def Paid (d cost : ℝ) (B : ℕ → Bad) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f η₀ : ℝ, 0 < f ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → η < 1/100000 →
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ aU, CapSeed η f N aU → ∃ E : ℕ → ℝ,
      (∀ m ≠ 0, divisorSum (goodLower (B k) (Q η N) (level d N)) m ≤
        sieveSetIndicator (Q η N) m + E m) ∧
      charge N aU E ≤ (cost + δ) * base N

variable {B : ℕ → Bad} {sh : Shape} {G : Gate} {S : Policy} {d cost : ℝ}

theorem estimates (hd : 49/100 ≤ d) (hd' : 1/100000+d ≤ limit)
    (ho : ∀ k i s, B k i s → Odd s.card) (hsp : Splittable d sh B)
    (hu : Uniform sh) (hp : Paid d cost B) : Estimates d cost := by
  intro δ hδ
  obtain ⟨f,η₀,hf,hη₀,hpay⟩ := hp δ hδ
  refine ⟨f,η₀,hf,hη₀,?_⟩
  intro η hη he hη'
  obtain ⟨J,hJ⟩ := hsp η hη
  have hd₀ : z < d := (by norm_num [z] : z < 49/100).trans_le hd
  have hd₁ : 0 ≤ d := (by norm_num : (0:ℝ) ≤ 49/100).trans hd
  have hηz : η ≤ z := hη'.le.trans (by norm_num [z])
  filter_upwards [hpay η hη he hη',hJ,hu J (δ/3) (by positivity),
    eventually_on_block (eventual_cut hd₀),eventually_on_block (eventually_ge_atTop 1)]
    with k hcost hs hu' hm hn N hev hl hr aL aU ha hb
  let L := goodLower (B k) (Q η N) (level d N)
  obtain ⟨E,hE,hEc⟩ := hcost N hev hl hr aU hb
  have hpr : HasPrimeSupport (Q η N) L :=
    fun _ hh => lo_prime (d := d) _ (goodLower_ne_zero hh)
  have hsup : Supported (level d N) L := by
    intro n hf
    by_contra hne
    exact goodLower_ne_zero hne (lo_support (η := η) n hf)
  have hmass : oddTotientMass (level d N) (lo d η N) ≤ oddTotientMass (level d N) L :=
    goodLower_mass (fun _ h => band_info h) ((hm N hl).2 η) (ho k)
  exact ⟨L,hbMax k,E,hpr,hsup,hmass,AP.budget hr hd₁ hd',hE,
    AP.assemble hd₁ hd' hr (hn N hl) hηz ha hb.seed hpr hsup (goodLower_abs_le_one _ _ _)
      (hu' N hev hl hr) (hs N hl hr aU hb.seed),hEc⟩

theorem finish (hd : 49/100 ≤ d) (hd' : 1/100000+d ≤ limit)
    (hcost : goal + cost ≤ rate d) (ho : ∀ k i s, B k i s → Odd s.card)
    (hmatch : ∀ᶠ k : ℕ in atTop, Matches k (B k) S) (hg : SafeGeometry d G S)
    (hsh : ∀ᶠ k : ℕ in atTop, Realizes sh G k)
    (hu : Uniform sh) (hp : Paid d cost B) : SiftedLower := by
  have hlim : d ≤ 58305/100000 := by unfold limit at hd'; linarith
  have hsp := splittable ((by norm_num [z] : 2*z ≤ 49/100).trans hd)
    (hlim.trans (by norm_num)) hmatch hg hsh
  exact close hd (hlim.trans_lt (by norm_num [z])) hcost (estimates hd hd' ho hsp hu hp)

theorem void_paid (hd : z < d) : Paid d 0 (fun _ => none) := by
  intro δ hδ
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro η _ _ _
  filter_upwards [eventually_on_block (eventual_lo hd),eventually_on_block (eventually_gt_atTop 1)]
    with k hh hN N _ hl _ aU _
  refine ⟨fun _ => 0,?_,?_⟩
  · intro m hm
    have he : goodLower none (Q η N) (level d N) = lo d η N := by
      ext n
      simp [goodLower_apply,none,Covered,lo]
    rw [he,add_zero]
    exact hh N hl η m hm
  simp only [charge,mul_zero,sum_const_zero,zero_add]
  exact mul_nonneg hδ.le (base_pos universal_half (hN N hl)).le

theorem ordinary (hd : 49/100 ≤ d) (hd' : 1/100000+d ≤ limit)
    (hcost : goal ≤ rate d) (hg : Geometry d G)
    (hsh : ∀ᶠ k : ℕ in atTop, Realizes sh G k) (hu : Uniform sh) :
    SiftedLower :=
  finish hd hd' (by simpa only [add_zero] using hcost) (fun _ _ _ h => False.elim h)
    (Eventually.of_forall matches_none) (hg.safe all) hsh hu
    (void_paid ((by norm_num [z] : z < 49/100).trans_le hd))

end WangS2.Bins
end

end

section

/-! Attach the complete upper weight as one rough factor. This
avoids a second Fourier expansion in the repair level. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Dyadic2k.RI
open Goldbach.Dyadic2k.HighModulus
open WangS4.Pack (Series Rows Bounded Length Rough liftSeed lift_mul lift_bound
  support_iff expansion_nonneg block_half rough_cut)
open WangS7 (Shape FourChoice FlexSplit)
open WangS2.Bins (Gate Allowed Expansion Realizes)

variable {R : Row} {X : Scale} {k N J r : ℕ} {η ν M : ℝ}
    {A : (Fin r → ℝ) → Prop} {G : Gate} {sh : Shape}
    {seed : ArithmeticFunction ℝ}

def Pack (G : Gate) (X : Scale) (A : (Fin r → ℝ) → Prop) :=
  ∀ v, A v → ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    Allowed G (Fin.snoc (α := fun _ => ℝ) v X.b) (List.finRange (r+1)) ν

theorem short_rows {v : Fin r → ℝ} {g : Fin r → ArithmeticFunction ℂ}
    (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hr : ∀ p ∈ Q η N, p ∉ r3Primes (2^k)) (hg : Rows k v g) :
    Rows k (Fin.snoc (α := fun _ => ℝ) v X.b)
      (Fin.snoc (α := fun _ => ArithmeticFunction ℂ) g (liftSeed (short X N η))) := by
  have ha (n : ℕ) (hn : liftSeed (short X N η) n ≠ 0) : short X N η n ≠ 0 :=
    fun he => hn (by simp [liftSeed,he])
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      intro n
      change ‖(short X N η n : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact rosserArithmeticWeight_abs_le_one _ _ _ _
    rw [Fin.snoc_castSucc]
    exact hg.bounded j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last,Fin.snoc_last]
      intro n hn
      have hl := (rosserArithmeticWeight_support _ _ _
        (fun _ hp => band_info hp) (ha n hn)).2.2.1
      exact (Nat.cast_le.mpr hl.le).trans ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) X.b_pos.le))
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    exact hg.size j
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    intro n hn
    have hn' := ha _ hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn'
    have hl := (rosserArithmeticWeight_support _ _ _
      (fun _ hp => band_info hp) hn').2.2.2
    refine support_iff.mpr ⟨Nat.pos_of_ne_zero hn0,?_⟩
    intro p hp hpn
    exact hr _ (short_sub hN (hl (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩)))
  rw [Fin.snoc_castSucc]
  exact hg.rough j

theorem marked_packet {v : Fin r → ℝ} {g : Fin r → ArithmeticFunction ℂ}
    (hN : 1 ≤ N) (hu : N ≤ 2^k) (hr : ∀ p ∈ Q η N, p ∉ r3Primes (2^k))
    (hh : Realizes sh G k) (hg : Rows k v g) (hs : Seed η N seed)
    (hp : Allowed G (Fin.snoc (α := fun _ => ℝ) v X.b) (List.finRange (r+1)) ν)
    (hJ : 4*(r+1+2)+3 ≤ J) (c : ℂ) :
    Expansion sh k J ν (fun n => (c * (liftSeed seed *
      ((∏ i, g i) * liftSeed (short X N η))) n).re) (16*‖c‖) := by
  have hx := Bins.allocated (J := J) hh (short_rows (X := X) hN hu hr hg)
    ((lift_bound hs.bounded).mono (by decide)) (Bins.seed_length hu hs) hp (by simpa) c
  have he := Fin.prod_snoc (liftSeed (short X N η)) g
  rw [Fin.prod_univ_def] at he
  rw [he] at hx
  exact hx

theorem marked_expansion
    (hN : 1 ≤ N) (hu : N ≤ 2^k) (hr : ∀ p ∈ Q η N, p ∉ r3Primes (2^k))
    (hh : Realizes sh G k) (hs : Seed η N seed)
    (ha : Series k r A (fun n => (marks R k N η n : ℂ))) (hg : Pack G X A)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) (hJ : 4*(r+1+2)+3 ≤ J) :
    Expansion sh k J ν (↑(full R X k N η seed) : ℕ → ℝ)
      (16*rosserExpansionCost (2^k) r) := by
  obtain ⟨ι,hι,w,v,g,hw,hg',he⟩ := ha
  let piece (i : ι) (n : ℕ) :=
    (w i * (liftSeed seed * ((∏ j, g i j) * liftSeed (short X N η))) n).re
  have hp (i : ι) : Expansion sh k J ν (piece i) (16 * ‖w i‖) :=
    marked_packet hN hu hr hh (hg' i).1 hs (hg _ (hg' i).2 ν hν hν') hJ _
  apply (Expansion.sum piece _ hp).transfer
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n _
  change (liftSeed (full R X k N η seed) n).re = _
  unfold piece full rest
  rw [lift_mul,lift_mul,← Complex.re_sum]
  apply congrArg Complex.re
  symm
  simp_rw [convolution_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  dsimp only at he
  rw [show liftSeed (marks R k N η) e = (marks R k N η e:ℂ) from rfl,he,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

set_option maxHeartbeats 900000 in
theorem split_high (hr : Fixed R r) (hb : Tagged R A) (hg : Pack G X A)
    (hh : ∀ᶠ k : ℕ in atTop, Realizes sh G k) (h : Fit R X M) : Split sh R X := by
  intro η hη _ _
  obtain ⟨J,hJ,hc⟩ := Bins.fee_le (r+1)
  refine ⟨J,?_⟩
  filter_upwards [h,hh,hc,rough_cut (half_pos hη),
    eventually_on_block (eventually_ge_atTop 2),eventually_gt_atTop 0]
    with k h' hh' hc' hp hn hk N _ hl hu seed hs ν hν hν'
  have h2 := hn N hl
  have hN : 1 ≤ N := by omega
  have hrp (p : ℕ) (h₁ : p ∈ Q η N) (h₂ : p ∈ r3Primes (2^k)) : False :=
    (hp.trans_lt ((block_half h2 hl hη.le).trans_lt (band_mem.mp h₁).2.2.2.1)).not_ge
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp h₂).1)
  have hser := marks_series (full_frame h2 hu) (h' N hl hu η).1 hr hb hk hrp
  obtain ⟨n,b,α,β,hb',hα,he⟩ := marked_expansion hN hu hrp hh' hs hser hg hν hν' hJ
  have hle : 16 * rosserExpansionCost (2^k) r ≤ Bins.fee (r+1) k := by
    let t : Fin (r+1+1) := ⟨r,by omega⟩
    have ht := single_le_sum (f := fun i : Fin (r+1+1) => 16 * rosserExpansionCost (2^k) i.val)
      (fun i _ => mul_nonneg (by norm_num) (expansion_nonneg k i.val))
      (mem_univ t)
    exact ht
  exact ⟨n,b,α,β,hb'.trans (hle.trans hc'),hα,he⟩

end WangS2.Repair
end

end

section

/-! Recover the needed divisor bound from the four-factor distribution test. -/
noncomputable section
namespace WangS2.Bins
open Filter Goldbach.Dyadic2k.HighModulus
open WangS7 (Shape SquareTest Stable)

theorem uniform {sh : Shape} (hgrh : DirichletGRH) (ht : SquareTest sh)
    (hs : Stable sh) : Uniform sh := by
  intro J δ hδ
  filter_upwards [WangS7.uniform_lower_of_square hgrh ht hs J δ hδ]
    with k hk N he hl hu w hs' hc hb hf
  exact hk N he hl hu w hs' hc ⟨1,by decide,hb⟩ hf

theorem finish_5824 {B : ℕ → Bad} {sh : Shape} {G : Gate} {S : Policy} {cost : ℝ}
    (hgrh : DirichletGRH) (ht : SquareTest sh) (hs : Stable sh)
    (hc : cost ≤ 144016/10000000) (ho : ∀ k i s, B k i s → Odd s.card)
    (hmatch : ∀ᶠ k : ℕ in atTop, Matches k (B k) S) (hg : SafeGeometry (5824/10000) G S)
    (hsh : ∀ᶠ k : ℕ in atTop, Realizes sh G k) (hp : Paid (5824/10000) cost B) :
    SiftedLower :=
  finish (by norm_num) (by norm_num [WangS7.limit])
    ((add_le_add le_rfl hc).trans margin_5824) ho hmatch hg hsh (uniform hgrh ht hs) hp

end WangS2.Bins
end

end

section

/-! The numerical initial segment predicates serve both the Fourier boxes
and the weighted exceptional rows. The sets are read in descending
order, so a property of a given initial segment is unambiguous. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Dyadic2k.RI
open WangS1.Split (term term_fin topSet mem_top top_card top_eq_filter)

variable {r n k : ℕ} {ι : Type*} {α : ι → ℕ}

def row (A : (Fin r → ℝ) → Prop) : Row := fun k s =>
  ∃ x : Fin r → ℕ, StrictAnti x ∧ s = univ.image x ∧ A (fun i => Bins.bin k (x i))

def bad (A : ∀ i, (Fin (α i) → ℝ) → Prop) : ℕ → Bins.Bad := fun k j s =>
  j = 0 ∧ ∃ i, row (A i) k s

def safe (A : ∀ i, (Fin (α i) → ℝ) → Prop) : Bins.Policy := fun {r} v =>
  ∀ i, α i ≤ r → ¬ A i (fun j => term v (List.finRange r) j.val)

theorem row_fixed (A : (Fin r → ℝ) → Prop) : Fixed (row A) r := by
  rintro _ _ ⟨x,hx,rfl,_⟩
  simp [card_image_of_injective _ hx.injective]

theorem row_tagged (A : (Fin r → ℝ) → Prop) : Tagged (row A) A := by
  intro k x hx
  refine ⟨?_,fun h => ⟨x,hx,rfl,h⟩⟩
  rintro ⟨y,hy,he,ha⟩
  have hc : (univ.image x).card = r := by
    simp [card_image_of_injective _ hx.injective]
  have hex := descending_tuple_unique hx hc (fun i => mem_image_of_mem _ (mem_univ _))
  have hey := descending_tuple_unique hy hc (fun i => by
    rw [he]
    exact mem_image_of_mem _ (mem_univ _))
  rwa [hex.trans hey.symm]

theorem row_initial (A : (Fin n → ℝ) → Prop) (k : ℕ)
    {x : Fin r → ℕ} (hx : StrictAnti x) (hn : n ≤ r) :
    row A k (topSet x n) ↔
      A (fun j => term (fun i => Bins.bin k (x i)) (List.finRange r) j.val) := by
  let y := fun j : Fin n => x (j.castLE hn)
  have hy : StrictAnti y := fun _ _ h => hx h
  have he : topSet x n = univ.image y := by
    ext p
    rw [WangS1.Split.mem_top,mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j.val,hj⟩,mem_univ _,rfl⟩
    rintro ⟨j,_,rfl⟩
    exact ⟨j.castLE hn,j.isLt,rfl⟩
  rw [he,row_tagged A k y hy]
  have hv (j : Fin n) : term (fun i => Bins.bin k (x i)) (List.finRange r) j.val =
      Bins.bin k (y j) := term_fin (j.isLt.trans_le hn)
  simp_rw [hv]

variable (A : ∀ i, (Fin (α i) → ℝ) → Prop)

theorem bad_odd (ho : ∀ i, Odd (α i)) : ∀ k j s, bad A k j s → Odd s.card := by
  rintro k j s ⟨_,i,hi⟩
  rw [row_fixed (A i) k s hi]
  exact ho i

theorem bad_covers : Covers (bad A) (fun i => row (A i)) :=
  Eventually.of_forall fun _ _ _ h => h.2

theorem bad_matches (ho : ∀ i, Odd (α i)) (k : ℕ) :
    Bins.Matches k (bad A k) (safe A) := by
  intro r x hx
  constructor
  · intro h i hi ha
    have hp : 0 < α i := (ho i).pos
    let j := α i-1
    have hj : j < r := by unfold j; omega
    have he : j+1 = α i := Nat.sub_add_cancel hp
    apply h
    refine ⟨x ⟨j,hj⟩,mem_image_of_mem _ (mem_univ _),0,rfl,i,?_⟩
    rw [← top_eq_filter hx hj,he]
    exact (row_initial (A i) k hx hi).mpr ha
  rintro h ⟨p,hp,j,_,i,hi⟩
  obtain ⟨t,_,rfl⟩ := mem_image.mp hp
  rw [← top_eq_filter hx t.isLt] at hi
  have he := row_fixed (A i) k _ hi
  rw [top_card hx t.isLt] at he
  change t.val + 1 = α i at he
  rw [he] at hi
  have hl : α i ≤ r := he.symm.trans_le t.isLt
  exact h i hl ((row_initial (A i) k hx hl).mp hi)

theorem bad_matches_eventually (ho : ∀ i, Odd (α i)) :
    ∀ᶠ k : ℕ in atTop, Bins.Matches k (bad A k) (safe A) :=
  Eventually.of_forall (bad_matches A ho)

end WangS2.Repair
end

end
