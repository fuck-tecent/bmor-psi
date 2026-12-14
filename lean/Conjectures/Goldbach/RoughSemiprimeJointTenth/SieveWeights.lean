import Conjectures.Goldbach.RoughSemiprimeJointTenth.WeightedDistribution
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm

/-! The lower and upper sieve weights and their normalized main terms. -/

section
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Layers
open Pack (Weight Ready)

def z : ℝ := 1/5
def D (u : Bool) (L : ℕ) := ⌊(L:ℝ) ^ Sort.level u⌋₊
def primes (η : ℝ) (L : ℕ) := band η z L
def large (u : Bool) (η : ℝ) (L : ℕ) : Weight :=
  rosserArithmeticWeight (primes η L) (D u L) u
def term (u : Bool) (η : ℝ) (L : ℕ) (s : Weight) : Weight := s * large u η L
def total (k : ℕ) := ⌊((2^k:ℕ):ℝ)^(57102/100000:ℝ)⌋₊

variable {k L : ℕ} {s : Weight} {η : ℝ} {u : Bool}

lemma range_level (u : Bool) : 0 < Sort.level u ∧ Sort.level u ≤ 571/1000 := by
  cases u <;> norm_num [Sort.level]

lemma outer_prime (u : Bool) : HasPrimeSupport (primes η L) (large u η L) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

lemma outer_support (u : Bool) (η : ℝ) : Supported (D u L) (large u η L) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

lemma unit (u : Bool) (hs : Seed η L s) : Pack.Unit L (term u η L s) := by
  exact Pack.Unit.times (fun _ hd => prime_support_coprime
    (fun _ hp => (primeSet_mem.mp hp).2.2.1) hs.prime hd)
    (fun _ hd => prime_support_coprime (fun _ hp => (band_mem.mp hp).2.2.1) (outer_prime u) hd)

lemma small (u : Bool) (hs : Seed η L s) : Pack.Small 1 (term u η L s) :=
  convolution_abs_le_divisors_pow (J:=0) (K:=0)
    (fun n => by simpa only [pow_zero] using hs.bounded n)
    (fun n => by rw [pow_zero]; exact rosserArithmeticWeight_abs_le_one _ _ _ _)

lemma total_budget (u : Bool) (hu : L ≤ 2^k) :
    smallLevel L * D u L ≤ total k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (L:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^(Sort.level u) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (range_level u).1.le)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [(range_level u).2])

lemma supported (u : Bool) (hu : L ≤ 2^k) (hs : Seed η L s) :
    Supported (total k) (term u η L s) := by
  intro d hd
  by_contra hn
  obtain ⟨x,y,rfl,hx,hy⟩ := Pack.mul_item (f:=s) (g:=large u η L) hn
  have hl := not_not.mp (mt (hs.support x) hx)
  have hr := not_not.mp (mt (outer_support u η (L:=L) y) hy)
  exact hd ⟨hl.1.mul hr.1,(Nat.mul_le_mul hl.2 hr.2).trans (total_budget u hu)⟩

lemma capped (u : Bool) (hu : L ≤ 2^k) (hs : Seed η L s) :
    Pack.Capped (2^k) (57102/100000) (term u η L s) := by
  intro n hn
  have hh := not_not.mp (mt (supported u hu hs n) hn)
  exact ⟨by positivity,(Nat.cast_le.mpr hh.2).trans (Nat.floor_le (by positivity))⟩

end JointTenth.Layers

end
end

section
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Layers
open Pack (Weight Ready)

open WangS1.Split (block_half rough_cut block_cost liftSeed)

variable {k L : ℕ} {s : Weight} {η : ℝ} {u : Bool}

lemma layer_frame (η : ℝ) (hu : L ≤ 2^k) (hd : 2 ≤ D u L) :
    Sort.Frame u k (D u L) (primes η L) := by
  have h1 := dyadic_one k
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have ht : (1:ℝ) ≤ (2:ℝ)^k := by simpa using h1
  have hl := (range_level u).1
  have hD : (D u L:ℝ) ≤ (2^k:ℝ)^(Sort.level u) :=
    (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(Sort.level u))).trans
      (Real.rpow_le_rpow (by positivity) hm hl.le)
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have hp (p : ℕ) (h : p ∈ primes η L) : (p:ℝ) ≤ (2^k:ℝ)^z :=
    (band_mem.mp h).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm (by norm_num [z]))
  exact ⟨hd,hD.trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)),
    Nat.cast_le.mp (hD.trans (hs (by linarith [(range_level u).2]))),
    fun _ h => (band_info h).1,fun p h =>
      (hp p h).trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num [z])),
    fun p h => Nat.cast_le.mp ((hp p h).trans (hs (by norm_num [z])))⟩

lemma both_ready (hη : 0 < η) :
    ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ (u : Bool) (s : Weight), Seed η L s → Ready k L J (term u η L s) := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  have hd := eventually_all.mpr (fun u => (floor_power_tendsto
    (range_level u).1).eventually_ge_atTop 2)
  have hη' := half_pos hη
  filter_upwards [hcost,rough_cut hη', eventually_ge_atTop ((R+2)*100000),
    eventually_on_block hd] with k hc hr hk hd' L h2 hl hu u s hs
  have hp (p : ℕ) (hm : p ∈ primes η L) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  refine ⟨unit u hs,small u hs,capped u hu hs,?_⟩
  refine Sort.raw (layer_frame η hu (hd' L hl u)) hk hη' (le_refl R)
    (fun p hm => (hp p hm).le) ?_ (by omega) hc s ?_ ?_
  · intro p hm he
    exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro n
    change ‖(s n:ℂ)‖ ≤ _
    simpa using hs.bounded n
  intro n hn
  have he : n ≤ smallLevel L := le_of_not_gt (fun h => hn
    (by simp [liftSeed,hs.support n (by omega)]))
  exact (Nat.cast_le.mpr he).trans
    ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

end JointTenth.Layers

end
end

section
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Layers
open Pack (Weight Ready)

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def l : ℝ := 285499/100000
def r : ℝ := 283799/100000
def f : ℝ := suzukiContinuousLowerFactor l
def F : ℝ := suzukiContinuousUpperFactor r
def lowerRate : ℝ := 43283/10000
def upperRate : ℝ := 70474/10000

lemma log_l : 61787/100000 < Real.log (l-1) := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=14501/200000) (by norm_num) 6
  have he : l-1 = 2*(1-14501/200000:ℝ) := by norm_num [l]
  rw [he,Real.log_mul (by norm_num) (by norm_num)]
  have ht := (abs_le.mp h).1
  norm_num [sum_range_succ] at ht ⊢
  linarith [Real.log_two_gt_d9]

lemma f_eq : l*f = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (l-1) := by
  have hs := suzuki_delay.minus_first l (by norm_num [l]) (by norm_num [l])
  rw [rosserSieveAmplitude_eq] at hs
  exact hs

lemma F_eq : r*F = 2 * Real.exp Real.eulerMascheroniConstant := by
  have hs := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract (s:=r) (by norm_num [r]) (by norm_num [r])
  rw [rosserSieveAmplitude_eq] at hs
  unfold F suzukiContinuousUpperFactor
  linarith only [hs]

lemma positive : 0 < f ∧ 0 < F ∧ 0 < densityLimit z := by
  have hl : 0 < Real.log (l-1) := by linarith [log_l]
  exact ⟨pos_of_mul_pos_right (f_eq.symm ▸ (by positivity :
    0 < 2*Real.exp Real.eulerMascheroniConstant * Real.log (l-1))) (by norm_num [l]),
    pos_of_mul_pos_right (F_eq.symm ▸ (by positivity :
      0 < 2*Real.exp Real.eulerMascheroniConstant)) (by norm_num [r]),
    by unfold densityLimit z; positivity⟩

lemma main_limits : lowerRate < densityLimit z * f ∧ densityLimit z * F < upperRate := by
  have h : densityLimit z * (2 * Real.exp Real.eulerMascheroniConstant) = 20 := by
    unfold densityLimit z
    rw [Real.exp_neg]
    field_simp
    ring
  constructor
  · apply lt_of_mul_lt_mul_left _ (by norm_num [l] : 0 ≤ l)
    rw [mul_left_comm l, f_eq,← mul_assoc,h]
    unfold lowerRate
    have := log_l
    norm_num [l] at *
    linarith
  apply lt_of_mul_lt_mul_left _ (by norm_num [r] : 0 ≤ r)
  rw [mul_left_comm r, F_eq,h]
  norm_num [upperRate,r]

end JointTenth.Layers

end
end

section
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Layers
open Pack (Weight Ready)

open scoped Topology

def low (e : ℝ) := f - e - (Real.exp e - 1 + e * Real.exp e) * (F+e)
def high (e : ℝ) := Real.exp e * (F+e)

structure Margin (e : ℝ) : Prop where
  pos : 0 < e
  factor : 0 ≤ f - e
  rate : 0 ≤ low e
  lower : lowerRate ≤ (densityLimit z-e)*low e
  upper : (densityLimit z+e)*high e ≤ upperRate

lemma choose : ∃ e : ℝ, Margin e := by
  have hz : low 0 = f := by simp [low]
  have hu : high 0 = F := by simp [high]
  have hc : Continuous low := by unfold low;fun_prop
  have hd : Continuous high := by unfold high;fun_prop
  have ha : Continuous (fun e : ℝ => (densityLimit z-e)*low e) := by fun_prop
  have hb : Continuous (fun e : ℝ => (densityLimit z+e)*high e) := by fun_prop
  have h : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hf : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < f :=
    (gt_mem_nhds positive.1).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < low e :=
    (hc.continuousAt.eventually (lt_mem_nhds
      (show 0 < low 0 by rw [hz];exact positive.1))).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), lowerRate < (densityLimit z-e)*low e := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ha.continuousAt.eventually
    exact lt_mem_nhds (show lowerRate < (densityLimit z-0)*low 0 by
      simpa [hz] using main_limits.1)
  have hr : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), (densityLimit z+e)*high e < upperRate := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply hb.continuousAt.eventually (p := fun x : ℝ => x < upperRate)
    exact gt_mem_nhds (show (densityLimit z+0)*high 0 < upperRate by
      simpa [hu] using main_limits.2)
  obtain ⟨e,he,hf,ht,hl,hr⟩ := (h.and (hf.and (ht.and (hl.and hr)))).exists
  exact ⟨e,he,sub_nonneg.mpr hf.le,ht.le,hl.le,hr.le⟩

lemma high_nonneg {e : ℝ} (he : 0 < e) : 0 ≤ high e :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg positive.2.1.le he.le)

end JointTenth.Layers

end
end

section
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Layers
open Pack (Weight Ready)

/-! The same two levels enter both the pointwise inequalities and the
mean values. In particular the correction to the lower weight uses
the upper weight at its own level. -/

def lower (η : ℝ) (L : ℕ) (a b : Weight) : Weight :=
  presievedLower a b (large false η L) (large true η L)
def upper (η : ℝ) (L : ℕ) (b : Weight) : Weight := term true η L b

variable {η e : ℝ} {k L : ℕ} {a b : Weight}

lemma lower_eq :
    lower η L a b = term false η L b + (term true η L a - term true η L b) := by
  rw [lower,presievedLower,sub_mul]
  rfl

lemma upper_le (hL : 1 ≤ L) : D true L ≤ D false L :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hL : (1:ℝ) ≤ L) (by norm_num [Sort.level]))

structure Mass (e : ℝ) (L : ℕ) : Prop where
  below : ∀ η : ℝ, rosserDensityProduct (primes η L) * (f-e) ≤
    oddTotientMass (D false L) (large false η L)
  above : ∀ η : ℝ, oddTotientMass (D false L) (large true η L) ≤
    rosserDensityProduct (primes η L) * (F+e)
  ratioL : densityLimit z-e ≤ densityRatio z L
  ratioU : densityRatio z L ≤ densityLimit z+e

theorem mass_eventually (he : 0 < e) : ∀ᶠ L : ℕ in atTop, Mass e L := by
  have hz : 0 < z := by norm_num [z]
  filter_upwards [densityRatio_bounds hz (by norm_num [z]) he,
    band_cut hz.le (by norm_num [l] : 0 < l) (by norm_num [z,l,Sort.level] : z*l < Sort.level false),
    band_cut hz.le (by norm_num [r] : 0 < r) (by norm_num [z,r,Sort.level] : z*r < Sort.level true),
    (floor_power_tendsto (range_level false).1).eventually
      (rosser_lower_density (by norm_num [l] : 2 ≤ l) he),
    (floor_power_tendsto (range_level true).1).eventually
      (rosser_upper_density (by norm_num [r] : 3/2 ≤ r) (by norm_num [r]) he),
    eventually_ge_atTop 1] with L hb hl hu h₁ h₂ hL
  refine ⟨fun η => h₁ _ (fun _ hp => band_gt hp) (hl η),?_,hb.1,hb.2⟩
  intro η
  rw [oddMass_extend (upper_le hL) (outer_support true η)]
  exact h₂ _ (fun _ hp => band_gt hp) (hu η)

lemma density_bounds (hη : η < 1/100000) (hu : L ≤ 2^k) (hL : 1 ≤ L)
    (ht : Margin e) (hr : Mass e L) (hs : SeedPair η e L a b) :
    rosserDensityProduct (primeSet z L) * low e ≤ oddTotientMass (total k) (lower η L a b) ∧
    oddTotientMass (total k) (upper η L b) ≤ rosserDensityProduct (primeSet z L) * high e := by
  have hU : Supported (D false L) (large true η L) :=
    rosser_support (fun _ hp => band_info hp) (upper_le hL)
  have hd := presievedRosser_totient_mass (band_disjoint η z L)
    a b (large false η L) (large true η L) hs.lower.prime hs.upper.prime
    (outer_prime false) (outer_prime true) (total_budget false hu)
    hs.lower.support hs.upper.support (outer_support false η) hU
  change _ ≤ oddTotientMass _ (presievedLower _ _ _ _) ∧
    oddTotientMass _ (presievedUpper b (large true η L)) ≤ _
  rw [hd.1,hd.2,← density_split hL (show η ≤ z by unfold z; linarith)]
  exact presievedRosser_density_bounds (density_nonneg η L) (density_band_nonneg η z L)
    ht.factor (add_nonneg positive.2.1.le ht.pos.le)
    hs.massL hs.massU hs.massV hs.massLU (hr.below η) (hr.above η)

end JointTenth.Layers

end
end

section
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Layers
open Pack (Weight Ready)

/-! Pointwise sandwich for the whole range of sieve primes. -/

theorem sandwich_large :
    ∀ᶠ L : ℕ in atTop, ∀ η : ℝ, ∀ m ≠ 0,
    divisorSum (large false η L) m ≤ sieveSetIndicator (primes η L) m ∧
    sieveSetIndicator (primes η L) m ≤ divisorSum (large true η L) m := by
  filter_upwards [cut_level (by norm_num [z] : 0 ≤ z) zero_lt_one
    (by norm_num [z,Sort.level] : z*1 < Sort.level true),
    (floor_power_tendsto (range_level true).1).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with L hcut h2 hL η m hm
  rw [div_one, Real.rpow_one] at hcut
  have hU (p) (hp : p ∈ primes η L) : p < D true L :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  have hd : D true L ≤ D false L :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hL : (1:ℝ) ≤ L) (by norm_num [Sort.level]))
  have hD (p) (hp : p ∈ primes η L) : p < D false L := (hU p hp).trans_le hd
  exact ⟨(rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1)
    hD (h2.trans hd)).1,
    (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hU h2).2⟩

end JointTenth.Layers

end
end

section
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Layers
open Pack (Weight Ready)

/-- A single choice of the initial sieve works on both sides. -/
structure Certificate (k L J : ℕ) (x y w : Weight) : Prop where
  rx : Ready k L J x
  ry : Ready k L J y
  rw : Ready k L J w
  primes_w : HasPrimeSupport (primeSet z L) w
  point : ∀ m ≠ 0, divisorSum (x+(y-w) : Weight) m ≤ sieveSetIndicator (primeSet z L) m ∧
    sieveSetIndicator (primeSet z L) m ≤ divisorSum w m
  lower : lowerRate * base L ≤ (L:ℝ)*oddTotientMass (total k) (x+(y-w))
  upper : (L:ℝ)*oddTotientMass (total k) w ≤ upperRate * base L

lemma normalized {L k : ℕ} {a b : Weight} {η e : ℝ}
    (hη : η < 1/100000) (hu : L ≤ 2^k) (hL : 1 < L)
    (ht : Margin e) (hr : Mass e L) (hs : SeedPair η e L a b) :
    lowerRate * base L ≤ (L:ℝ)*oddTotientMass (total k) (lower η L a b) ∧
    (L:ℝ)*oddTotientMass (total k) (upper η L b) ≤ upperRate * base L := by
  have hh := density_bounds hη hu hL.le ht hr hs
  have h₁ := ht.lower.trans (mul_le_mul_of_nonneg_right hr.ratioL ht.rate)
  have h₂ := (mul_le_mul_of_nonneg_right hr.ratioU (high_nonneg ht.pos)).trans ht.upper
  have hb := (base_pos universal_half hL).le
  constructor
  · refine (mul_le_mul_of_nonneg_right h₁ hb).trans ?_
    rw [mul_right_comm (densityRatio _ _),densityRatio_eq hL,mul_assoc (L:ℝ)]
    exact mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg _)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hb))
  rw [mul_right_comm (densityRatio _ _),densityRatio_eq hL,mul_assoc (L:ℝ)]

theorem certificates :
    ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∃ x y w : Weight, Certificate k L J x y w := by
  obtain ⟨e,ht⟩ := choose
  obtain ⟨η,hη,hη',hs⟩ := exists_seed_pair ht.pos
  obtain ⟨J,hJ,hready⟩ := both_ready hη
  refine ⟨J,hJ,?_⟩
  filter_upwards [hready,eventually_on_block hs,eventually_on_block (mass_eventually ht.pos),
    eventually_on_block sandwich_large] with k hr hs hm hp L hL hl hu
  obtain ⟨a,b,hs⟩ := hs L hl
  have ht' := normalized hη' hu hL ht (hm L hl) hs
  rw [lower_eq] at ht'
  refine ⟨_,_,_,hr L hL hl hu false b hs.upper,hr L hL hl hu true a hs.lower,
    hr L hL hl hu true b hs.upper,?_,?_,ht'.1,ht'.2⟩
  · exact prime_support_mul (prime_support_le hs.upper.prime
      (primeSet_mono (by omega) (by unfold z; linarith)))
      (prime_support_le (outer_prime true) (fun _ h => (mem_sdiff.mp h).1))
  intro m h
  have hd := presievedRosser_pointwise (band_disjoint η z L)
    _ _ _ _ hs.lower.prime hs.upper.prime (outer_prime false) (outer_prime true)
    h (hs.pointwise m h) (hp L hl η m h)
  rw [band_union (by omega : 1 ≤ L) (show η ≤ z by unfold z;linarith)] at hd
  change divisorSum (term false η L b + (term true η L a - term true η L b) : Weight) m ≤ _ ∧ _
  rw [← lower_eq]
  exact hd

end JointTenth.Layers

end
end
