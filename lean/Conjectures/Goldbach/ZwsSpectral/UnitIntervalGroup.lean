import Conjectures.Goldbach.ZwsSpectral.ReflectedSumsGroup
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Topology.Algebra.Order.Field

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- UnitInterval.lean
section
noncomputable section
namespace SpectralChen.Matrix

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def interval (N : ℕ) := Finset.Ioc ((N-1)/4) (3*N/4)
def count (s : Finset ℕ) (q : ℕ) : ℝ := ((s.filter (fun m => q ∣ m)).card : ℝ)

theorem interval_center {N : ℕ} (hN : 0 < N) :
    center N = (interval N).filter fun m => m.Coprime N := by
  ext m
  simp only [mem_center,interval,Finset.mem_filter, Finset.mem_Ioc]
  omega

lemma count_sum (s : Finset ℕ) (q : ℕ) :
    count s q = ∑ m ∈ s, if q ∣ m then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma raw_count (N q : ℕ) :
    count (interval N) q = ((3*N/(4*q) : ℕ) : ℝ) - (((N-1)/(4*q) : ℕ) : ℝ) := by
  let u := (3*N)/4
  let l := (N-1)/4
  have h : l ≤ u := by dsimp [l,u]; omega
  have hh : Finset.Ioc l u = Finset.Ioc 0 u \ Finset.Ioc 0 l := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_sdiff]
    omega
  have hsub : (Finset.Ioc 0 l).filter (q ∣ ·) ⊆ (Finset.Ioc 0 u).filter (q ∣ ·) := by
    intro n hn
    simp only [Finset.mem_Ioc,Finset.mem_filter] at hn ⊢
    exact ⟨⟨hn.1.1,hn.1.2.trans h⟩,hn.2⟩
  change (((Finset.Ioc l u).filter (q ∣ ·)).card : ℝ) = _
  have hx : ((Finset.Ioc 0 u \ Finset.Ioc 0 l).filter (q ∣ ·)) =
      (Finset.Ioc 0 u).filter (q ∣ ·) \ (Finset.Ioc 0 l).filter (q ∣ ·) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [hh, hx, Finset.card_sdiff_of_subset hsub,Nat.cast_sub
    (Finset.card_le_card hsub),Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]
  simp [l,u,Nat.div_div_eq_div_mul]

lemma floor_bounds (x : ℕ) {k : ℕ} (hk : 0 < k) :
    ((x/k : ℕ) : ℝ)*k ≤ x ∧ (x:ℝ) < (((x/k:ℕ):ℝ)+1)*k := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self x k
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ x hk

theorem interval_error {N q : ℕ} (hN : 0 < N) (hq : 0 < q) :
    |count (interval N) q - (N:ℝ)/(2*q)| ≤ 2 := by
  have ht : 0 < 4*q := by omega
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  obtain ⟨hu,hu'⟩ := floor_bounds (3*N) ht
  obtain ⟨hl,hl'⟩ := floor_bounds (N-1) ht
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hN,Nat.cast_one] at hu hu' hl hl'
  rw [raw_count,abs_le]
  constructor <;> field_simp <;> linarith

lemma moebius_coprime {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) =
    if m.Coprime N then (1:ℝ) else 0 := by
  have hg : m.gcd N ≠ 0 := by simp [Nat.gcd_eq_zero_iff,hN]
  have hs : N.divisors.filter (· ∣ m) = (m.gcd N).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hN, hg, and_comm]
  rw [← Finset.sum_filter,hs]
  have hh := congrArg (fun f : ArithmeticFunction ℤ => f (m.gcd N)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hh
  simp only [Nat.coprime_iff_gcd_eq_one]
  have he := congrArg (Int.cast : ℤ → ℝ) hh
  push_cast at he
  exact he

theorem totient_sum {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ N.divisors, (μ d : ℝ) * ((N:ℝ)/d)) = (N.totient:ℝ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun m => (m.totient : ℝ)) (g := fun m => (m : ℝ))).mp
    (fun m _ => by exact_mod_cast Nat.sum_totient m) N hN
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℝ) * y)] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]

theorem unit_count {N q : ℕ} (hN : 0 < N) (hc : q.Coprime N) :
    count (center N) q = ∑ d ∈ N.divisors, (μ d : ℝ) * count (interval N) (d*q) := by
  rw [interval_center hN, count_sum,Finset.sum_filter]
  simp_rw [count_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  trans (if q ∣ m then (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) else 0)
  · rw [moebius_coprime hN.ne']
    split <;> split <;> simp_all
  · rw [Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d.Coprime q := hc.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hi : d*q ∣ m ↔ d ∣ m ∧ q ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right d q).trans h,(dvd_mul_left q d).trans h⟩,
       fun h => hdq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ht : q ∣ m <;> by_cases hu : d ∣ m <;> simp [ht,hu,hi]

theorem unit_error {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (hc : q.Coprime N) :
    |count (center N) q - (N.totient:ℝ)/(2*q)| ≤ 2 * N.divisors.card := by
  have hmain : (N.totient:ℝ)/(2*q) =
      ∑ d ∈ N.divisors, (μ d : ℝ) * ((N:ℝ)/(2*(d*q:ℕ))) := by
    rw [← totient_sum hN,div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [unit_count hN hc,hmain,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ N.divisors, (2:ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← mul_sub,abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
        (interval_error hN (Nat.mul_pos (Nat.pos_of_mem_divisors hd) hq))
    _ = _ := by simp [mul_comm]

end SpectralChen.Matrix
end
end

-- ResidueLimits.lean
section
noncomputable section
namespace SpectralChen.Matrix
open Filter Wave
open scoped Topology Classical

def density (N : ℕ) : ℝ := singularSeries N / Real.log N
def volume (N : ℕ) : ℝ := (N : ℝ) / (2 * Real.log N)

lemma normal (N : ℕ) : H N = volume N * density N := by
  unfold H scale volume density
  rw [div_mul_div_comm]
  ring_nf

def moduli (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => Nat.Coprime q N ∧ len N q < 1/2 - gap)

theorem sub_moduli {b : Band} (hb : b.size ≤ 1/2 - gap) (N : ℕ) :
    b.mods N ⊆ moduli N := by
  intro q hq
  obtain ⟨hq',_,hc,hx⟩ := Band.mem.mp hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq', hc, hx.trans_le hb⟩

def response (b : Band) (E : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, b.cf N q * E N q) / H N

def normError (E : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ q ∈ moduli N, (q.divisors.card : ℝ)^2 * |E N q|) / H N

theorem bounded_zero {u v : ℕ → ℝ}
    (hv : Tendsto v evenInfinity (𝓝 0))
    (h : ∀ᶠ N in evenInfinity, |u N| ≤ v N) : Tendsto u evenInfinity (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hv.eventually (gt_mem_nhds hε)] with N hN hlt
  rw [Real.dist_eq, sub_zero]
  exact hN.trans_lt hlt

theorem response_zero {b : Band} (hb : b.size ≤ 1/2 - gap) {E : ℕ → ℕ → ℝ}
    (he : Tendsto (normError E) evenInfinity (𝓝 0)) :
    Tendsto (response b E) evenInfinity (𝓝 0) := by
  obtain ⟨C,hC,hb'⟩ := b.cf_bound
  refine bounded_zero (v := fun N => C * normError E N)
    (by simpa using he.const_mul C) ?_
  filter_upwards [eventually_even_ge 2] with N hN
  have hp := H_pos hN
  rw [response,normError,abs_div,abs_of_pos hp,← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hp.le
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (sub_moduli hb N)
    (fun q _ _ => mul_nonneg hC (mul_nonneg (sq_nonneg _) (abs_nonneg (E N q)))))
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb' N q) (abs_nonneg _)

def mass (f : Sample) (N : ℕ) : ℝ := (∑ m ∈ center N, f N m) / volume N

def kernel (b : Band) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, b.cf N q / (q.totient : ℝ)) / density N

def slice (b : Band) (r : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, if r N ∣ q then b.cf N q / (q.totient : ℝ) else 0) / density N

structure Mellin (b : Band) (z : ℝ) : Prop where
  main : Tendsto (kernel b) evenInfinity (𝓝 z)
  multiples : ∀ r, Tendsto r evenInfinity atTop →
    Tendsto (slice b r) evenInfinity (𝓝 0)

def error (f : Sample) (r : ℕ → ℕ) (E : ℕ → ℝ) (N q : ℕ) : ℝ :=
  progression f N q -
    ((∑ m ∈ center N, f N m) + if r N ∣ q then volume N * E N else 0) /
      (q.totient : ℝ)

structure Distribution (f : Sample) (x : ℝ) : Prop where
  principal : Tendsto (mass f) evenInfinity (𝓝 x)
  estimate : ∃ (r : ℕ → ℕ) (E : ℕ → ℝ) (C : ℝ),
    Tendsto r evenInfinity atTop ∧ (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
    Tendsto (normError (error f r E)) evenInfinity (𝓝 0)

theorem decompose (f : Sample) (b : Band) (r : ℕ → ℕ) (E : ℕ → ℝ)
    {N : ℕ} (hN : 1 < N) :
    bracket f b.weight N =
      mass f N * kernel b N + E N * slice b r N + response b (error f r E) N := by
  have hv : volume N ≠ 0 := by
    intro h
    have hh := H_pos hN
    rw [normal,h,zero_mul] at hh
    exact lt_irrefl _ hh
  have eq : ∀ q : ℕ, b.cf N q * progression f N q =
      (∑ m ∈ center N, f N m) * (b.cf N q / q.totient) +
      volume N * E N * (if r N ∣ q then b.cf N q / (q.totient : ℝ) else 0) +
      b.cf N q * error f r E N q := by
    intro q
    unfold error
    split <;> ring
  rw [by_modulus]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum, add_div,add_div, response, kernel, slice, mass, normal,div_mul_div_comm]
  congr 2
  rw [mul_assoc, mul_div_mul_left _ _ hv, mul_div_assoc]

theorem Distribution.pair {f : Sample} {x : ℝ} (hf : Distribution f x)
    {b : Band} {z : ℝ} (hb : b.size ≤ 1/2 - gap) (hz : Mellin b z) :
    Tendsto (bracket f b.weight) evenInfinity (𝓝 (x*z)) := by
  obtain ⟨r,E,C,hr,he,ht⟩ := hf.estimate
  have hx : Tendsto (fun N => E N * slice b r N) evenInfinity (𝓝 0) := by
    refine bounded_zero (v := fun N => C * |slice b r N|)
      (by simpa using (hz.multiples r hr).abs.const_mul C) ?_
    filter_upwards [he] with N hN
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)
  have h := ((hf.principal.mul hz.main).add hx).add (response_zero hb ht)
  rw [add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_even_ge 2] with N hN
  exact (decompose f b r E hN).symm

end SpectralChen.Matrix
end
end
