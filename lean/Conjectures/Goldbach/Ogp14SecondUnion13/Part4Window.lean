import Conjectures.Goldbach.Ogp14SecondUnion13.Part1Base
import Conjectures.Goldbach.Ogp14Artin

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Filter Finset Real OAI.NumberTheory.Transcendence Arith
open scoped Classical Topology
noncomputable section
namespace SecondUnion.Small

def low (H : ℝ) (X : ℕ) : ℕ := ⌊(X : ℝ) / exp H⌋₊

lemma low_le (H : ℝ) (hH : 0 < H) (X : ℕ) : low H X ≤ X := by
  exact Nat.floor_le_of_le (div_le_self (by positivity) (one_le_exp hH.le))

lemma low_top (H : ℝ) : Tendsto (low H) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (exp_pos H))

lemma harmonic_window (H : ℝ) (hH : 0 < H) :
    Tendsto (fun X => ∑ k ∈ Ico (low H X) X, ((k : ℝ) + 1)⁻¹) atTop (𝓝 H) := by
  have hl : Tendsto (fun X : ℕ => (low H X : ℝ) / X) atTop (𝓝 (exp H)⁻¹) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (exp_pos H))
    rw [← one_div]
    apply (h.div_const (exp H)).congr'
    filter_upwards with X
    simp only [Function.comp_apply, low, div_div_eq_mul_div, div_div]
    field_simp
  have hl' := hl.log (by positivity)
  rw [log_inv, log_exp] at hl'
  have h := (tendsto_harmonic_sub_log.sub
    (tendsto_harmonic_sub_log.comp (low_top H))).sub hl'
  rw [sub_self, zero_sub, neg_neg] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, (low_top H).eventually (eventually_gt_atTop 0)]
    with X hx hy
  rw [sum_Ico_eq_sub _ (low_le H hH X)]
  simp only [Function.comp_apply, log_div (by positivity : (low H X : ℝ) ≠ 0)
    (by positivity : (X : ℝ) ≠ 0), harmonic, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Nat.cast_add, Nat.cast_one]
  ring

lemma weighted_harmonic (H : ℝ) (hH : 0 < H) (a : ℕ → ℝ) {d : ℝ}
    (ha : Tendsto a atTop (𝓝 d)) :
    Tendsto (fun X => ∑ k ∈ Ico (low H X) X, a k * ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 (d * H)) := by
  have hl := harmonic_window H hH
  have he : Tendsto (fun X => ∑ k ∈ Ico (low H X) X, (a k-d) * ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp ha (ε / (H + 1)) (by positivity))
    filter_upwards [(low_top H).eventually (eventually_ge_atTop N),
      hl.eventually (gt_mem_nhds (show H < H+1 by linarith))] with X hx hy
    rw [Real.dist_eq, sub_zero]
    refine (abs_sum_le_sum_abs ..).trans_lt ?_
    calc
      _ ≤ ∑ k ∈ Ico (low H X) X, ε / (H + 1) * ((k : ℝ) + 1)⁻¹ := by
        refine sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_of_pos (by positivity : 0 < ((k : ℝ)+1)⁻¹)]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using
          (hN k (hx.trans (mem_Ico.mp hk).1)).le) (by positivity)
      _ < ε := by
        rw [← mul_sum]
        exact (mul_lt_mul_of_pos_left hy (by positivity : 0 < ε / (H + 1))).trans_eq
          (div_mul_cancel₀ _ (by positivity))
  simpa [sub_mul, sum_sub_distrib, mul_sum] using he.add (hl.const_mul d)

def score (g : ℕ → Prop) (k : ℕ) : ℝ := if k.Prime ∧ g k then log k else 0
def avg (g : ℕ → Prop) (X : ℕ) : ℝ := (∑ k ∈ Icc 2 X, score g k) / X

lemma window_abel (g : ℕ → Prop) (m X : ℕ) (hm : 2 ≤ m) (hmX : m ≤ X) :
    (∑ k ∈ Ioc m X, score g k / k) =
    avg g X - avg g m + ∑ k ∈ Ico m X, avg g k * ((k : ℝ) + 1)⁻¹ := by
  induction X, hmX using Nat.le_induction with
  | base => simp
  | succ X hx ih =>
    rw [sum_Ioc_succ_top hx, sum_Ico_succ_top hx, ih]
    have h : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    simp only [avg, sum_Icc_succ_top (show 2 ≤ X+1 by omega), Nat.cast_add, Nat.cast_one]
    field_simp
    ring

lemma mass_eq_score (g : ℕ → Prop) (H : ℝ) (X : ℕ) :
    mass H X g = ∑ k ∈ Ioc (low H X) X, score g k / k := by
  have he : (window H X).filter g = (Ioc (low H X) X).filter fun p => p.Prime ∧ g p := by
    ext k
    simp only [window, primes, mem_filter, mem_Icc, mem_Ioc, low,
      Nat.floor_lt (by positivity : (0 : ℝ) ≤ X / exp H)]
    exact ⟨fun h => ⟨⟨h.1.2,h.1.1.1.2⟩,h.1.1.2,h.2⟩,
      fun h => ⟨⟨⟨⟨h.2.1.two_le,h.1.2⟩,h.2.1⟩,h.1.1⟩,h.2.2⟩⟩
  simp [mass, he, sum_filter, w, score, ite_div]

lemma avg_limit (g : ℕ → Prop) {d : ℝ}
    (hg : Tendsto (FiniteLevel.ratio g) atTop (𝓝 d)) :
    Tendsto (avg g) atTop (𝓝 d) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let m : Nat.Primes → ℝ := fun p => if g p.val then 1 else 0
  have hw : Prime.PIT.Tauberian.Weight m 1 :=
    ⟨fun p => by unfold m; split <;> simp, fun p => by unfold m; split <;> simp, zero_le_one⟩
  have tot : Prime.PIT.HasMean (fun _ => 1) 1 := by
    simpa using Prime.PIT.Cyclic.total (1 : GQ →* Unit)
      (fun _ => ⟨1, Subsingleton.elim ..⟩) (IsLocallyConstant.const 1)
  have hmean : Prime.PIT.HasMean m d := by
    have ht := hg.mul tot
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hpos : 0 < (FiniteLevel.primesTo X).card :=
      card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hX⟩,Nat.prime_two⟩⟩
    have base : (∑ _p ∈ Prime.PIT.primes X, (1:ℝ)) = ((FiniteLevel.primesTo X).card : ℝ) := by
      simpa using IdealCount.nat_count (fun _ => True) X
    unfold m FiniteLevel.ratio
    rw [base, IdealCount.nat_count]
    field_simp
  have ht := (show Tendsto _ _ _ from hmean).sub
    (hw.diff_tendsto.comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with X
  have he : (∑ k ∈ Icc 2 X, score g k) = ∑ p ∈ Prime.PIT.primes X, m p * log p.val := by
    have hp : primes X = X.primesLE := by
      ext p
      simp only [primes, mem_filter, mem_Icc, Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
    change (∑ k ∈ Icc 2 X, if k.Prime ∧ g k then log k else 0) = _
    rw [← sum_filter, ← filter_filter, show (Icc 2 X).filter Nat.Prime = X.primesLE from hp,
      ← Prime.PIT.Tauberian.val_primes]
    erw [sum_filter, sum_map]
    simp [m]
    rfl
  simp only [avg, he, Function.comp_apply, Prime.PIT.Tauberian.Weight.diff,
    Prime.PIT.Tauberian.theta, Nat.floor_natCast]
  ring

theorem window_limit (g : ℕ → Prop) {d : ℝ} (hg : Tendsto (FiniteLevel.ratio g) atTop (𝓝 d))
    (H : ℝ) (hH : 0 < H) : Tendsto (fun X => mass H X g) atTop (𝓝 (d * H)) := by
  have ha := avg_limit g hg
  have hl := (ha.sub (ha.comp (low_top H))).add (weighted_harmonic H hH _ ha)
  rw [sub_self, zero_add] at hl
  apply hl.congr'
  filter_upwards [(low_top H).eventually (eventually_ge_atTop 2)] with X hx
  rw [mass_eq_score g H X, window_abel _ _ _ hx (low_le H hH X)]
  rfl

end SecondUnion.Small
