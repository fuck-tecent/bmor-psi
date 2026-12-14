import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part089Moves
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part100Height

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier
section

/-!
# Finite Fourier averaging

We need a scalar tool to replace large-disk holomorphic entries by
period-one waves. Roughly, one may average shifts by `L` consecutive
integers, with holomorphic weights summing to one, and replace the
result with an exponentially precise period-one Fourier approximation
of bandwidth proportional to log precision divided by `L`. See
`averaging`.

The average acts as a periodizer with a cutoff. At scale `L`, expand
in powers of `exp(2 π i z) - 1` (by iterated divided differences),
with remainder bounded by that variable to the corresponding power
times a geometric factor. The cutoff uses high powers of a fixed
Fejér kernel to offset this. Add a second, finer mesh of nearby
shifts in the cutoff to ensure the exact sum-to-one identity. By
working with finite sums throughout, we avoid contour integrals or
infinite series estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier

open Complex Finset

def freq (k : ℤ) (z : ℂ) : ℂ := exp (tatePeriod * k * z)

@[simp] theorem freq_zero (z : ℂ) : freq 0 z = 1 := by simp [freq]

theorem freq_add (k j : ℤ) (z : ℂ) :
    freq (k+j) z = freq k z * freq j z := by
  simp [freq, mul_add, add_mul, exp_add]

theorem freq_nat (k : ℕ) (z : ℂ) :
    freq k z = freq 1 z ^ k := by
  simp [freq, ← exp_nat_mul]; congr 1; ring

abbrev band (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)

def Trig (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ z, f z = ∑ k ∈ band n, c k * freq k z

namespace Trig

variable {n m : ℕ} {f g : ℂ → ℂ}

theorem differentiable (hf : Trig n f) : Differentiable ℂ f := by
  rcases hf with ⟨c,hc⟩
  rw [funext hc]
  unfold freq
  fun_prop

theorem eq_const (hf : Trig 0 f) (z : ℂ) : f z = f 0 := by
  rcases hf with ⟨c,hc⟩
  simp [hc, band]

theorem zero : Trig n (fun _ => 0) := ⟨fun _ => 0, by simp⟩

theorem atom (c : ℂ) {k : ℤ} (hk : k ∈ band n) :
    Trig n (fun z => c * freq k z) :=
  ⟨fun i => if i = k then c else 0, by simp [ite_mul, hk]⟩

theorem const (c : ℂ) : Trig n (fun _ => c) := by
  simpa using atom (n := n) c (k := 0) (by simp [band])

theorem add (hf : Trig n f) (hg : Trig n g) : Trig n (fun z => f z + g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  exact ⟨fun k => c k + d k, by simp [hc, hd, add_mul, sum_add_distrib]⟩

theorem sum {ι : Type*} {s : Finset ι} {x : ι → ℂ → ℂ} (hx : ∀ i ∈ s, Trig n (x i)) :
    Trig n (fun z => ∑ i ∈ s, x i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact add (hx i (mem_insert_self ..)) (ih (fun _ hj => hx _ (mem_insert_of_mem hj)))

theorem mono (hf : Trig n f) (h : n ≤ m) : Trig m f := by
  rcases hf with ⟨c,hc⟩
  rw [funext hc]
  refine sum fun k hk => atom (c k) ?_
  rw [mem_Icc] at hk ⊢
  omega

theorem const_mul (hf : Trig n f) (b : ℂ) : Trig n (fun z => b * f z) := by
  rcases hf with ⟨c,hc⟩
  exact ⟨fun k => b * c k, by simp [hc, mul_sum, mul_assoc]⟩

theorem mul (hf : Trig n f) (hg : Trig m g) : Trig (n+m) (fun z => f z * g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  simp only [hc, hd, sum_mul]
  simp only [mul_sum]
  refine sum fun i hi => sum fun j hj => ?_
  simp only [mul_mul_mul_comm (c i) _ (d j), ← freq_add]
  refine atom _ ?_
  rw [mem_Icc] at hi hj ⊢
  omega

theorem pow (hf : Trig n f) (k : ℕ) : Trig (n*k) (fun z => f z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul hf

theorem shift (hf : Trig n f) (w : ℂ) : Trig n (fun z => f (z+w)) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => c k * freq k w, fun z => ?_⟩
  dsimp only
  rw [add_comm, hc]
  simp [freq, mul_add, exp_add, mul_assoc]

theorem neg (hf : Trig n f) : Trig n (fun z => f (-z)) := by
  rcases hf with ⟨c,hc⟩
  have h (k : ℤ) (z : ℂ) : freq k (-z) = freq (-k) z := by simp [freq]
  simp only [hc, h]
  refine sum fun i hi => atom _ ?_
  rw [mem_Icc] at hi ⊢
  omega

end Trig

/-! ### Frequency division -/

theorem freq_one_eq_one (z : ℂ) :
    freq 1 z = 1 ↔ ∃ k : ℤ, z = k := by
  simp only [freq, Int.cast_one, mul_one, exp_eq_one_iff]
  change (∃ k : ℤ, tatePeriod * z = k * tatePeriod) ↔ _
  simp_rw [mul_comm _ tatePeriod, mul_right_inj' tatePeriod_ne_zero]

theorem Trig.divide {f : ℂ → ℂ} {n L : ℕ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (fun z => ∑ i ∈ range L, f ((z+i)/L)) := by
  rcases hf with ⟨c,hc⟩
  have he (k : ℤ) (z : ℂ) (i : ℕ) :
      freq k ((z+i)/L) = freq k (z/L) * freq 1 (k/L) ^ i := by
    simp only [freq, ← exp_nat_mul, ← exp_add, Int.cast_one]
    congr 1; ring
  simp only [hc, he, ← mul_assoc]
  simp_rw [sum_comm (s := range L), ← mul_sum]
  refine Trig.sum fun k hk => ?_
  by_cases h : freq 1 (k/L) = 1
  · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    obtain ⟨j,hj⟩ := (freq_one_eq_one _).mp h
    have hz (z : ℂ) : c k * freq k (z/L) * L = (L * c k) * freq j z := by
      unfold freq; rw [← hj, show tatePeriod * k * (z/L) = tatePeriod * (k/L) * z by ring]
      ring
    simp only [hz]
    apply Trig.atom
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hj' : k = j * (L : ℤ) := by exact_mod_cast (div_eq_iff hL').mp hj
    rw [mem_Icc] at hk ⊢
    have hk' : k.natAbs ≤ n := by omega
    have : j.natAbs ≤ n/L :=
      (Nat.le_div_iff_mul_le hL).mpr (by simpa [hj', Int.natAbs_mul] using hk')
    omega
  · have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have he' : freq 1 (k/L) ^ L = 1 := by
      rw [freq, ← exp_nat_mul, show (L:ℂ) * _ = k * tatePeriod by push_cast; field_simp,
        exp_int_mul, exp_tatePeriod, one_zpow]
    simp only [geom_sum_eq h, he', sub_self, zero_div, mul_zero]
    exact Trig.zero

/-! ### Local approximation by waves -/

open Metric

def disk := closedBall (0 : ℂ) (3/4)

theorem center : 0 ∈ disk := by norm_num [disk]

def gap (z : ℂ) : ℂ := freq 1 z - 1

theorem gapTrig : Trig 1 gap := by
  have h := Trig.atom (n := 1) 1 (k := 1) (by decide)
  unfold gap
  simpa [sub_eq_add_neg] using h.add (Trig.const (-1))

@[simp] theorem gap_zero : gap 0 = 0 := by simp [gap, freq]

theorem gap_ne {z : ℂ} (hz : z ∈ disk) (h : z ≠ 0) : gap z ≠ 0 := by
  intro he
  obtain ⟨k,rfl⟩ := (freq_one_eq_one z).mp (sub_eq_zero.mp he)
  have hh : |k| < 1 := by
    simp [disk, Complex.norm_intCast] at hz
    exact_mod_cast hz.trans_lt (by norm_num : (3:ℝ)/4 < 1)
  rw [abs_lt] at hh
  exact h (by rw [show k = 0 by omega, Int.cast_zero])

def divideDiff (f : ℂ → ℂ) (z : ℂ) := dslope f 0 z / dslope gap 0 z

theorem divideDiff_eq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    divideDiff f z = (f z - f 0) / gap z := by
  simp [divideDiff, dslope_of_ne _ hz, slope, mul_div_mul_left _ _ (inv_ne_zero hz)]

theorem divideDiff_spec (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ disk) :
    divideDiff f z * gap z = f z - f 0 := by
  by_cases h : z = 0
  · simp [h]
  rw [divideDiff_eq _ h, div_mul_cancel₀ _ (gap_ne hz h)]

theorem divideDiff_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    DifferentiableOn ℂ (divideDiff f) disk := by
  have h0 : disk ∈ nhds 0 := closedBall_mem_nhds _ (by norm_num)
  refine ((differentiableOn_dslope h0).mpr hf).div
    ((differentiableOn_dslope h0).mpr gapTrig.differentiable.differentiableOn) ?_
  intro z hz
  by_cases h : z = 0
  · rw [h, dslope_same]
    unfold gap freq
    have hd : HasDerivAt (fun z => exp (tatePeriod*z)) tatePeriod 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul tatePeriod).cexp
    simp [hd.deriv]
  · simp [dslope_of_ne _ h, slope, h, gap_ne hz h]

structure Bounded (B : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f disk
  le : ∀ z ∈ disk, ‖f z‖ ≤ B

theorem Bounded.nonneg {B : ℝ} {f : ℂ → ℂ} (h : Bounded B f) : 0 ≤ B :=
  (norm_nonneg _).trans (h.le 0 center)

theorem divideDiff_bound :
    ∃ C > (0 : ℝ), ∀ B f, Bounded B f → Bounded (B*C) (divideDiff f) := by
  have hr : (3:ℝ)/4 ≠ 0 := by norm_num
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : ℂ) (3/4)).exists_bound_of_continuousOn
    (gapTrig.differentiable.continuous.continuousOn.inv₀ (fun z hz =>
      gap_ne (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr)))
  refine ⟨2 * max C 1, by positivity, fun B f h => ⟨divideDiff_diff h.diff, fun z hz => ?_⟩⟩
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((divideDiff_diff h.diff).diffContOnCl_ball Set.Subset.rfl) ?_
    (by rwa [closure_ball _ hr])
  rw [frontier_ball _ hr]
  intro x hx
  rw [divideDiff_eq _ (ne_of_mem_sphere hx hr), div_eq_mul_inv, norm_mul]
  have hss := (norm_sub_le _ _).trans
    (add_le_add (h.le _ (sphere_subset_closedBall hx)) (h.le _ center))
  exact (mul_le_mul hss ((hC x hx).trans (le_max_left _ 1)) (norm_nonneg _)
    (add_nonneg h.nonneg h.nonneg)).trans_eq (by ring)

theorem local_approx :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) B f, Bounded B f →
    ∃ p, Trig n p ∧ ∀ z ∈ disk, ‖f z - p z‖ ≤ B * (C * ‖gap z‖)^n := by
  obtain ⟨C,hC,h⟩ := divideDiff_bound
  refine ⟨C,hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro B f hf
    exact ⟨_, Trig.zero, by simpa using hf.le⟩
  | succ n ih =>
    intro B f hf
    obtain ⟨p,hp,hz⟩ := ih _ _ (h _ _ hf)
    refine ⟨_, (Trig.const (f 0)).add (hp.mul gapTrig), fun z hz' => ?_⟩
    rw [← sub_sub, ← divideDiff_spec _ hz', ← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hz z hz') (norm_nonneg _)).trans_eq (by ring)

/-! ### Fixed cutoff -/

open scoped ComplexConjugate ComplexOrder

def dirichlet (m : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ k ∈ range m, freq k z

def fejer (m : ℕ) (z : ℂ) : ℂ :=
  dirichlet m z * dirichlet m (-z)

theorem fejer_trig (m : ℕ) : Trig (m+m) (fejer m) := by
  have hd : Trig m (dirichlet m) := by
    unfold dirichlet
    simp only [mul_sum]
    refine Trig.sum fun i hi => Trig.atom _ ?_
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  exact hd.mul hd.neg

theorem fejer_nonneg (m : ℕ) (x : ℝ) : 0 ≤ fejer m x := by
  have he : dirichlet m (-x) = conj (dirichlet m x) := by
    simp [dirichlet, freq, ← exp_conj, tatePeriod, map_ofNat]
  rw [fejer, he, mul_conj]
  exact_mod_cast normSq_nonneg _

theorem fejer_one {m : ℕ} (hm : 0 < m) : fejer m 0 = 1 := by
  have : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [fejer, dirichlet, freq, this]

theorem norm_freq (k : ℤ) (x : ℝ) : ‖freq k x‖ = 1 := by
  simp [freq, norm_exp, tatePeriod]

theorem norm_dirichlet {m : ℕ} (hm : 0 < m) (x : ℝ) : ‖dirichlet m x‖ ≤ 1 := by
  rw [dirichlet, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le ..).trans_eq (by simp [norm_freq])

theorem fejer_le {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ‖gap x‖ * ‖fejer m x‖ ≤ 2 / m := by
  rw [fejer, norm_mul, ← ofReal_neg, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (norm_dirichlet hm _)).trans ?_
  rw [← norm_mul, dirichlet, mul_left_comm, gap]
  simp only [freq_nat]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_geom_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans_eq (by simp [norm_freq]; norm_num)) (by positivity)

theorem cutoff {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ), 0 < m ∧ ∃ δ > (0 : ℝ),
    ∀ (x : ℝ), |x| ≤ 1/2 → ∀ (z t : ℂ), ‖z-x‖ ≤ δ → ‖t‖ ≤ δ →
      z ∈ disk ∧ C * ‖gap z‖ * ‖fejer m (z+t)‖ ≤ 1/4 := by
  obtain ⟨m,hm'⟩ := exists_nat_gt (8*C)
  have hmp : (0:ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast hmp
  let K := (fun x : ℝ => ((x:ℂ), (0:ℂ))) '' Set.Icc (-(1/2)) (1/2)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  let U := {p : ℂ × ℂ | ‖p.1‖ < 3/4} ∩ {p | C * ‖gap p.1‖ * ‖fejer m (p.1+p.2)‖ < 1/4}
  have hU : IsOpen U := by
    have := gapTrig.differentiable.continuous
    have := (fejer_trig m).differentiable.continuous
    apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) continuous_const
  have hs : K ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, add_zero, mul_assoc]
    refine ⟨(abs_le.mpr hx).trans_lt (by norm_num),
      (mul_le_mul_of_nonneg_left (fejer_le hm x) hC.le).trans_lt ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ hmp]; linarith
  obtain ⟨δ,hδ,hu⟩ := hK.exists_cthickening_subset_open hU hs
  refine ⟨m,hm,δ,hδ,fun x hx z t hz ht => ?_⟩
  have hxt : ((x:ℂ),(0:ℂ)) ∈ K := ⟨x, abs_le.mp hx, rfl⟩
  obtain ⟨h,h'⟩ := hu (mem_cthickening_of_dist_le (z,t) _ _ _ hxt
    (by simpa [Prod.dist_eq, dist_eq_norm] using And.intro hz ht))
  exact ⟨mem_closedBall_zero_iff.mpr h.le, h'.le⟩

/-! ### Centered shifts -/

def offset (L i : ℕ) : ℤ := i - (L/2:ℕ)

theorem two_offset {L i : ℕ} (hi : i ∈ range L) :
    2 * |offset L i| ≤ L := by
  rw [mem_range] at hi
  unfold offset
  cases abs_cases ((i:ℤ) - (L/2:ℕ)) <;> omega

theorem offset_le {L i : ℕ} (hi : i ∈ range L) : |offset L i| ≤ L := by
  have := two_offset hi
  omega

def point (L i : ℕ) (z : ℂ) : ℂ := (z + offset L i) / L

def periodize (L : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range L, f (point L i z)

theorem Trig.periodize {L n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (periodize L f) := by
  unfold Fourier.periodize point offset
  simp only [Int.cast_sub, Int.cast_natCast]
  simp only [sub_eq_add_neg]
  have hr (a b c : ℂ) : a + (b + -c) = a + -c + b := by abel
  simp_rw [hr]
  exact (hf.divide hL).shift _

def mesh (L Q : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑ j ∈ range Q, f (x + j / Q / L)

theorem Trig.mesh {n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (L Q : ℕ) :
    Trig n (mesh L Q f) :=
  Trig.sum fun _ _ => hf.shift _

theorem const_total {L Q n : ℕ} {f : ℂ → ℂ} (hf : Trig n f)
    (hL : 0 < L) (hQ : n / L < Q) (z : ℂ) :
    periodize L (mesh L Q f) z = periodize L (mesh L Q f) 0 := by
  have hQ' : 0 < Q := Nat.zero_le _ |>.trans_lt hQ
  have h := (hf.periodize hL).divide hQ'
  rw [Nat.div_eq_of_lt hQ] at h
  have he (x : ℂ) :
      periodize L (mesh L Q f) x =
      ∑ j ∈ range Q, periodize L f ((x * Q + j)/Q) := by
    unfold periodize mesh point
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have hQ'' : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ'.ne'
    rw [add_div (x * Q), mul_div_cancel_right₀ _ hQ'']
    ring_nf
  rw [he z, he 0, zero_mul]
  exact h.eq_const (z * Q)

theorem one_le_total {L Q : ℕ} {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, 0 ≤ f x) (h1 : f 0 = 1) (hL : 0 < L) (hQ : 0 < Q) :
    1 ≤ ‖periodize L (mesh L Q f) 0‖ := by
  suffices h : (1:ℂ) ≤ periodize L (mesh L Q f) 0 by
    exact h.1.trans (re_le_norm _)
  unfold periodize mesh
  have h(i j : ℕ) : 0 ≤ f (point L i 0 + j/Q/L) := by
    simpa [point] using hf ((offset L i) / L + j/Q/L)
  refine le_trans ?_ (single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => h i j)) (mem_range.mpr (show L/2 < L by omega)))
  refine le_trans ?_ (single_le_sum (fun j _ => h _ j) (mem_range.mpr hQ))
  simp [point, offset, h1]

structure Window (L n D : ℕ) (C E : ℝ) (w : ℂ → ℂ) : Prop where
  trig : Trig D w
  total (z : ℂ) : periodize L w z = 1
  bound (z : ℂ) (hz : ‖z‖ ≤ 2) (i : ℕ) (hi : i ∈ range L) :
    point L i z ∈ disk ∧
    ‖w (point L i z)‖ * (C * ‖gap (point L i z)‖)^n ≤ E

theorem exists_window (C : ℝ) (hC : 0 < C) :
    ∃ d L₀ : ℕ, ∀ (L n : ℕ), L₀ ≤ L →
    ∃ w, Window L n (d*n) C (((d*n/L+1 : ℕ) : ℝ) * (1/4)^n) w := by
  obtain ⟨m,hm,δ,hδ,h⟩ := cutoff hC
  obtain ⟨L₀,h₀⟩ := exists_nat_gt (2/δ)
  let d := m+m
  refine ⟨d,L₀,fun L n hL => ?_⟩
  have hL' : (0:ℝ) < L := lt_trans (by positivity) (h₀.trans_le (by exact_mod_cast hL))
  have hL'' : 0 < L := by exact_mod_cast hL'
  have hsmall : (2:ℝ)/L ≤ δ := by
    rw [div_le_iff₀ hL', mul_comm, ← div_le_iff₀ hδ]
    exact h₀.le.trans (by exact_mod_cast hL)
  let f (x : ℂ) := fejer m x ^ n
  let Q := d*n/L+1
  let S := periodize L (mesh L Q f) 0
  have hQ : 0 < Q := Nat.succ_pos _
  have hS : 1 ≤ ‖S‖ :=
    one_le_total (fun x => pow_nonneg (fejer_nonneg _ x) _) (by simp [f, fejer_one hm]) hL'' hQ
  have hS' : S ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf : Trig (d*n) f := (fejer_trig _).pow _
  refine ⟨_, (hf.mesh L Q).const_mul S⁻¹, ?_, ?_⟩
  · intro z
    unfold periodize
    simp only [← mul_sum]
    change S⁻¹ * periodize L (mesh L Q f) z = 1
    rw [const_total hf hL'' (Nat.lt_succ_self _)]
    exact inv_mul_cancel₀ hS'
  intro z hz i hi
  let y := point L i z
  let x : ℝ := offset L i / L
  have hx : |x| ≤ 1/2 := by
    rw [show x = _ from rfl, abs_div, abs_of_pos hL', div_le_div_iff₀ hL' (by norm_num),
      one_mul, mul_comm]
    exact_mod_cast two_offset hi
  have hy : ‖y - x‖ ≤ δ := by
    unfold y point x
    push_cast
    rw [add_div, add_sub_cancel_right, norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right hz hL'.le).trans hsmall
  refine ⟨(h x hx y 0 hy (by simpa using hδ.le)).1, ?_⟩
  change ‖S⁻¹ * mesh L Q f y‖ * (C * ‖gap y‖)^n ≤ (Q:ℝ) * (1/4)^n
  rw [norm_mul, norm_inv, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hS)).trans ?_
  unfold mesh
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ ((1/4)^n) ?_).trans_eq (by simp)
  intro j hj
  unfold f
  rw [norm_pow, ← mul_pow, mul_comm]
  refine pow_le_pow_left₀ (by positivity) (h x hx y _ hy ?_).2 _
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right ?_ hL'.le).trans hsmall
  have : (j:ℝ) < Q := by exact_mod_cast mem_range.mp hj
  rw [div_le_iff₀ (by positivity)]; linarith

/-! ### Averaging theorem -/

open Filter

def average (L : ℕ) (w : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range L, w i z * f (z + offset L i)

/-- A fixed holomorphic partition of unity indexed by `L` centered integer
shifts, giving a periodic approximation operator with bandwidth `K`. -/
structure Averager (L K : ℕ) (E : ℝ) where
  w : ℕ → ℂ → ℂ
  diff (i : ℕ) : Differentiable ℂ (w i)
  total (z : ℂ) : ∑ i ∈ range L, w i z = 1
  approx (B : ℝ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
      (hb : ∀ z, ‖z‖ ≤ L → ‖f z‖ ≤ B) :
    ∃ p, Trig K p ∧ ∀ z : ℂ, ‖z‖ ≤ 2 → ‖average L w f z - p z‖ ≤ B * E

theorem average_eq {L : ℕ} (hL : 0 < L) (w f : ℂ → ℂ) :
    average L (fun i z => w (point L i z)) f =
      periodize L (fun x => w x * f (x * L)) := by
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext z
  simp [average, periodize, point, h]

theorem decay (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, L ≤ n →
      (L:ℝ) * (((d*n/L+1:ℕ) : ℝ) * (1/4)^n) ≤ Real.exp (-(n:ℝ)/2) := by
  have he : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have ht := (tendsto_self_mul_const_pow_of_lt_one (r := (1/4)*Real.exp (1/2))
    (by positivity) (by linarith)).const_mul ((d+1:ℕ):ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro L hL
  have : L * (d*n/L+1) ≤ (d+1)*n := by
    rw [mul_add, mul_one, add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hL
  rw [show -(n:ℝ)/2 = -(n*(1/2)) by ring, Real.exp_neg, Real.exp_nat_mul,
      ← one_div, le_div_iff₀ (by positivity),
      ← mul_assoc (L:ℝ), mul_assoc, ← mul_pow]
  rw [← mul_assoc] at hn
  refine le_trans ?_ hn.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- For precision parameter `n ≥ L`, average over `L` shifts with
periodic approximation error `exp(-n/2)` (relative to the norm on
the large disk), bandwidth `O(n/L)`. -/
theorem averaging :
    ∃ d L₀ : ℕ, ∀ L n : ℕ, L₀ ≤ L → L ≤ n →
    Nonempty (Averager L (d*n/L) (Real.exp (-(n:ℝ)/2))) := by
  obtain ⟨C,hC,hp⟩ := local_approx
  obtain ⟨d,L₀,hw⟩ := exists_window C hC
  obtain ⟨N,hN⟩ := eventually_atTop.1 (decay d)
  refine ⟨d+1,max (max N L₀) 1, fun L n hL hn => ?_⟩
  obtain ⟨w,h⟩ := hw L n (by omega)
  refine ⟨⟨fun i z => w (point L i z), ?_, h.total, ?_⟩⟩
  · exact fun i => h.trig.differentiable.comp (by unfold point; fun_prop)
  intro B f hf hb
  have hb' : Bounded B (fun x => f (x * L)) := by
    refine ⟨by fun_prop, fun x hx => hb _ ?_⟩
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity)
      ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))
  obtain ⟨p,hp',he⟩ := hp n _ _ hb'
  have hl : 0 < L := by omega
  rw [add_mul, one_mul]
  refine ⟨_, (h.trig.mul hp').periodize hl, fun z hz => ?_⟩
  rw [average_eq hl]
  unfold periodize
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hN n (by omega) L hn) hb'.nonneg)
  rw [mul_left_comm B]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (by rw [card_range])
  intro i hi
  rw [← mul_sub, norm_mul]
  obtain ⟨hx, hw'⟩ := h.bound z hz i hi
  refine (mul_le_mul_of_nonneg_left (he _ hx) (norm_nonneg _)).trans ?_
  rw [mul_left_comm _ B]
  exact mul_le_mul_of_nonneg_left hw' hb'.nonneg

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Localization
section

/-!
# Localization and path simulation in one slot

Peel the kernel: remove an exponential wave corresponding to one
logarithm. Under small integer shifts the peeled kernel is unchanged on
most columns, after a change of basis `V` depending on the variable.
Thus we may replace the kernel using an appropriate average up to a
low-rank error: even after transformation shift errors can be routed
through the indices of the boundary columns, paired with an evaluation
index and the register.

By Fourier averaging we can further replace by a short sum of waves,
up to a small analytic error that is still small after transformation.
Waves transform exactly to blocks on the corresponding paths. Finally
partition into residue intervals to perfectly frame the paths, up to a
second low-rank error.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

open Matrix MatrixApprox Fourier

variable {Z : Type} [Fintype Z] [DecidableEq Z]
  {n m K L R : ℕ}

abbrev fringe (L : ℕ) (j : Fin m) : Prop := j.val < L ∨ m ≤ j.val + L

theorem card_fringe (m L : ℕ) : Fintype.card {j : Fin m // fringe L j} ≤ 2 * L := by
  let f (j : Fin m) := if j.val < L then j.val else 2 * L - (m - j.val)
  have hf (j : Fin m) (h : fringe L j) : f j < 2 * L := by
    unfold fringe at h
    unfold f
    split <;> omega
  refine (Fintype.card_le_of_injective
    (fun (j : {j : Fin m // fringe L j}) => (⟨f j, hf j j.property⟩ : Fin (2 * L))) ?_).trans_eq
    (Fintype.card_fin _)
  rintro ⟨j,hj⟩ ⟨k,hk⟩ h
  have h' : f j = f k := congrArg Fin.val h
  apply Subtype.ext
  change j = k
  unfold fringe at hj hk
  unfold f at h'
  split_ifs at h' <;> omega

/-! ### Local coordinates on residues -/

def digit (R : ℕ) (j : ZMod n) : ℤ := j.val % R

theorem abs_digit (hR : 0 < R) (j : ZMod n) : |digit R j| < R := by
  have h : (0:ℤ) < R := by positivity
  rw [digit, abs_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact Int.emod_lt_of_pos _ h

section

variable [NeZero n] [NeZero R]

abbrev bad (K R : ℕ) [NeZero R] (j : ZMod n) : Prop :=
  fringe K ⟨j.val, j.val_lt⟩ ∨
  fringe K ⟨j.val % R, Nat.mod_lt _ (NeZero.pos R)⟩

theorem card_bad (K : ℕ) :
    Fintype.card {j : ZMod n // bad K R j} ≤ 2*K + 2*K * (n/R+1) := by
  rw [Fintype.card_subtype]
  unfold bad
  rw [Finset.filter_or]
  refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (card_fringe n K)
    refine Fintype.card_le_of_injective
      (fun j => ⟨⟨j.val.val,j.val.val_lt⟩,j.property⟩) ?_
    intro i j h
    exact Subtype.ext (ZMod.val_injective n (congrArg (fun x => x.val.val) h))
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (card_fringe R K))
    let q (j : ZMod n) : Fin (n/R+1) := ⟨j.val / R, Nat.lt_succ_of_le
      (Nat.div_le_div_right j.val_lt.le)⟩
    suffices _ from (Fintype.card_le_of_injective
      (fun j => ((⟨_,j.property⟩, q j.val) : {i : Fin R // fringe K i} × Fin (n/R+1)))
      this).trans_eq (by simp)
    intro i j h
    have h₁ : i.val.val % R = j.val.val % R := congrArg (fun x => x.1.val.val) h
    have h₂ : i.val.val / R = j.val.val / R := congrArg (fun x => x.2.val) h
    refine Subtype.ext (ZMod.val_injective n ?_)
    rw [← Nat.mod_add_div i.val.val R, h₁, h₂, Nat.mod_add_div]

theorem digit_sub {j k : ZMod n} (hk : ¬ bad K R k) {b : ℤ} (hb : b ∈ band K)
    (h : j-k = b) : digit R j - digit R k = b := by
  simp only [bad, fringe, not_or, not_lt, not_le] at hk
  rw [Finset.mem_Icc] at hb
  have hval : (j.val:ℤ) = b + k.val := by
    have : j = ((b + k.val:ℤ):ZMod n) := by simp [sub_eq_iff_eq_add.mp h]
    rw [this, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega
  rw [digit, hval, ← Int.add_emod_emod, digit, ← Int.natCast_mod, Int.emod_eq_of_lt]
    <;> omega

end

/-! ### Realization on all slots -/

open Complex (exp)
open Mobile (refHom)

def target (l : ℂ) (j k : ZMod n) : ℂ :=
  exp (l/n) * refHom (tateChar n (j-k))

theorem target_pow [NeZero n] (l : ℂ) (j k : ZMod n) :
    target l j k ^ n = exp l := by
  rw [target, mul_pow, ← map_pow, tateChar_pow, map_one, mul_one,
    ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem target_eq_iff [NeZero n] (l : ℂ) (j k : ZMod n) (b : ℤ) :
    target l j k = exp (periodShift l b / n) ↔ j-k = b := by
  have : exp (tatePeriod * b / n) = refHom (tateChar n b) := by
    rw [tateChar_intCast, map_zpow₀, show refHom (tateRoot n) = exp (tatePeriod / n) from
      coe_tateRoot n, ← Complex.exp_int_mul]
    ring_nf
  rw [target, periodShift, add_div, Complex.exp_add, this,
    mul_right_inj' (Complex.exp_ne_zero _), refHom.injective.eq_iff, (injective_tateChar n).eq_iff]

theorem weight_split (l : ℂ) (j k : ZMod n) (a : Fin n) :
    weight (target l j k) a =
      weight (target l j 0) a * refHom (tateChar n k)^a.val := by
  simp only [weight, target, sub_zero, AddChar.map_sub_eq_div, map_div₀]
  rw [← mul_div_assoc, inv_div, div_eq_mul_inv _ (exp _ * _), mul_pow]
  ring

abbrev Modes (m : ℕ) := Matrix (Fin m) (Fin m) Entire

variable (F : Flow Z)

def realize (n : ℕ) (l : ℂ) (A : Modes m) : Blocks (Slot n m) Z ℂ := fun j k =>
  transform F n (target l j.1 k.1) (A j.2 k.2)

theorem realize_sub (n : ℕ) (l : ℂ) (A B : Modes m) :
    flat (realize F n l A) - flat (realize F n l B) = flat (realize F n l (A-B)) := by
  ext; simp [flat, realize]

theorem rank_realize [NeZero n] (l : ℂ) {T : Type} [Fintype T]
    (A : Matrix (Fin m) T Entire) (B : Matrix T (Fin m) Entire) :
    LowRank ((n:ℝ) * Fintype.card T * Fintype.card Z) (flat (realize F n l (A*B))) := by
  let X := Matrix.of fun (i : Slot n m × Z) (q : Fin n × T × Z) =>
    weight (target l i.1.1 0) q.1 *
      F.eval (coord q.1) (A i.1.2 q.2.1) i.2 q.2.2
  let Y := Matrix.of fun (q : Fin n × T × Z) (j : Slot n m × Z) =>
    refHom (tateChar n j.1.1)^q.1.val *
      F.eval (coord q.1) (B q.2.1 j.1.2) q.2.2 j.2
  suffices flat (realize F n l (A*B)) = X * Y by
    rw [this]
    exact (LowRank.mul X Y).mono (by simp [mul_assoc])
  ext i j
  simp only [flat, of_apply, realize, transform_eq, Matrix.sum_apply, Matrix.mul_apply, map_sum,
    Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, Fintype.sum_prod_type, X, Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [weight_split]
  ring

theorem small_realize [NeZero n] {l : ℂ} {A : Modes m} {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j, ‖ev x (A i j)‖ ≤ B)
    (he : Real.exp ‖l‖ * (B * F.evalCost) ≤ Real.exp h) :
    MatSmall h (flat (realize F n l A)) := by
  intro i j
  refine (norm_transform_le _ (Real.one_le_exp (norm_nonneg _)) (target_pow ..) ?_
    (fun x hx => hb x hx i.1.2 j.1.2) i.2 j.2).trans he
  rw [← Complex.exp_neg, Complex.norm_exp, Real.exp_le_exp, ← norm_neg l]
  exact Complex.re_le_norm _

theorem path_wave [NeZero n] (l : ℂ) (b : ℤ) (j k : ZMod n) :
    transform F n (target l j k) (wave (periodShift l b)) =
      if j-k = b then F.step (periodShift l b) else 0 := by
  rw [transform_wave _ (by rw [target_pow, exp_periodShift])]
  simp only [target_eq_iff]

def pathKernel (m : ℕ) (l : ℂ) (b : ℤ) : Modes m :=
  wave (periodShift l b) • (1 : Modes m)

theorem realize_path [NeZero n] (l : ℂ) (b : ℤ) :
    realize F n l (pathKernel m l b) = pureSlot F l b := by
  funext j k
  have he : j = rot 1 b k ↔ j.1 - k.1 = b ∧ j.2 = k.2 := by
    simp [Prod.ext_iff, rot, sub_eq_iff_eq_add]
  by_cases h : j.2 = k.2 <;>
    simp [pureSlot, realize, pathKernel, he, h, path_wave, ite_smul]

/-- Original arithmetic blocks at the reference marking. -/
def actual (n m : ℕ) (l : ℂ) (Q : Polynomial ℂ) : Blocks (Slot n m) Z ℂ :=
  realize F n l (kernel m (exp l) Q)

theorem actual_apply (l : ℂ) (Q : Polynomial ℂ) (j k : Slot n m) :
    actual F n m l Q j k =
      block F n (exp l) Q (target l j.1 k.1) j.2 k.2 :=
  transform_kernel ..

/-! ### The rank correction -/

def atX (x : ℂ) (A : Modes m) := A.map (ev x)

@[simp] theorem atX_mul (x : ℂ) (A B : Modes m) :
    atX x (A*B) = atX x A * atX x B := Matrix.map_mul

@[simp] theorem atX_one (x : ℂ) : atX x (1 : Modes m) = 1 := by simp [atX]

theorem atX_ext {A B : Modes m} (h : ∀ x, atX x A = atX x B) : A = B :=
  Matrix.ext fun i j => Entire.ext fun x => congrArg (fun M => M i j) (h x)

def modal (m : ℕ) (p : Polynomial ℂ) : Modes m :=
  .of fun i j => Entire.poly (cardinal i (p+j.val))

@[simp] theorem atX_modal (x : ℂ) (p : Polynomial ℂ) :
    atX x (modal m p) = V m (p.eval x) := by
  ext; simp [atX, modal, eval_cardinal, V]

theorem rank_fringe [NeZero n] (l : ℂ) {A : Modes m}
    (h : ∀ x i j, ¬ fringe L j → (atX x A * V m x) i j = 0) :
    LowRank ((n:ℝ) * (2*L) * Fintype.card Z) (flat (realize F n l A)) := by
  let B := A * modal m Polynomial.X
  let C := modal m (-Polynomial.X)
  have hz (i j : Fin m) (hj : ¬ fringe L j) : B i j = 0 := by
    refine Entire.ext fun x => ?_
    rw [map_zero]
    change atX x (A * modal m Polynomial.X) i j = 0
    rw [atX_mul, atX_modal, Polynomial.eval_X]
    exact h x i j hj
  have he : A = B * C := by
    exact atX_ext fun x => by simp [B, C, mul_assoc, V_inv]
  let e : {j : Fin m // fringe L j} → Fin m := Subtype.val
  have he' : A = (B.submatrix id e) * (C.submatrix e id) := by
    rw [he]
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fringe L)]
    suffices (∑ j : {j : Fin m // ¬ fringe L j}, B i j * C j k) = 0 by
      rw [this, add_zero]
      rfl
    exact Finset.sum_eq_zero fun j _ => by rw [hz i j j.property, zero_mul]
  rw [he']
  refine (rank_realize ..).mono ?_
  gcongr
  exact_mod_cast card_fringe m L

variable {E : ℝ}

section

variable (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ)

theorem peeled_diff (i j : Fin m) :
    Differentiable ℂ (fun x => peeled m l Q x i j) := by
  simp only [peeled, Matrix.smul_apply, smul_eq_mul, ← kernel_eval]
  exact (by fun_prop : Differentiable ℂ (fun x => exp (-l*x))).mul (Entire.diff _)

def averaged (m : ℕ) : Modes m :=
  Matrix.of fun i j =>
    wave l * ⟨average L w.w (fun x => peeled m l Q x i j), by
      change Differentiable ℂ _
      unfold average
      exact Differentiable.fun_sum fun _ _ =>
        (w.diff _).mul ((peeled_diff l Q i j).comp (differentiable_id.add_const _))⟩

theorem ev_averaged (x : ℂ) (i j : Fin m) :
    ev x (averaged w l Q m i j) =
      exp (l*x) * average L w.w (fun y => peeled m l Q y i j) x := rfl

theorem atX_averaged (x : ℂ) :
    atX x (averaged w l Q m) =
      exp (l*x) • (∑ i ∈ Finset.range L, w.w i x • peeled m l Q (x + offset L i)) := by
  ext; simp [atX, ev_averaged, average, Matrix.sum_apply]

theorem atX_kernel (x : ℂ) :
    atX x (kernel m (exp l) Q) = exp (l*x) • peeled m l Q x := by
  rw [peeled, smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
  exact Matrix.ext fun _ _ => kernel_eval ..

theorem averaged_column (x : ℂ) (i j : Fin m) (hj : ¬ fringe L j) :
    (atX x (averaged w l Q m) * V m x) i j = (atX x (kernel m (exp l) Q) * V m x) i j := by
  rw [atX_averaged, atX_kernel, smul_mul_assoc, smul_mul_assoc, Matrix.smul_apply,
    Matrix.smul_apply]
  congr 1
  rw [Finset.sum_mul, Matrix.sum_apply]
  trans (∑ a ∈ Finset.range L, w.w a x) • (peeled m l Q x * V m x) i j
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_mul_assoc, Matrix.smul_apply, peeled_shift]
    have := abs_le.mp (offset_le ha)
    unfold fringe at hj
    constructor <;> omega
  · rw [w.total, one_smul]

end

/-! ### Short-wave kernels -/

def waves (K : ℕ) (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) : Modes m :=
  .of fun i j => ∑ b ∈ band K, c i j b • wave (periodShift l b)

theorem ev_waves (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) (i j : Fin m) (x : ℂ) :
    ev x (waves K l c i j) = exp (l*x) * ∑ b ∈ band K, c i j b * freq b x := by
  rw [waves, of_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [map_smul, ev_wave, periodShift, add_mul, Complex.exp_add, smul_eq_mul, freq]
    ring

theorem approx_waves (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B) :
    ∃ c : Fin m → Fin m → ℤ → ℂ, ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j,
      ‖ev x ((averaged w l Q m - waves K l c) i j)‖ ≤ Real.exp (‖l‖ * 2) * (B * E) := by
  choose p hp he using fun i j : Fin m => w.approx B _ (peeled_diff l Q i j)
    (fun x hx => hb x hx i j)
  choose c hc using hp
  refine ⟨c, fun x hx i j => ?_⟩
  rw [Matrix.sub_apply, map_sub, ev_averaged, ev_waves, ← mul_sub, ← hc, norm_mul,
      Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_))
    (he i j x hx) (norm_nonneg _) (Real.exp_pos _).le
  rw [norm_mul]
  gcongr

theorem near_waves [NeZero n] (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ c, Near ((n:ℝ) * (2*L) * Fintype.card Z) h
      (flat (actual F n m l Q)) (flat (realize F n l (waves K l c))) := by
  obtain ⟨c,hc⟩ := approx_waves w l Q hb
  refine ⟨c, (Near.of_corrected
    (C := flat (realize F n l (averaged w l Q m))) ?_ ?_).symm⟩
  · rw [← neg_sub, realize_sub]
    exact (small_realize F hc he).neg
  · rw [actual, realize_sub]
    apply rank_fringe
    intro x i j hj
    have hsub (A B : Modes m) : atX x (A-B) = atX x A - atX x B := by
      ext; simp [atX]
    rw [hsub, sub_mul, Matrix.sub_apply, averaged_column _ _ _ _ _ _ hj, sub_self]

/-! ### Frame the waves -/

def coeffMat (K R : ℕ) (c : Fin m → Fin m → ℤ → ℂ) :
    Matrix (Slot n m) (Slot n m) ℂ :=
  Matrix.of fun j k =>
    ∑ b ∈ band K,
      if j.1 - k.1 = b ∧ digit R j.1 - digit R k.1 = b then c j.2 k.2 b else 0

theorem coherent_coeffMat (K R : ℕ) (c : Fin m → Fin m → ℤ → ℂ) :
    coherent (digit R) (coeffMat (n := n) K R c) := by
  intro j k h
  rw [coeffMat, Matrix.of_apply] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hb
  next he => rw [← Int.cast_sub, he.2, he.1]
  next => contradiction

theorem on_frame [NeZero n] [NeZero R] (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ)
    (j k : Slot n m) (hk : ¬ bad K R k.1) :
    realize F n l (waves K l c) j k =
      localSlot F l (digit R) (coeffMat K R c) j k := by
  rw [realize, waves, Matrix.of_apply, map_sum,
      localSlot, coeffMat, Matrix.of_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, path_wave]
  by_cases h : j.1 - k.1 = b
  · simp [h, digit_sub hk hb h]
  · simp [h]

theorem bad_le [NeZero n] [NeZero R] (hR : R ≤ n)
    {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R) :
    (Fintype.card {j : ZMod n // bad K R j} : ℝ) ≤ e * n := by
  rw [← mul_le_mul_iff_left₀ (by exact_mod_cast NeZero.pos R : (0:ℝ) < R)]
  calc
    _ ≤ 6 * (K:ℝ) * n := by
      norm_cast
      calc
        _ ≤ (2*K + 2*K * (n/R+1)) * R := by gcongr; exact card_bad K
        _ = 2*K * (2*R + n/R*R) := by ring
        _ ≤ 2*K * (2*n + n) := by gcongr; exact Nat.div_mul_le_self _ _
        _ = _ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring)

theorem lowRank_cut [NeZero n] [NeZero R] (hR : R ≤ n) {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R)
    (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) :
    LowRank (e * Fintype.card (Slot n m × Z))
      (flat (realize F n l (waves K l c)) -
        flat (localSlot F l (digit R) (coeffMat K R c))) := by
  refine (LowRank.of_cols (fun k => bad K R k.1.1) ?_).mono ?_
  · rintro ⟨j,z⟩ ⟨k,z'⟩ h
    rw [Matrix.sub_apply, flat, flat, Matrix.of_apply, Matrix.of_apply, on_frame _ _ _ _ _ h,
      sub_self]
  · let f : {k : Slot n m × Z // bad K R k.1.1} ≃ ({j : ZMod n // bad K R j} × Fin m) × Z :=
      { toFun := fun ⟨((j,i),z), h⟩ => ((⟨j,h⟩,i),z)
        invFun := fun ((⟨j,h⟩,i),z) => ⟨((j,i),z),h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr f]
    simp only [Slot, Fintype.card_prod, ZMod.card, Nat.cast_mul, ← mul_assoc]
    gcongr
    exact bad_le hR hK

/-- At unit parameters (peeled norm bound `B`, which here can be
arbitrary), the arithmetic matrix in one slot is approximately
framed by small translations. -/
theorem localization [NeZero n] [NeZero R] (w : Averager L K E)
    (l : ℂ) (Q : Polynomial ℂ) {B h e : ℝ} (hR : R ≤ n)
    (hL : 4 * (L:ℝ) ≤ e * m) (hK : 12 * (K:ℝ) ≤ e * R)
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ U, coherent (digit R) U ∧
      Near (e * Fintype.card (Slot n m × Z)) h
        (flat (actual F n m l Q)) (flat (localSlot F l (digit R) U)) := by
  obtain ⟨c,hc⟩ := near_waves F (n := n) w l Q hb he
  refine ⟨_, coherent_coeffMat K R c, (hc.trans_lowRank
    (lowRank_cut F hR (e := e/2) (by linarith) l c)).mono ?_ le_rfl⟩
  rw [← sub_nonneg]
  simp only [Slot, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul]
  linear_combination (n:ℝ) * (Fintype.card Z : ℝ) / 2 * hL

/-! ### Kernel estimates and simulation of a prescribed path -/

theorem expPoly_error (t : ℕ) (a z : ℂ) :
    ‖(expPoly t a).eval z - exp (a*z)‖ ≤ (Real.exp) (-t + 4*‖a*z‖) := by
  let f (j : ℕ) := if j < t then (a*z)^j / j.factorial else 0
  have hp : HasSum f ((expPoly t a).eval z) := by
    suffices (expPoly t a).eval z = ∑ j ∈ Finset.range t, f j by
      rw [this]
      exact hasSum_sum_of_ne_finset_zero (fun _ hj => ite_eq_right (mt Finset.mem_range.mpr hj))
    rw [expPoly, eval_pref]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold f
    rw [ite_eq_left (Finset.mem_range.mp hj), mul_pow]
    ring
  rw [Complex.exp_eq_exp_ℂ, Real.exp_add, Real.exp_eq_exp_ℝ]
  refine (hp.sub (NormedSpace.expSeries_div_hasSum_exp (a*z))).norm_le_of_bounded
    ((NormedSpace.expSeries_div_hasSum_exp (4*‖a*z‖)).mul_left (NormedSpace.exp (-(t:ℝ))))
    (fun j => ?_)
  rw [← Real.exp_eq_exp_ℝ]
  unfold f
  split
  · rw [sub_self, norm_zero]; positivity
  next h =>
    rw [zero_sub, norm_neg, norm_div, norm_pow, Complex.norm_natCast,
      mul_pow (4:ℝ), ← mul_div_assoc, ← mul_assoc]
    gcongr
    refine le_mul_of_one_le_left (by positivity) ?_
    have h1 : (Real.exp) 1 ≤ 4 := by
      have h' : (Real.exp) (1/2) ≤ 2 :=
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
      rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1/2)]
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_one,
      ← mul_one (t:ℝ), Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 t).trans
      (pow_le_pow_right₀ (by norm_num) (not_lt.mp h))

variable {x α : ℂ}

theorem norm_node (hx : ‖x‖ ≤ m) (j : Fin m) :
    ‖x+j.val‖ ≤ 2 * m := by
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_natCast, two_mul]
  exact add_le_add hx (by exact_mod_cast j.isLt.le)

theorem small_V (hx : ‖x‖ ≤ m) : MatSmall (6*m) (V m x) := by
  intro i j
  exact (norm_cardinal i _).trans (Real.exp_le_exp.mpr (by linarith [norm_node hx j]))

theorem norm_eigenPow {s : ℝ} (hs : 0 ≤ s) (hα : ‖α⁻¹‖ ≤ (Real.exp) s) (j : Fin m) :
    ‖α⁻¹ ^ j.val‖ ≤ (Real.exp) (m*s) := by
  rw [norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hα _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hs) j.isLt.le)

theorem dataset_error (hx : ‖x‖ ≤ m) {Q : Polynomial ℂ} {y : ℂ} {a : ℝ}
    (h : ∀ j : Fin m, ‖eig α Q x j - y‖ ≤ (Real.exp) a) :
    MatSmall (a + 13*m) (dataset m α Q x - y • 1) := by
  intro i k
  rw [dataset_sub]
  refine (norm_sum_le_exp (fun j => norm_mul_le_exp
    (norm_mul_le_exp (small_V hx i j) (h j))
    (small_V ((norm_neg _).trans_le hx) j k))).trans ?_
  rw [Fintype.card_fin, Real.exp_le_exp]
  linarith [Real.log_le_self (show (0:ℝ) ≤ m by positivity)]

theorem small_dataset {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hα : ‖α⁻¹‖ ≤ (Real.exp) s) (hd : (d:ℝ) ≤ (Real.exp) A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (A + 3*t + (17+s)*m) (dataset m α (param d p) x) := by
  let a := m*s + (A + ((t:ℝ) + (0 + 2*(2*m + t))))
  rw [show A + 3*t + (17+s)*m = a + 13*m by unfold a; ring]
  rw [← sub_zero (dataset _ _ _ _), ← zero_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ)]
  apply dataset_error hx
  intro j
  rw [eig, sub_zero, param, Polynomial.eval_mul, Polynomial.eval_C]
  apply norm_mul_le_exp (norm_eigenPow hs hα j)
  apply norm_mul_le_exp ((Complex.norm_natCast d).trans_le hd)
  refine (norm_interp_eval (a := 0) (fun i => by simpa using hp i) _).trans ?_
  gcongr
  exact norm_node hx j

theorem norm_exp_inv {s : ℝ} {l : ℂ} (hl : ‖l‖ ≤ s) : ‖(exp l)⁻¹‖ ≤ (Real.exp) s := by
  rw [← Complex.exp_neg]
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa using hl))

theorem small_peeled {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ}
    {l : ℂ} (hl : ‖l‖ ≤ s) (hd : (d:ℝ) ≤ (Real.exp) A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (s*m + (A + 3*t + (17+s)*m)) (peeled m l (param d p) x) := by
  intro i j
  rw [peeled, Matrix.smul_apply, smul_eq_mul]
  have hs : 0 ≤ s := (norm_nonneg _).trans hl
  refine norm_mul_le_exp ?_ (small_dataset hs (norm_exp_inv hl) hd hp hx i j)
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, norm_neg, Real.exp_le_exp]
  gcongr

theorem small_block [NeZero n] {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ (Real.exp) m)
    (hα : ‖α⁻¹‖ ≤ (Real.exp) s) {y : ℂ} (hy : y^n = α) (hd : (d:ℝ) ≤ (Real.exp) A)
    (hp : Mobile.UnitBound p) (i j : Fin m) :
    MatSmall (s + ((A + 3*t + (17+s)*m) + m)) (block F n α (param d p) y i j) := by
  rw [← transform_kernel]
  intro z z'
  refine (norm_transform_le F (Real.one_le_exp hs) hy hα (fun x hx => by
      rw [kernel_eval]
      exact small_dataset hs hα hd hp (hx.trans hm) i j) z z').trans ?_
  rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
  gcongr

theorem eig_error {s : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hx : ‖x‖ ≤ m) (t : ℕ) (j : Fin m) :
    ‖eig (exp a) (expPoly t a) x j - exp (a*x)‖ ≤ (Real.exp) (-t + 9*s*m) := by
  have h : exp (a*x) = (exp a)⁻¹ ^ j.val * exp (a*(x+j.val)) := by
    rw [mul_add, Complex.exp_add, mul_comm a (j.val:ℂ), Complex.exp_nat_mul,
      inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  rw [eig, h, ← mul_sub]
  have hs := (norm_nonneg _).trans ha
  rw [show -t + 9*s*m = m*s + (-t + 4*(s*(2*m))) by ring]
  refine norm_mul_le_exp (norm_eigenPow hs (norm_exp_inv ha) j)
    ((expPoly_error ..).trans ?_)
  rw [norm_mul]
  gcongr
  exact norm_node hx _

theorem ev_pathKernel (l : ℂ) (b : ℤ) (x : ℂ) (i j : Fin m) :
    ev x (pathKernel m l b i j) = (exp (periodShift l b * x) • (1 : Matrix _ _ ℂ)) i j := by
  by_cases h : i = j <;> simp [h, pathKernel]

/-- Simulate the path of winding `b` in one coordinate using suitable kernel parameters. -/
theorem good_path [NeZero n] {s : ℝ} {l : ℂ} {b : ℤ} (hl : ‖l‖ ≤ s)
    (hb : ‖periodShift l b‖ ≤ s) (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ (Real.exp) m) (t : ℕ) :
    Near 0 (s + ((-t + 9*s*m + 13*m) + m))
      (flat (actual F n m l (expPoly t (periodShift l b)))) (flat (pureSlot F l b)) := by
  apply MatSmall.near
  rw [actual, ← realize_path, realize_sub]
  refine small_realize (B := (Real.exp) (-t + 9*s*m + 13*m)) F ?_ ?_
  · intro x hx i j
    rw [Matrix.sub_apply, map_sub, kernel_eval, ev_pathKernel,
      ← exp_periodShift l b, ← Matrix.sub_apply]
    exact dataset_error (hx.trans hm) (eig_error hb (hx.trans hm) t) i j
  · rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
    have : 0 ≤ F.evalCost := zero_le_one.trans F.evalCost_ge
    gcongr

theorem small_step {s D : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hc : F.evalCost ≤ (Real.exp) D) :
    MatSmall (s*2 + D) (F.step a) := by
  have : F.step a = F.eval 0 (wave a) := by simp [Flow.eval_wave]
  rw [this]
  intro i j
  rw [Real.exp_add]
  refine (F.norm_eval_le (b := (Real.exp) (s*2)) (by simp) ?_ i j).trans
    (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
  intro y hy
  rw [ev_wave]
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  exact (Complex.norm_exp_le_exp_norm _).trans (by rw [norm_mul]; gcongr)

theorem small_path {s D : ℝ} {l : ℂ} {b : ℤ} (hb : ‖periodShift l b‖ ≤ s)
    (hc : F.evalCost ≤ (Real.exp) D) :
    MatSmall (s*2 + D) (flat (pureSlot (n := n) (m := m) F l b)) := by
  intro i j
  rw [flat, Matrix.of_apply, pureSlot]
  split
  · rw [one_smul]; exact small_step F hb hc _ _
  · simp [(Real.exp_pos _).le]

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Certification
section

/-!
# Threading and certifying torus models

Here we lift relative-rank and error estimates from each slot to
the full move, and isolate sufficient scale inequalities to certify
a model (`Model.Criteria.ready`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix MatrixApprox

/-! ### Threading estimates -/

namespace Thread

open scoped Kronecker

variable {I J Z : Type}

abbrev Idle (i : I) (J : Type) := {t // t ≠ i} → J

variable [DecidableEq I]

def unpair (i : I) : ((I → J) × Z) ≃ (Idle i J × J × Z) :=
  (Equiv.prodCongr
    ((Equiv.piSplitAt i (fun _ => J)).trans (Equiv.prodComm _ _))
    (Equiv.refl _)).trans (Equiv.prodAssoc ..)

variable [Fintype I] [DecidableEq J]

/-- Act in one slot. -/
def lift (i : I) (A : Blocks J Z ℂ) : Big (I → J) Z ℂ :=
  ((1 : Matrix (Idle i J) (Idle i J) ℂ) ⊗ₖ flat A).submatrix (unpair i) (unpair i)

theorem part_lift (i : I) (A : Blocks J Z ℂ) (j k : I → J) :
    part (lift i A) j k = if ∀ t, t ≠ i → j t = k t then A (j i) (k i) else 0 := by
  ext z z'
  change (1 : Matrix (Idle i J) (Idle i J) ℂ) (fun t => j t) (fun t => k t)
      * A (j i) (k i) z z' = _
  rw [Matrix.one_apply]
  simp only [funext_iff, Subtype.forall]
  split <;> simp

theorem small_lift (i : I) {A : Blocks J Z ℂ} {a : ℝ} (h : MatSmall a (flat A)) :
    MatSmall a (lift i A) := by
  unfold lift
  apply MatSmall.submatrix
  exact (MatSmall.one.kronecker h).mono (zero_add a).le

variable [Fintype J] [Fintype Z]

theorem near_lift (i : I) {A B : Blocks J Z ℂ} {a r : ℝ}
    (h : Near (r * Fintype.card (J × Z)) a (flat A) (flat B)) :
    Near (r * Fintype.card ((I → J) × Z)) a (lift i A) (lift i B) := by
  unfold lift
  apply Near.submatrix
  refine (h.kronecker_left MatSmall.one).mono ?_ (zero_add a).le
  rw [Fintype.card_congr (unpair i), Fintype.card_prod (α := Idle i J), Nat.cast_mul]
  exact (mul_left_comm ..).le

variable [DecidableEq Z]

theorem part_partial (A : I → Blocks J Z ℂ) {l : List I} (hl : l.Nodup)
    (j k : I → J) :
    part (l.map (fun i => lift i (A i))).prod j k =
      if ∀ t, t ∉ l → j t = k t then
        (l.map (fun i => A i (j i) (k i))).prod else 0 := by
  induction l generalizing j with
  | nil =>
    ext
    simp [part, ← funext_iff, Matrix.one_apply]
    by_cases h : j = k <;> simp [h, Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let m : I → J := Function.update j i (k i)
    have hmi : m i = k i := Function.update_self ..
    have hm (t) (h : t ≠ i) : j t = m t := (Function.update_of_ne h _ _).symm
    rw [List.map_cons, List.prod_cons, part_mul, Finset.sum_eq_single m]
    · have hu : (∀ t, t ∉ l → m t = k t) ↔ (∀ t, t ∉ i::l → j t = k t) := by
        simp only [List.mem_cons, not_or]
        constructor
        · exact fun h t ht => (hm t ht.1).trans (h t ht.2)
        · intro h t ht
          by_cases he : t = i
          · simpa [he] using hmi
          · exact (hm t he).symm.trans (h t ⟨he,ht⟩)
      have hv : l.map (fun t => A t (m t) (k t)) = l.map (fun t => A t (j t) (k t)) := by
        refine List.map_congr_left fun t ht => ?_
        rw [hm t (by rintro rfl; contradiction)]
      simp only [part_lift, ite_eq_left hm, hmi, ih hl, hu, hv, List.map_cons, List.prod_cons]
      split
      · rfl
      · exact mul_zero _
    · intro x _ hx
      rw [part_lift, ih hl]
      split
      next h =>
        rw [ite_eq_right, mul_zero]
        intro h'
        apply hx
        funext t
        by_cases he : t = i
        · subst t; exact (h' i hi).trans hmi.symm
        · exact (h t he).symm.trans (hm t he)
      next => exact zero_mul _
    · simp

theorem lift_thread (A : I → Blocks J Z ℂ) :
    run (fun i => lift i (A i)) = thread A := by
  refine part_ext fun j k => ?_
  rw [part_thread, run, part_partial A (Finset.nodup_toList _), ite_eq_left (by simp)]
  rfl

variable {A B : I → Blocks J Z ℂ} {a r D p : ℝ}

def loss (I : Type) [Fintype I] (a D : ℝ) : ℝ :=
  Fintype.card I * (a + D + 2)

theorem small (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) :
    MatSmall (loss I a D) (thread A) := by
  rw [← lift_thread, run]
  refine (MatSmall.list_prod (fun i _ => small_lift i (ha i))).mono ?_
  rw [Finset.length_toList, Finset.card_univ, loss]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem near (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D) (hd : 0 ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) (ha0 : 0 ≤ a) (hp : 0 ≤ p)
    (h : ∀ i, Near (r * Fintype.card (J × Z)) (-(p + loss I a D)) (flat (A i)) (flat (B i))) :
    Near ((Fintype.card I * r) * Fintype.card ((I → J) × Z)) (-p) (thread A) (thread B) := by
  rw [← lift_thread, ← lift_thread, run, run]
  have hc : 0 ≤ a + (p + loss I a D) := by unfold loss; positivity
  refine (Near.list_prod hc
    (fun i _ => (near_lift i (h i)).mono le_rfl (by linarith))
    (fun i _ => small_lift i (ha i))).mono ?_ ?_
  · rw [Finset.length_toList, Finset.card_univ, mul_assoc]
  · rw [Finset.length_toList, Finset.card_univ, loss]
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end Thread

open Real (exp)

variable {I B : Type} [Fintype B] [DecidableEq B]
    {K : IntermediateField ℚ ℂ} {A : AffRep I B} {L : LogData K I}
    {c : Config} {m : ℕ}

/-! ### Certification inequalities -/

def probePath (A : AffRep I B) (a : B) : GL B ℤ := path A (A.probe a)

def probeWind (A : AffRep I B) (v : Bool) (a : B) : I → ℤ :=
  if v then -A.probe a else A.probe a

def probeLog (A : AffRep I B) (L : LogData K I) (v : Bool) (a : B) (i : I) : ℂ :=
  periodShift (edge L.ell v i) (probeWind A v a i)

structure Den (L : LogData K I) (d : ℕ) : Prop where
  pos : 0 < d
  cleared {F : Type} [NormedField F] [IsUltrametricDist F] (σ : qbar →+* F) (v : Bool) (i : I) :
    Cleared (integers F) d (σ (alpha L v i))⁻¹

structure Fixed (A : AffRep I B) (L : LogData K I) (s : ℝ) : Prop where
  ell (v : Bool) (i : I) : ‖edge L.ell v i‖ ≤ s
  alphaBound (σ : qbar →+* ℂ) (v : Bool) (i : I) : ‖(σ (alpha L v i))⁻¹‖ ≤ exp s
  P (v : Bool) : GLBound s (A.gl tatePeriodUnit (vertex L.ell v))
  probe (a : B) : GLBound s (probePath A a)
  probeLog_le (v : Bool) (a : B) (i : I) : ‖probeLog A L v a i‖ ≤ s
  probeReads : ∃ U, MatSmall s U ∧ U * reads A.reader (probePath A) = 1
  frame (b : I → ℤ) : (∀ i, |(b i : ℝ)| ≤ exp (s^110)) → GLBound (s^200) (path A b)

/-- Parameters used in localization. -/
structure Cover where
  len : ℕ
  freq : ℕ
  prec : ℝ
  width : ℕ
  rank : ℝ

structure Cover.Valid (C : Cover) (I : Type) [Fintype I] (c : Config) (m : ℕ) : Prop where
  averaging : Nonempty (Fourier.Averager C.len C.freq (exp (-C.prec)))
  len : (C.len : ℝ) ≤ m
  width_pos : 0 < C.width
  width_le : (C.width : ℝ) ≤ exp ((c.s:ℝ)^110)
  level : C.width ≤ c.n
  rankLen : 4 * (C.len:ℝ) ≤ C.rank * m
  rankFreq : 12 * (C.freq:ℝ) ≤ C.rank * C.width
  rank : Fintype.card I * C.rank ≤ c.rankRatio

namespace Model

variable [Fintype I] [DecidableEq I]

section
variable (M : Model A L c m)

def slotCost (b : ℝ) : ℝ :=
  c.s + ((b + 3*M.t + (17+(c.s:ℝ))*m) + m)

def peelCost (b : ℝ) : ℝ :=
  (c.s:ℝ)*m + (b + 3*M.t + (17+(c.s:ℝ))*m)

structure Criteria [NeZero c.n] (C : Cover) (b : ℝ) : Prop where
  hm : 2 ≤ (m:ℝ)
  ht : 0 < M.t
  goodPrec : 0 ≤ c.goodPrec
  fixed : Fixed A L c.s
  den : Den L M.d
  cover : C.Valid I c m
  dim : Real.log (Fintype.card (Pos I c.n m × Joint B c)) ≤ m
  eval (i : I) : (flow A c i).evalCost ≤ exp m
  nonneg : 0 ≤ b
  factor : (M.factor:ℝ) ≤ exp b
  charge : Thread.loss I (M.slotCost b) m ≤ M.H
  goodCost : (c.s:ℝ) + (9*(c.s:ℝ)*m + 13*(m:ℝ)) + m +
    (c.goodPrec + Thread.loss I ((c.s:ℝ)*2+m) m) ≤ M.t
  localCost : (c.s:ℝ) + (c.s:ℝ)*2 + M.peelCost b + m +
    (c.stepPrec M.H + Thread.loss I (M.slotCost b) m) ≤ C.prec
  lower : c.goodPrec ≤ M.H
  upper : M.H ≤ exp ((c.s:ℝ)^40) * c.goodPrec

omit [Fintype I] in
theorem oneMove_ref (u : M.Param → ℂ) (v : Bool) (a : B) (i : I) :
    M.oneMove refHom u v a i =
      Kernel.actual (flow A c i) c.n m (edge L.ell v i) (M.Q u v a i) := by
  funext j k
  rw [oneMove, Kernel.actual_apply, ref_alpha, twist, map_mul, ref_beta]
  rfl

end

namespace Criteria

variable {M : Model A L c m} [NeZero c.n] {C : Cover} {b : ℝ} (h : M.Criteria C b)
include h

/-! ### Height -/

theorem small_slot (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u)
    (v : Bool) (a : B) (i : I) :
    MatSmall (M.slotCost b) (flat (M.oneMove σ u v a i)) := by
  intro j k
  rw [flat, of_apply, oneMove, Q]
  exact Kernel.small_block _ (by positivity : 0 ≤ (c.s:ℝ)) h.hm (h.eval i)
    (h.fixed.alphaBound σ v i) (by rw [← map_pow, twist_pow]) h.factor
    (fun _ => hu _) _ _ _ _

theorem arch (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) :
    MatSmall M.H (M.world.atPlace σ u v a) := by
  rw [M.atPlace]
  exact (Thread.small h.dim (h.small_slot σ hu v a)).mono h.charge

theorem H_nonneg : 0 ≤ M.H := h.goodPrec.trans h.lower

open Arith in
theorem valid : M.world.Valid where
  P_bound := h.fixed.P
  reader := A.read_mat _
  H_ge := h.lower
  height := by
    refine ⟨_, Emb.light_arch M.H, fun v => v.arch_nonneg h.H_nonneg, (Emb.mean_arch _).le,
      fun v u hu p a => ?_⟩
    unfold Emb.arch
    split
    next he =>
      rcases v with ⟨base,σ⟩
      change base = none at he
      subst base
      exact h.arch _ hu _ _
    next he =>
      have := completedAt.isUltrametricDist he
      exact M.integral _ hu _ _ (fun i => h.den.cleared ..)

/-! ### Good behavior -/

theorem exists_probeParam :
    ∃ u, ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i) :=
  M.exists_Q (M.factor_pos h.den.pos) _ (fun _ _ _ => natDegree_pref _ h.ht)

theorem near_probe {u : M.Param → ℂ}
    (hu : ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i)) (v : Bool) (a : B) :
    let w := probeWind A v a
    Near (c.moveRank B (Pos I c.n m)) (-c.goodPrec) (M.world.atPlace refHom u v a)
      (M.world.ideal v (path A w) (jump m c.n w)) := by
  dsimp only
  rw [M.ideal, M.atPlace]
  refine (Thread.near (r := 0) (a := (c.s:ℝ)*2 + m) h.dim (by positivity)
    (fun i => Kernel.small_path _ (h.fixed.probeLog_le v a i) (h.eval i))
    (by positivity) h.goodPrec ?_).symm.mono ?_ le_rfl
  · intro i
    rw [zero_mul, M.oneMove_ref, hu]
    exact (Kernel.good_path _ (h.fixed.ell v i) (h.fixed.probeLog_le v a i) h.hm (h.eval i)
      M.t).symm.mono le_rfl (by linarith [h.goodCost])
  · rw [mul_zero, zero_mul, Config.moveRank, Config.rankRatio]
    positivity

theorem good : M.world.Good := by
  obtain ⟨u,hu⟩ := h.exists_probeParam
  refine ⟨probePath A, fun a => jump m c.n (A.probe a), u, h.fixed.probe, h.fixed.probeReads,
    fun a j => M.path_handle _ j, h.near_probe hu false, fun a => ?_⟩
  rw [probePath, path_inv, jump_symm]
  exact h.near_probe hu true a

/-! ### Localization -/

open Kernel

theorem frame_bound (v : Bool) (j : Pos I c.n m) :
    GLBound c.frameBound (frame A (digit C.width) v j) := by
  apply h.fixed.frame
  intro i
  exact le_trans (by exact_mod_cast (abs_digit h.cover.width_pos _).le) h.cover.width_le

theorem local_slot {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) (i : I) :
    ∃ U, coherent (digit C.width) U ∧
      Near (C.rank * Fintype.card (Slot c.n m × Joint B c))
        (-(c.stepPrec M.H + Thread.loss I (M.slotCost b) m))
        (flat (M.oneMove refHom u v a i))
        (flat (localSlot (flow A c i) (edge L.ell v i) (digit C.width) U)) := by
  obtain ⟨w⟩ := h.cover.averaging
  have : NeZero C.width := ⟨h.cover.width_pos.ne'⟩
  rw [M.oneMove_ref]
  have he := h.fixed.ell v i
  refine localization (B := exp (M.peelCost b)) _ w _ _ h.cover.level h.cover.rankLen
    h.cover.rankFreq (fun x hx => ?_) ?_
  · unfold Q
    exact small_peeled he h.factor (fun _ => hu _) (hx.trans h.cover.len)
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.eval i) (by positivity)) (by positivity)).trans ?_
    simp only [← Real.exp_add, Real.exp_le_exp]
    linarith [h.localCost]

theorem localizes : M.world.Localizes := by
  intro u hu
  refine ⟨_, h.frame_bound, fun v a => ?_⟩
  choose U hU hnear using h.local_slot hu v a
  obtain ⟨V,hV,hf⟩ := M.frames v _ U hU
  refine ⟨V, hV, ?_⟩
  erw [hf, M.atPlace]
  refine (Thread.near h.dim (by positivity) (h.small_slot refHom hu v a) ?_ ?_
    hnear).mono (mul_le_mul_of_nonneg_right h.cover.rank (by positivity)) le_rfl
  · have := h.nonneg
    unfold slotCost
    positivity
  · exact mul_nonneg (Real.exp_pos _).le h.H_nonneg

theorem ready : Ready A L M.world where
  period := rfl
  height := h.upper
  valid := h.valid
  good := h.good
  localizes := h.localizes
  remarks := M.remarks

theorem worlds {N : Model A (LogData.zero K I) c m} {b' : ℝ}
    (h' : N.Criteria C b')
    (hpos : (Fintype.card (Pos I c.n m) : ℝ) ≤ exp c.ℓ)
    (hℓ : 0 ≤ c.ℓ)
    (ht : c.stepPrec M.H + 1 + M.t ≤ N.t) :
    HasWorlds A L c := by
  have : NeZero m := by
    have : 2 ≤ m := by exact_mod_cast h.hm
    exact ⟨by omega⟩
  refine ⟨Pos I c.n m, inferInstance, inferInstance, inferInstance, hpos,
    M.world, N.world, h.ready, h'.ready, ?_⟩
  refine M.splits N (t := ⌊c.stepPrec M.H⌋₊ + 1) (Nat.succ_pos _)
    h.ht h'.den.pos ?_ hℓ ?_
  · have hs : 0 ≤ c.stepPrec M.H := mul_nonneg (Real.exp_pos _).le h.H_nonneg
    exact_mod_cast (add_le_add (add_le_add (Nat.floor_le hs) le_rfl) le_rfl).trans ht
  · push_cast
    exact (Nat.lt_floor_add_one _).le

end Criteria
end Model

/-! ### Fixed estimates -/

open Arith Filter

variable (A L)

theorem exists_den [Finite I] : ∃ d, Den L d := by
  obtain ⟨d,hd,-,hd'⟩ := exists_nat_denom
    (Set.finite_range fun x : Bool × I => (alpha L x.1 x.2)⁻¹)
  refine ⟨d, hd, ?_⟩
  intro F _ _ σ v i
  have h := (hd' (v,i)).map σ.toIntAlgHom
  change IsIntegral ℤ (σ (d * (alpha L v i)⁻¹)) at h
  rw [map_mul, map_natCast, map_inv₀] at h
  exact abv_le_one_of_isIntegral (w := NormedField.toAbsoluteValue F)
    (fun x y => IsUltrametricDist.norm_add_le_max x y) h

theorem reads_det : (reads A.reader (probePath A)).det ≠ 0 := by
  let T : Matrix B B ℤ := .of fun a i => A.mat 1 (A.probe a) A.reader i
  change ((Int.castRingHom ℂ).mapMatrix T).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr A.probe_det

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
private theorem eventually_eval (p : MvPolynomial I ℤ) :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      ‖MvPolynomial.eval b p‖ ≤ exp (s^200) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖p‖,
    eventually_ge_atTop ((p.totalDegree:ℝ) + 1)] with s hs hp hd b hb
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hb' (i : I) : ‖b i‖ ≤ exp (s^110) := by simpa [Int.norm_eq_abs] using hb i
  calc
    _ ≤ ‖p‖ * exp (s^110) ^ p.totalDegree :=
      MvPolynomial.norm_eval_le_pow (Real.one_le_exp (by positivity)) hb' _
    _ ≤ exp (s^110) * exp (s^110) ^ p.totalDegree := by
      rw [← pow_one s] at hp
      gcongr
      exact hp.trans ((pow_le_pow_right₀ hs (by decide : 1 ≤ 110)).trans (by
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    _ ≤ exp (s^200) := by
      rw [mul_comm, ← pow_succ, ← Real.exp_nat_mul, Nat.cast_add_one, Real.exp_le_exp]
      refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hs (by decide)

theorem eventually_frame :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      GLBound (s^200) (path A b) := by
  have h : ∀ᶠ s : ℝ in atTop, ∀ (i j : B) (b : I → ℤ),
      (∀ k, |(b k : ℝ)| ≤ exp (s^110)) → ‖A.mat 1 b i j‖ ≤ exp (s^200) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_eval (A.mat 1 MvPolynomial.X i j)] with s hs b hb
    simpa [A.map_mat_apply] using hs b hb
  filter_upwards [h] with s hs b hb
  refine ⟨fun i j => hs i j b hb, fun i j => ?_⟩
  rw [path_inv]
  exact hs i j (-b) fun k => by simpa using hb k

theorem eventually_fixed [Finite I] : ∀ᶠ s : ℝ in atTop, Fixed A L s := by
  have he (a : ℝ) : ∀ᶠ s : ℝ in atTop, a ≤ exp s :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hg {F : Type} [CommRing F] [Norm F] (g : GL B F) :
      ∀ᶠ s : ℝ in atTop, GLBound s g := by
    unfold GLBound
    simp only [eventually_and, eventually_all]
    exact ⟨fun _ _ => he _, fun _ _ => he _⟩
  have hm : ∀ᶠ s : ℝ in atTop, MatSmall s (reads A.reader (probePath A))⁻¹ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => he _
  have hell : ∀ᶠ s : ℝ in atTop, ∀ v i, ‖edge L.ell v i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hl : ∀ᶠ s : ℝ in atTop, ∀ v a i, ‖probeLog A L v a i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_ge_atTop _
  have ha : ∀ᶠ s : ℝ in atTop, ∀ v i (σ : qbar →+* ℂ), ‖(σ (alpha L v i))⁻¹‖ ≤ exp s := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun i => ?_
    exact (eventually_ge_atTop _).mono fun s hs σ => by
      rw [← map_inv₀]
      exact (norm_map_le _ _).trans (Real.exp_le_exp.mpr hs)
  have hp : ∀ᶠ s : ℝ in atTop, ∀ v, GLBound s (A.gl tatePeriodUnit (vertex L.ell v)) :=
    eventually_all.mpr fun _ => hg _
  have ht : ∀ᶠ s : ℝ in atTop, ∀ a, GLBound s (probePath A a) :=
    eventually_all.mpr fun _ => hg _
  filter_upwards [hm, hell, hl, ha, hp, ht, eventually_frame A] with s hm hell hl ha hp ht hf
  exact ⟨hell, fun σ v i => ha v i σ, hp, ht, hl, ⟨_, hm,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (reads_det A))⟩, hf⟩

/-! ### Two costs -/

open Real (log)

theorem log_scale {n m t r d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {X : ℝ} (hx : 1 ≤ X) (hm : m ≤ t) (ht : 0 < t)
    (hxn : log n ≤ X) (hxd : log d ≤ X) (hxr : log r ≤ X) :
    log (Kernel.scale n m t r d) ≤ 99 * X * t := by
  have hx0 := zero_le_one.trans hx
  have h (j : ℕ) (hj : j ≤ t) : log (binDen n j r) ≤ 16 * X * t := by
    refine (binDen.log_le hn j r).trans ?_
    calc
      _ ≤ 2 * j * X + 7 * j * (X + X) := by gcongr
      _ = 16 * X * j := by ring
      _ ≤ _ := by gcongr
  have p := binDen.pos hn m r
  have q := binDen.pos hn t r
  unfold Kernel.scale
  push_cast
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat]
  have hm' : (m:ℝ) * log d ≤ t * X :=
    (mul_le_mul_of_nonneg_left hxd (by positivity)).trans (by gcongr)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  linarith [h m hm, h t le_rfl, show X ≤ X * t by exact le_mul_of_one_le_right hx0 ht']

theorem log_joint (B : Type) [Fintype B] [DecidableEq B] (c : Config) (hk : 0 < c.k) :
    log (Fintype.card (Joint B c)) ≤
      (3 * Fintype.card B) * (log (200 * Fintype.card B + 1) + log c.k) := by
  have hk' : 1 ≤ (c.k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ log (((c.D B:ℝ)+1)^Fintype.card (B ⊕ B ⊕ B)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast PolyAction.Mon.card_le (B ⊕ B ⊕ B) (c.D B)
    _ ≤ _ := by
      rw [Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      simp only [Config.D, Fintype.card_sum]
      push_cast
      rw [show (Fintype.card B:ℝ) + (_ + _) = 3 * Fintype.card B by ring]
      gcongr
      rw [add_mul, one_mul]
      gcongr

theorem evalCost_change [DecidableEq I] (i : I) (ℓ : ℝ) :
    (flow A {c with ℓ} i).evalCost = (flow A c i).evalCost := rfl

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

end
end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Proof
section

/-!
# Torus world theorem

This file completes the construction by allocating scales, with
generous slack in the exponential factors. The order is:

* fix the logarithm and representation background
* complexity `s` sufficiently large
* fix interpolation scale `k` and level `n`
* lower-order bit scale `ℓ` sufficiently large.

For fixed `s, k, n`, all bit budgets in the construction are linear
in `ℓ` (up to rounding); the register degree, level, and payload
are fixed when we invoke continuity of the evaluators. Linear growth
rather than merely polynomial growth matters e.g. when `ℓ` must include
variable coefficient heights.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Filter
open Real (exp log)

/-! ### Budgeting helpers -/

private theorem rateExists (c : Config) : ∃ r : ℝ, r = c.goodPrec := ⟨_, rfl⟩

def rate (c : Config) : ℝ := (rateExists c).choose

theorem rate_eq (c : Config) : rate c = c.goodPrec := (rateExists c).choose_spec

structure Ladder (c : Config) : Prop where
  hs : 1000 ≤ (c.s:ℝ)
  hg : 2 ≤ (rate c)

def root (s : ℕ) := Real.sqrt (Real.sqrt s)

def rung (s a : ℕ) := exp ((root s)^a)

namespace Ladder

variable {c : Config}

def E (_l : Ladder c) := rung c.s

variable (l : Ladder c)

theorem four (a : ℕ) : l.E (4*a) = exp ((c.s:ℝ)^a) := by
  rw [E, rung, pow_mul]
  have : (root c.s)^4 = (c.s:ℝ) := by
    rw [root, show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [this]

include l

theorem g_one : 1 ≤ (rate c) := one_le_two.trans l.hg
theorem g_pos : 0 < (rate c) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) l.hg

theorem exp_s : exp c.s = l.E 4 := by simpa using (l.four 1).symm

theorem big : 2 ≤ root c.s := by
  refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ((le_trans ?_ l.hs)))
  norm_num

theorem pos (i) : 0 < l.E i := Real.exp_pos _

theorem mono : Monotone l.E := fun _ _ hij =>
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (one_le_two.trans l.big) hij)

theorem two_le (i) : 2 ≤ l.E i := by
  refine le_trans ?_ (l.mono (Nat.zero_le i))
  simpa [E,rung,one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)

theorem one_le (i) : 1 ≤ l.E i := one_le_two.trans (l.two_le i)

theorem sq (i) : l.E i * l.E i ≤ l.E (i+1) := by
  simp only [E, rung, ← Real.exp_add, pow_succ, Real.exp_le_exp, ← mul_two]
  exact mul_le_mul_of_nonneg_left l.big (pow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans l.big) _)

variable {i j : ℕ} {x y : ℝ}

theorem prod : l.E i * l.E j ≤ l.E (max i j + 1) :=
  (mul_le_mul (l.mono (le_max_left i j)) (l.mono (le_max_right i j)) (l.pos j).le
    (l.pos _).le).trans (l.sq _)

theorem sum : l.E i + l.E j ≤ l.E (max i j + 1) := by
  refine (add_le_add (l.mono (le_max_left i j)) (l.mono (le_max_right i j))).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (l.two_le _) (l.pos _).le).trans (l.sq _)

structure Tiny (l : Ladder c) (i : ℕ) (x : ℝ) : Prop where
  nn : 0 ≤ x
  bound : x ≤ l.E i

structure Cost (l : Ladder c) (i : ℕ) (x : ℝ) : Prop where
  bound : x ≤ l.E i * (rate c)

theorem e (i) : l.Tiny i (l.E i) := ⟨(l.pos i).le, le_rfl⟩

theorem s : l.Tiny 4 c.s :=
  ⟨by positivity, ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans l.exp_s.le⟩

theorem ofSmall (hn : 0 ≤ x) (hx : x ≤ c.s) : l.Tiny 4 x := ⟨hn, hx.trans l.s.bound⟩

theorem const (x : ℝ) (hn : 0 ≤ x := by norm_num) (hx : x ≤ 1000 := by norm_num) :
    l.Tiny 4 x := l.ofSmall hn (hx.trans l.hs)

theorem eg (i) : l.Cost i (l.E i * (rate c)) := ⟨le_rfl⟩

theorem g : l.Cost 4 (rate c) := ⟨le_mul_of_one_le_left l.g_pos.le (l.one_le _)⟩

variable {l}

theorem Tiny.add (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x+y) :=
  ⟨add_nonneg a.nn b.nn, (add_le_add a.bound b.bound).trans l.sum⟩

theorem Tiny.mul (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x*y) :=
  ⟨mul_nonneg a.nn b.nn, (mul_le_mul a.bound b.bound b.nn (l.pos _).le).trans l.prod⟩

theorem Tiny.le (a : l.Tiny i x) (j) (h : i ≤ j) : x ≤ l.E j := a.bound.trans (l.mono h)

theorem Tiny.cost (a : l.Tiny i x) : l.Cost i x :=
  ⟨a.bound.trans (le_mul_of_one_le_right (l.pos _).le l.g_one)⟩

theorem Tiny.times (a : l.Tiny i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x*y) := by
  refine ⟨(mul_le_mul_of_nonneg_left b.bound a.nn).trans ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ l.g_pos.le
  exact (mul_le_mul_of_nonneg_right a.bound (l.pos _).le).trans l.prod

theorem Cost.add (a : l.Cost i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x+y) := by
  refine ⟨(add_le_add a.bound b.bound).trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right l.sum l.g_pos.le

theorem Cost.up (a : l.Cost i x) (j) (h : i ≤ j) : l.Cost j x :=
  ⟨a.bound.trans (mul_le_mul_of_nonneg_right (l.mono h) l.g_pos.le)⟩

theorem Cost.le (a : l.Cost i x) (j) (h : i ≤ j) : x ≤ l.E j * (rate c) :=
  (a.up j h).bound

theorem Cost.ceil (a : l.Cost i x) (hx : 0 ≤ x) : l.Cost (i+1) (⌈x⌉₊:ℝ) := by
  have h : l.Cost i 1 := (show l.Tiny i 1 from ⟨zero_le_one, l.one_le _⟩).cost
  exact ⟨(Nat.ceil_lt_add_one hx).le.trans ((a.add h).le _ (by omega))⟩

variable (l)

def m (_l : Ladder c) : ℕ := ⌈(rate c)⌉₊

def t (i : ℕ) : ℕ := ⌈l.E i * (rate c)⌉₊

theorem m_cost : l.Cost 5 l.m := l.g.ceil l.g_pos.le
theorem t_cost (i) : l.Cost (i+1) (l.t i) :=
  (l.eg i).ceil (mul_nonneg (l.pos i).le l.g_pos.le)
theorem le_t (i) : l.E i * (rate c) ≤ l.t i := Nat.le_ceil _
theorem t_pos (i) : 0 < l.t i := Nat.ceil_pos.mpr (mul_pos (l.pos _) l.g_pos)
theorem le_m : (rate c) ≤ l.m := Nat.le_ceil _
theorem m_ge : 2 ≤ (l.m:ℝ) := l.hg.trans l.le_m

end Ladder

/-! ### Cover -/

structure Average (d L₀ : ℕ) : Prop where
  ok (L n : ℕ) : L₀ ≤ L → L ≤ n →
    Nonempty (Fourier.Averager L (d*n/L) (Real.exp (-(n:ℝ)/2)))

namespace Ladder
variable {c : Config} (l : Ladder c)

def N := l.t 180
def len := ⌈(rate c) / l.E 240⌉₊

def cover (d : ℕ) : Cover where
  len := l.len
  freq := d*l.N/l.len
  prec := (l.N:ℝ)/2
  width := ⌈l.E 400⌉₊
  rank := (l.E 220)⁻¹

theorem ceil_two {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  rw [two_mul]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (add_le_add le_rfl h)

theorem len_le : (l.len:ℝ) ≤ l.m :=
  Nat.cast_le.mpr (Nat.ceil_mono (div_le_self l.g_pos.le (l.one_le _)))

theorem freq_le (d : ℕ) :
    ((l.cover d).freq:ℝ) ≤ d * l.E 181 * l.E 240 := by
  let f := (l.cover d).freq
  have h : (f:ℝ) * l.len ≤ d*l.N := by exact_mod_cast Nat.div_mul_le_self (d*l.N) l.len
  have g : (f:ℝ) * ((rate c) / l.E 240) ≤ d * (l.E 181 * (rate c)) :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg f)).trans
      (h.trans (mul_le_mul_of_nonneg_left (l.t_cost 180).bound (Nat.cast_nonneg d)))
  rw [← mul_div_assoc, div_le_iff₀ (l.pos _), ← mul_assoc,
    mul_right_comm (d * l.E 181) (rate c)] at g
  exact le_of_mul_le_mul_right g l.g_pos

theorem cover_valid (I : Type) [Fintype I] {d L₀ : ℕ} (ha : Average d L₀)
    (hI : l.Tiny 4 (Fintype.card I)) (hd : (d:ℝ) ≤ c.s)
    (hn : l.E 1000 ≤ c.n)
    (hL : (L₀ + 1:ℝ) * l.E 240 ≤ (rate c)) :
    (l.cover d).Valid I c l.m := by
  have hl : (L₀ + 1:ℝ) ≤ (rate c) / l.E 240 := (le_div_iff₀ (l.pos _)).mpr hL
  have w : ((l.cover d).width:ℝ) ≤ l.E 440 :=
    (ceil_two (l.one_le 400)).trans (((l.const 2).mul (l.e 400)).le _ (by decide))
  refine ⟨?_, l.len_le, Nat.ceil_pos.mpr (l.pos _), w.trans (l.four 110).le,
    Nat.cast_le.mp (w.trans ((l.mono (by decide : 440 ≤ 1000)).trans hn)), ?_, ?_, ?_⟩
  · have h₀ : L₀ ≤ l.len := Nat.cast_le.mp
      ((le_add_of_nonneg_right zero_le_one).trans (hl.trans (Nat.le_ceil _)))
    have hN : l.len ≤ l.N :=
      Nat.cast_le.mp (l.len_le.trans ((l.m_cost.le 180 (by decide)).trans (l.le_t _)))
    simpa [cover, neg_div] using ha.ok _ _ h₀ hN
  · have h := ceil_two ((le_add_of_nonneg_left (Nat.cast_nonneg L₀)).trans hl)
    apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    calc
      _ ≤ l.E 220 * (4 * (2 * ((rate c) / l.E 240))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (l.pos _).le
      _ = l.E 220 * 8 * ((rate c) / l.E 240) := by ring
      _ ≤ l.E 240 * ((rate c) / l.E 240) :=
        mul_le_mul_of_nonneg_right (((l.e 220).mul (l.const 8)).le _ (by decide))
          (div_nonneg l.g_pos.le (l.pos _).le)
      _ ≤ _ := by rw [mul_div_cancel₀ _ (l.pos 240).ne']; exact l.le_m
  · apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l.freq_le d) (by norm_num : (0:ℝ) ≤ 12)) (l.pos 220).le
    have t := ((l.ofSmall (Nat.cast_nonneg _) hd).mul (l.e 181)).mul (l.e 240)
    exact h.trans ((((l.e 220).mul ((l.const 12).mul t)).le 400 (by decide)).trans (Nat.le_ceil _))
  · apply (mul_inv_le_iff₀ (l.pos 220)).mpr
    rw [Config.rankRatio, Real.exp_neg, ← l.four, le_inv_mul_iff₀ (l.pos _)]
    exact ((l.e 200).mul hI).le _ (by decide)

end Ladder

/-! ### Budget allocation -/

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {c : Config} {K : IntermediateField ℚ ℂ} (A : AffRep I B) (L : LogData K I)

namespace Ladder

variable (l : Ladder c)

/-- Common inputs to certify the two models (original, split). -/
structure Inputs [NeZero c.n] (l : Ladder c) (C : Cover) : Prop where
  valid : c.Valid B
  hI : l.Tiny 4 (Fintype.card I)
  cover : C.Valid I c l.m
  prec : l.E 160 * (rate c) ≤ C.prec
  hn : log c.n ≤ exp c.s
  hk : log c.k ≤ exp c.s
  dim : log (Fintype.card (Pos I c.n l.m × Joint B c)) ≤ l.m
  eval (i : I) : (flow A c i).evalCost ≤ exp l.m

theorem cover_prec (d : ℕ) : l.E 160 * (rate c) ≤ (l.cover d).prec := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_comm _ 2]
  exact (((l.const 2).times (l.eg 160)).le 180 (by decide)).trans (l.le_t 180)

def H (i : ℕ) := l.E (i+24) * (rate c)

def model (l : Ladder c) (d i : ℕ) : Model A L c l.m := ⟨l.t i, d, l.H i⟩

def b (i : ℕ) := 99 * l.E 16 * l.t i

theorem b_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+3) (l.b i) :=
  (((l.const 99).mul (l.e 16)).times (l.t_cost i)).up _ (by omega)

theorem step_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+25) (c.stepPrec (l.H i)) := by
  rw [Config.stepPrec, ← l.four]
  exact ((l.e 40).times (l.eg (i+24))).up _ (by omega)

theorem step_le :
    c.stepPrec (l.H 32) + 1 + l.t 32 ≤ l.t 80 :=
  let h := ((l.step_cost (le_refl 32)).add (l.const 1).cost).add (l.t_cost 32)
  (h.le 80 (by decide)).trans (l.le_t _)

omit [DecidableEq I] in
theorem loss {i : ℕ} {x : ℝ} (hx : l.Cost i x) (hi : 5 ≤ i) (hI : l.Tiny 4 (Fintype.card I)) :
    l.Cost (i+3) (Thread.loss I x l.m) :=
  (hI.times ((hx.add l.m_cost).add (l.const 2).cost)).up _ (by omega)

variable {A L l} [NeZero c.n] {C : Cover}

omit [DecidableEq B] [NeZero c.n] in
theorem k_pos (v : c.Valid B) : 0 < c.k :=
  Nat.cast_pos.mp ((Real.exp_pos _).trans_le v.k_ge)

theorem Inputs.log_joint_le (e : l.Inputs A C) :
    log (Fintype.card (Joint B c)) ≤ l.E 16 := by
  have hB := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr e.valid.b_le)
  have a := ((l.const 200).mul hB).add (l.const 1)
  refine (log_joint B c (k_pos e.valid)).trans ?_
  have hk := e.hk.trans l.exp_s.le
  refine (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_self (by positivity)) hk)
    (by positivity)).trans ?_
  exact (((l.const 3).mul hB).mul (a.add (l.e 4))).le _ (by decide)

theorem Inputs.certify (e : l.Inputs A C) (hf : Fixed A L c.s)
    {d : ℕ} (hd : Den L d) (hs : (d:ℝ) ≤ c.s) (i : ℕ) (hi : 32 ≤ i) (hi' : i ≤ 80) :
    (l.model A L d i).Criteria C (l.b i) := by
  let M := l.model A L d i
  have mid := ((l.b_cost hi).add ((l.const 3).times (l.t_cost i))).add
    (((l.const 17).add l.s).times l.m_cost)
  have slot : l.Cost (i+12) (M.slotCost (l.b i)) :=
    (l.s.cost.add (mid.add l.m_cost)).up _ (by omega)
  have peel : l.Cost (i+12) (M.peelCost (l.b i)) :=
    ((l.s.times l.m_cost).add mid).up _ (by omega)
  have charge := l.loss slot (by omega) e.hI
  refine ⟨l.m_ge, l.t_pos _, (by rw [← rate_eq]; exact l.g_pos.le), hf, hd, e.cover, e.dim, e.eval, ?_, ?_,
    charge.le (i+24) (by omega), ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (l.pos _).le) (Nat.cast_nonneg _)

  · rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr (M.factor_pos hd.pos))]
    have ht := (l.m_cost.le i (by omega)).trans (l.le_t i)
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.pos
    exact log_scale (NeZero.pos c.n) hd.pos (l.one_le 16) (Nat.cast_le.mp ht) (l.t_pos i)
      ((e.hn.trans l.exp_s.le).trans (l.mono (by decide)))
      ((Real.log_le_self hd0.le).trans (hs.trans (l.s.le _ (by decide)))) e.log_joint_le
  · have u := (((l.const 9).mul l.s).times l.m_cost).add ((l.const 13).times l.m_cost)
    have v := l.loss ((l.s.mul (l.const 2)).cost.add l.m_cost) (by decide) e.hI
    have g := ((l.s.cost.add u).add l.m_cost).add (l.g.add v)
    rw [← rate_eq]
    exact (g.le i (by omega)).trans (l.le_t i)
  · have u := ((l.s.add (l.s.mul (l.const 2))).cost.add peel).add l.m_cost
    exact ((u.add ((l.step_cost hi).add charge)).le 160 (by omega)).trans e.prec
  · rw [← rate_eq]
    exact l.g.le (i+24) (by omega)
  · rw [← rate_eq, ← l.four]
    exact (l.eg (i+24)).le 160 (by omega)

end Ladder

/-! ### Early and late choices -/

structure Early (A : AffRep I B) (L : LogData K I) (s d : ℕ) : Prop where
  fixed : Fixed A L s
  den : Den L d
  small : (d:ℝ) ≤ s

omit [DecidableEq I] in
theorem eventually_early :
    ∀ᶠ s : ℕ in atTop, ∃ d, Early A L s d := by
  obtain ⟨d,hd⟩ := exists_den L
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_fixed A L),
    eventually_ge_atTop d] with s hf hs
  exact ⟨d, hf, hd, Nat.cast_le.mpr hs⟩

/-- Majorant for position × payload dimension. -/
def sizeConst (I B : Type) [Fintype I] [Fintype B] [DecidableEq B] (c : Config) : ℝ :=
  ((c.n:ℝ) * (2 * (c.k:ℝ)^1000))^(Fintype.card I) * Fintype.card (Joint B c)

structure Late (A : AffRep I B) (c : Config) : Prop where
  size : sizeConst I B c * c.ℓ ^ Fintype.card I ≤ exp c.ℓ
  eval (i : I) : (flow A c i).evalCost ≤ exp c.ℓ

open Topology

theorem eventually_poly (a : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, a * x ^ n ≤ exp x := by
  have h : Tendsto (fun x : ℝ => a * (x ^ n * exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul a
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with x hx
  change a * (x ^ n * exp (-x)) ≤ 1 at hx
  rwa [← mul_assoc, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hx

theorem eventually_late (s k n : ℕ) :
    ∀ᶠ ℓ : ℝ in atTop, Late A {s, k, n, ℓ} := by
  let c : Config := {s, k, n, ℓ := 0}
  have h : ∀ᶠ ℓ : ℝ in atTop, ∀ i, (flow A c i).evalCost ≤ exp ℓ :=
    eventually_all.mpr fun _ => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h, eventually_poly (sizeConst I B c) (Fintype.card I)] with ℓ he hs
  refine ⟨hs, ?_⟩
  intro i
  exact (evalCost_change A (c := c) i ℓ).le.trans (he i)

variable {A L}

theorem Late.size_le [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m × Joint B c):ℝ) ≤ exp c.ℓ := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  have hm : (l.m:ℝ) ≤ 2 * c.goodPrec := by rw [← rate_eq]; exact Ladder.ceil_two l.g_one
  calc
    _ ≤ ((c.n:ℝ) * (2 * c.goodPrec))^Fintype.card I * Fintype.card (Joint B c) := by gcongr
    _ = sizeConst I B c * c.ℓ ^ Fintype.card I := by
      rw [Config.goodPrec, sizeConst, ← mul_assoc 2, ← mul_assoc (c.n:ℝ), mul_pow _ c.ℓ,
        mul_right_comm]
    _ ≤ _ := e.size

theorem Late.position [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m):ℝ) ≤ exp c.ℓ := by
  refine le_trans ?_ (e.size_le l)
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Fintype.card_pos)

theorem Late.dim [NeZero c.n] (e : Late A c) (l : Ladder c) (hm : c.ℓ ≤ l.m) :
    log (Fintype.card (Pos I c.n l.m × Joint B c)) ≤ l.m := by
  have : NeZero l.m := ⟨(Nat.ceil_pos.mpr l.g_pos).ne'⟩
  exact le_trans ((Real.log_le_iff_le_exp (by positivity)).mpr (e.size_le l)) hm

theorem build (v : c.Valid B) (hn : log c.n ≤ exp c.s) (hk : log c.k ≤ exp c.s)
    {d L₀ d₁ d₂ : ℕ} (ha : Average d L₀)
    (e₁ : Early A L c.s d₁) (e₂ : Early A (LogData.zero K I) c.s d₂)
    (hs : 1000 ≤ c.s) (hi : Fintype.card I ≤ c.s) (hd : d ≤ c.s)
    (late : Late A c) (hl : 2 ≤ c.ℓ)
    (hl' : (L₀ + 1:ℝ) * rung c.s 240 ≤ c.ℓ) :
    HasWorlds A L c := by
  have hl0 : 0 ≤ c.ℓ := (by norm_num : (0:ℝ) ≤ 2).trans hl
  have hg : c.ℓ ≤ c.goodPrec :=
    le_mul_of_one_le_left hl0 (one_le_pow₀ (by exact_mod_cast Ladder.k_pos v))
  rw [← rate_eq] at hg
  let l : Ladder c := ⟨by exact_mod_cast hs, hl.trans hg⟩
  have hn' : l.E 1000 ≤ c.n := (l.four 250).le.trans v.n_ge
  have : NeZero c.n := ⟨(Nat.cast_pos.mp ((l.pos _).trans_le hn')).ne'⟩
  have hI := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr hi)
  have hm : c.ℓ ≤ l.m := hg.trans l.le_m
  have inp : l.Inputs A (l.cover d) :=
    ⟨v, hI, l.cover_valid I ha hI (Nat.cast_le.mpr hd) hn' (hl'.trans hg), l.cover_prec _,
      hn, hk, late.dim l hm, fun i => (late.eval i).trans (Real.exp_le_exp.mpr hm)⟩

  have src := inp.certify e₁.fixed e₁.den e₁.small 32 le_rfl (by decide)
  have tgt := inp.certify e₂.fixed e₂.den e₂.small 80 (by decide) le_rfl
  exact src.worlds tgt (late.position l) hl0 l.step_le

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Filter

theorem Spec.assemblyStep : Spec := by
  intro K I B _ _ _ A L
  classical
  obtain ⟨d,L₀,ha⟩ := Fourier.averaging
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_early A L, eventually_early A (LogData.zero K I),
    eventually_ge_atTop 1000, eventually_ge_atTop (Fintype.card I), eventually_ge_atTop d]
    with s e e' hs hi hd k n hn hk
  obtain ⟨_,e⟩ := e
  obtain ⟨_,e'⟩ := e'
  filter_upwards [eventually_late A s k n, eventually_ge_atTop 2,
    eventually_ge_atTop ((L₀ + 1:ℝ) * rung s 240)] with ℓ late hl hl' c v
  exact build v hn hk ⟨ha⟩ e e' hs hi hd late hl hl'

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

end
end
