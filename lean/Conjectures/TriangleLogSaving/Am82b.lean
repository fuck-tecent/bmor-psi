import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Finset.Functor

/-
Write H = sqrt K, R = sqrt H and d = K - n. A change of weight by 1 + p/K
costs O(1/K) per pair, and permits an exact integration of each nondiagonal
phase. Removing integral endpoint shifts of 2d gives an oscillatory average
whose coefficient differs from (i + j)/(2K) by O(1/K), by a logarithmic mean
estimate. Its separable leading part is controlled by summation by parts:
a monotone phase slope has one resonance, with at most O(R) terms in its
critical arc and O(R) cancellation on both exterior arcs. The denominator
is at least 1/H. All constants are absolute; finitely many small K are
absorbed into a finite sum.

The block in the statement is a finite set of real numbers.
The lemmas realTop_eq and realEnergy_eq verify its exact identification
with the same sum indexed by natural numbers via the injective cast.
-/

noncomputable section
namespace TipMean
open Real Finset
open scoped ComplexConjugate

def wave (t : ℝ) := Complex.exp (↑(2*π*t) * Complex.I)
lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  unfold wave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_sub (a b : ℝ) : wave (a-b) = wave a * conj (wave b) := by
  unfold wave
  rw [mul_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add]
  simp [← Complex.exp_conj,map_ofNat]

lemma wave_nat (n : ℕ) : wave n = 1 := by
  unfold wave
  rw [show ↑(2*π*(n:ℝ)) * Complex.I = (n:ℂ) * (2*π*Complex.I) by push_cast; ring,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

lemma wave_zero : wave 0 = 1 := by simpa using wave_nat 0

lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_cts : Continuous wave := by unfold wave; fun_prop

def cotan (x : ℝ) := cos (π*x) / sin (π*x)
def scale (x : ℝ) : ℂ := 1/2 + (cotan x:ℂ) * Complex.I / 2

lemma sin_low {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    2/R ≤ sin (π*x) := by
  have aux (z : ℝ) (hz : 1/R ≤ z) (hl : z ≤ 1/2) : 2/R ≤ sin (π*z) := by
    have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
    have ht := Real.mul_le_sin (show 0 ≤ π*z by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left hl pi_pos.le])
    rw [show (2:ℝ) / π * (π*z) = 2*z by field_simp] at ht
    rw [show (2:ℝ)/R = 2*(1/R) by ring]
    linarith
  rcases le_total x (1/2) with h|h
  · exact aux x hx h
  · have h' := aux (1-x) (by linarith) (by linarith)
    rwa [mul_sub,mul_one,Real.sin_pi_sub] at h'

lemma cotan_bound {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    |cotan x| ≤ R := by
  have hs := sin_low hR hx hy
  have hp : 0 < sin (π*x) := lt_of_lt_of_le (by positivity) hs
  rw [cotan,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [div_le_iff₀ hR] at hs
  linarith [abs_cos_le_one (π*x)]

lemma cotan_down {R x y : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (h : x ≤ y) (hy : y ≤ 1-1/R) :
    cotan y ≤ cotan x := by
  have h0 : 0 < 2/R := by positivity
  rw [cotan,cotan,div_le_div_iff₀ (h0.trans_le (sin_low hR (hx.trans h) hy))
    (h0.trans_le (sin_low hR hx (h.trans hy)))]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy1 : y ≤ 1 := by linarith [show 0 < 1/R by positivity]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ π*y-π*x from sub_nonneg.mpr (mul_le_mul_of_nonneg_left h pi_pos.le))
    (by nlinarith only [mul_le_mul_of_nonneg_left hy1 pi_pos.le,mul_nonneg pi_pos.le hx0.le])
  rw [Real.sin_sub] at hs
  linarith

lemma scale_id {x : ℝ} (hx : sin (π*x) ≠ 0) : scale x * (1-wave x) = 1 := by
  have hc : (sin (π*x) : ℂ)^2 + (cos (π*x) : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π*x)
  have hs : (sin (π*x) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [scale,cotan,Complex.ofReal_div,wave,Complex.exp_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,show 2*π*x = 2*(π*x) by ring,Real.sin_two_mul,Real.cos_two_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  field_simp
  linear_combination (2*(cos (π*x):ℂ)*Complex.I) * (-hc) -
    2 * (cos (π*x):ℂ)^2 * (sin (π*x):ℂ) * Complex.I_sq

lemma scale_bound {R x : ℝ} (hR : 1 ≤ R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    ‖scale x‖ ≤ R := by
  have hb := cotan_bound (by linarith : 0 < R) hx hy
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_one,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith

lemma scale_change {x y : ℝ} (h : cotan y ≤ cotan x) :
    ‖scale y - scale x‖ = (cotan x - cotan y)/2 := by
  rw [show scale y - scale x = -((↑(cotan x - cotan y):ℂ)*Complex.I/2) by
    unfold scale; push_cast; ring, norm_neg,norm_div,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
  norm_num

lemma step_sum (a b : ℕ) (h : a < b) (u v : ℕ → ℂ) :
    ∑ i ∈ Ico a b, u i * (v i - v (i+1)) =
      u a*v a - u (b-1)*v b + ∑ i ∈ Ico a (b-1), (u (i+1)-u i)*v (i+1) := by
  have hab : a ≤ b-1 := by omega
  have hm := sum_Ico_sub (fun i => u i * v i) hab
  have he (i : ℕ) : u i * (v i - v (i+1)) =
      (u (i+1)-u i)*v (i+1) - (u (i+1)*v (i+1) - u i*v i) := by ring
  have hp := sum_Ico_succ_top hab (fun i => u i*(v i - v (i+1)))
  rw [show b-1+1=b by omega] at hp
  rw [hp,sum_congr rfl (fun i _ => he i),sum_sub_distrib,hm]
  ring

lemma arc_sum {a b : ℕ} (hab : a ≤ b) {R : ℝ} (hR : 1 ≤ R) (y : ℕ → ℂ) (v : ℕ → ℝ)
    (hn : ∀ d, ‖y d‖ = 1)
    (hv : ∀ i ∈ Ico a b, 1/R ≤ v i ∧ v i ≤ 1-1/R ∧ y (i+1) = y i * wave (v i))
    (hm : ∀ i ∈ Ico a (b-1), v i ≤ v (i+1)) : ‖∑ i ∈ Ico a b, y i‖ ≤ 3*R := by
  rcases hab.eq_or_lt with hab|hab
  · rw [hab,Ico_self,sum_empty,norm_zero]; linarith
  have ha := hv a (mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hb := hv (b-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have hr : 0 < R := by linarith
  have he : (∑ i ∈ Ico a b, y i) =
      ∑ i ∈ Ico a b, scale (v i)*(y i - y (i+1)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hv i hi
    have hs := scale_id (x := v i) (ne_of_gt (lt_of_lt_of_le (by positivity) (sin_low hr h1 h2)))
    rw [h3,← mul_one_sub,mul_left_comm,hs,mul_one]
  rw [he,step_sum a b hab (fun i => scale (v i)) y]
  apply (norm_add_le _ _).trans
  have hA := scale_bound hR ha.1 ha.2.1
  have hB := scale_bound hR hb.1 hb.2.1
  have hE := norm_sub_le (scale (v a)*y a) (scale (v (b-1))*y b)
  rw [norm_mul,norm_mul,hn,hn,mul_one,mul_one] at hE
  have hF : ‖∑ i ∈ Ico a (b-1), (scale (v (i+1))-scale (v i))*y (i+1)‖ ≤ R := by
    apply (norm_sum_le _ _).trans
    have hchange : ∀ i ∈ Ico a (b-1), ‖(scale (v (i+1))-scale (v i))*y (i+1)‖ =
        (cotan (v i) - cotan (v (i+1)))/2 := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      rw [norm_mul, hn, mul_one, scale_change (cotan_down hr
        (hv i (mem_Ico.mpr ⟨hl,by omega⟩)).1 (hm i hi)
        (hv (i+1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2.1)]
    rw [sum_congr rfl hchange, ← sum_div,
      show (∑ i ∈ Ico a (b-1), (cotan (v i)-cotan (v (i+1)))) =
        cotan (v a)-cotan (v (b-1)) by
        have hh := sum_Ico_sub (fun i => cotan (v i)) (show a ≤ b-1 by omega)
        rw [sum_sub_distrib] at hh ⊢; linarith]
    linarith [(abs_le.mp (cotan_bound hr ha.1 ha.2.1)).2,
      (abs_le.mp (cotan_bound hr hb.1 hb.2.1)).1]
  linarith only [hE,hA,hB,hF]

end TipMean
end

noncomputable section
namespace TipMean
open Finset

lemma stop_at (m : ℕ) (P : ℕ → Prop) :
    ∃ a ≤ m, (a < m → P a) ∧ ∀ i < a, ¬ P i := by
  classical
  have hex : ∃ i, m ≤ i ∨ P i := ⟨m, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), ?_, ?_⟩
  · intro h
    exact (Nat.find_spec hex).resolve_left (not_le.mpr h)
  · intro i hi hp
    exact Nat.find_min hex hi (Or.inr hp)

structure Peaks (y : ℕ → ℂ) (v : ℕ → ℝ) (R : ℝ) (N : ℕ) : Prop where
  large : 8 ≤ R
  unit : ∀ d, ‖y d‖ = 1
  turn : ∀ d, y (d+1) = y d * wave (v d)
  border : ∀ d < N, 1/2 ≤ v d ∧ v d ≤ 7/4
  mono : ∀ i j, i ≤ j → j < N → v i ≤ v j
  narrow : ∀ i j, i ≤ j → j < N → 1 - 1/R ≤ v i → v j ≤ 1 + 1/R →
    (j:ℝ) - i ≤ 8*R + 1

variable {y : ℕ → ℂ} {v : ℕ → ℝ} {R : ℝ} {N : ℕ}

lemma Peaks.initial_bound (h : Peaks y v R N) {m : ℕ} (hm : m ≤ N) :
    ‖∑ i ∈ range m, y i‖ ≤ 15*R := by
  have hR := h.large
  have hr : 0 < R := by linarith
  have hδ : 1/R ≤ 1/4 := by rw [div_le_iff₀ hr]; linarith
  have hp : 0 < 1/R := by positivity
  obtain ⟨a,ha,hlo,hleft⟩ := stop_at m (fun i => 1-1/R ≤ v i)
  obtain ⟨b,hb,hhi,hright⟩ := stop_at m (fun i => 1+1/R ≤ v i)
  have hab : a ≤ b := by
    by_contra! hbad
    have hk := hhi (hbad.trans_le ha)
    exact hleft b hbad (by linarith)
  have hA : ‖∑ i ∈ range a, y i‖ ≤ 3*R := by
    rw [range_eq_Ico]
    apply arc_sum (Nat.zero_le a) (by linarith) y v h.unit
    · intro i hi
      have hi' := (mem_Ico.mp hi).2
      have hl := (h.border i (by omega)).1
      exact ⟨by linarith,le_of_not_ge (hleft i hi'),h.turn i⟩
    · intro i hi
      have hi' := (mem_Ico.mp hi).2
      exact h.mono i (i+1) (by omega) (by omega)
  have hB : ‖∑ i ∈ Ico b m, y i‖ ≤ 3*R := by
    apply arc_sum hb (by linarith) y (fun i => v i - 1) h.unit
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      have hu := (h.border i (by omega)).2
      have hl := (hhi (h1.trans_lt h2)).trans (h.mono b i h1 (by omega))
      refine ⟨by linarith,by linarith,?_⟩
      rw [h.turn]
      have hn : wave 1 = 1 := by simpa using wave_nat 1
      rw [wave_sub,hn,map_one,mul_one]
    · intro i hi
      have hi' := (mem_Ico.mp hi).2
      exact sub_le_sub (h.mono i (i+1) (by omega) (by omega)) le_rfl
  have hM : ‖∑ i ∈ Ico a b, y i‖ ≤ 9*R := by
    apply (norm_sum_le _ _).trans
    simp only [h.unit,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub hab]
    rcases hab.eq_or_lt with h1|h1
    · rw [h1]; linarith
    have hd := h.narrow a (b-1) (by omega) (by omega) (hlo (by omega))
      (le_of_not_ge (hright (b-1) (by omega)))
    rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hd
    linarith
  rw [← sum_range_add_sum_Ico y hb,← sum_range_add_sum_Ico y hab]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hA hM)) hB).trans (by linarith))

lemma Peaks.weighted (h : Peaks y v R N) (hN : 0 < N)
    (w : ℕ → ℝ) (T : ℝ) (hb : ∀ i < N, 0 ≤ w i ∧ w i ≤ T)
    (hm : ∀ i j, i ≤ j → j < N → w i ≤ w j) :
    ‖∑ i ∈ range N, (w i:ℂ)*y i‖ ≤ 30*R*T := by
  have hr := h.large
  have hW := hb (N-1) (by omega)
  have hW0 := hb 0 hN
  have hh := sum_range_by_parts (fun i => (w i:ℂ)) y N
  simp only [smul_eq_mul] at hh
  rw [hh]
  apply (norm_sub_le _ _).trans
  have hA : ‖(w (N-1):ℂ) * ∑ i ∈ range N, y i‖ ≤ T*(15*R) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW.1]
    exact mul_le_mul hW.2 (h.initial_bound le_rfl) (norm_nonneg _) (hW.1.trans hW.2)
  have hB : ‖∑ i ∈ range (N-1), ((w (i+1):ℂ)-w i) * ∑ j ∈ range (i+1), y j‖ ≤
      T*(15*R) := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ i ∈ range (N-1), (w (i+1)-w i)*(15*R))
    · apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hw := sub_nonneg.mpr (hm i (i+1) (by omega) (by omega))
      rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (h.initial_bound (by omega)) hw
    · rw [← sum_mul,sum_range_sub]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith only [hA,hB]

end TipMean
end

noncomputable section
namespace TipMean
open Finset Real

def width (K : ℕ) := ⌈Real.sqrt K⌉₊
def lg (K d : ℕ) : ℝ := log K - log ((K:ℝ)-d)
def resid (K d : ℕ) : ℝ := (2*(K:ℝ)+1)*lg K d - 2*d
def rot (K : ℕ) (s : ℝ) (d : ℕ) := (K:ℝ)^2*lg K d + s*resid K d
def seq (K : ℕ) (s : ℝ) (d : ℕ) := wave (rot K s d)
def turn (K : ℕ) (s : ℝ) (d : ℕ) := rot K s (d+1)-rot K s d-((K:ℝ)+d)
def path (K : ℕ) (s x : ℝ) :=
  ((K:ℝ)^2 + s*(2*(K:ℝ)+1)) * (log K - log ((K:ℝ)-x)) -
  ((K:ℝ)+2*s)*x - x*(x-1)/2
def slope (K : ℕ) (s x : ℝ) := 1/2 + (x^2+s*(1+2*x))/((K:ℝ)-x)

structure Big (K : ℕ) (H R : ℝ) : Prop where
  h : 64 ≤ H
  r : 8 ≤ R
  k : H^2 = (K:ℝ)
  t : R^2 = H

variable {K d i j : ℕ} {H R s x y : ℝ}

lemma big_of (K : ℕ) (hk : 4096 ≤ K) : Big K (√K) (√(√K)) := by
  have hk' : (4096:ℝ) ≤ K := by exact_mod_cast hk
  have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K)
  have hr := Real.sq_sqrt (Real.sqrt_nonneg (K:ℝ))
  have he : 64 ≤ √(K:ℝ) := by nlinarith [Real.sqrt_nonneg (K:ℝ)]
  exact ⟨he,by nlinarith [Real.sqrt_nonneg (√(K:ℝ))],hh,hr⟩

lemma Big.hp (h : Big K H R) : 0 < H := by linarith [h.h]
lemma Big.rp (h : Big K H R) : 0 < R := by linarith [h.r]
lemma Big.kp (h : Big K H R) : 0 < (K:ℝ) := by rw [← h.k]; exact pow_pos h.hp _
lemma Big.sqrtK (h : Big K H R) : √(K:ℝ) = H := by rw [← h.k,Real.sqrt_sq h.hp.le]
lemma Big.lt (h : Big K H R) (hd : d < width K) : (d:ℝ) < H := by
  rwa [← h.sqrtK,← Nat.lt_ceil]
lemma Big.width_lower (h : Big K H R) : H ≤ (width K:ℝ) := by
  rw [← h.sqrtK]; exact Nat.le_ceil _
lemma Big.width_upper (h : Big K H R) : (width K:ℝ) ≤ 2*H := by
  have hu : (width K:ℝ) < √K+1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (K:ℝ))
  linarith [h.h,h.sqrtK]
lemma Big.width_pos (h : Big K H R) : 0 < width K := by
  exact_mod_cast h.hp.trans_le h.width_lower
lemma Big.klarge (h : Big K H R) : 2*(H+1) < (K:ℝ) := by
  nlinarith [h.h,h.k]
lemma Big.denom (h : Big K H R) (hd : d < width K) : 0 < (K:ℝ)-d := by
  linarith [h.klarge,h.lt hd,h.hp]

lemma seq_turn (K d : ℕ) (s : ℝ) : seq K s (d+1) = seq K s d * wave (turn K s d) := by
  have h : wave ((K:ℝ)+d) = 1 := by rw [wave_add,wave_nat,wave_nat,mul_one]
  unfold seq turn
  rw [wave_sub _ ((K:ℝ)+d),h,map_one,mul_one,← wave_add]
  congr 1
  ring

lemma path_deriv (s : ℝ) (hx : x < (K:ℝ)) : HasDerivAt (path K s) (slope K s x) x := by
  have hd := hasDerivAt_id' x
  have hn : (K:ℝ)-x ≠ 0 := (sub_pos.mpr hx).ne'
  have hf := (((((hd.const_sub (K:ℝ)).log hn).const_sub (log K)).const_mul
    ((K:ℝ)^2 + s*(2*(K:ℝ)+1))).sub (hd.const_mul ((K:ℝ)+2*s))).sub
      ((hd.mul (hd.sub_const 1)).div_const 2)
  convert hf using 1
  · rfl
  unfold slope
  field_simp
  ring

lemma Big.pick (h : Big K H R) (hd : d < width K) (s : ℝ) :
    ∃ x ∈ Set.Ioo (d:ℝ) (d+1), turn K s d = slope K s x := by
  have aux : ∀ x ∈ Set.Icc (d:ℝ) (d+1), HasDerivAt (path K s) (slope K s x) x := by
    intro x hx
    exact path_deriv s (by linarith [h.klarge,h.lt hd,hx.2,h.hp])
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (path K s) (slope K s)
    (show (d:ℝ) < d+1 by linarith)
    (fun x hx => (aux x hx).continuousAt.continuousWithinAt)
    (fun x hx => aux x (Set.Ioo_subset_Icc_self hx))
  refine ⟨x,hx,?_⟩
  rw [he,show (d:ℝ)+1-d=1 by ring,div_one]
  unfold turn rot resid lg path
  push_cast
  ring

lemma Big.bounds (h : Big K H R) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hu : x ≤ H+1) : 1/2 ≤ slope K s x ∧ slope K s x ≤ 7/4 := by
  have hd : 0 < (K:ℝ)-x := by linarith [h.klarge,h.hp]
  have hs0 := hs.1
  unfold slope
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hh : (x^2+s*(1+2*x))/((K:ℝ)-x) ≤ 5/4 := by
      rw [div_le_iff₀ hd]
      nlinarith only [h.h,h.k,hu,hx,mul_le_mul_of_nonneg_right hs.2
        (show 0 ≤ 1+2*x by linarith),mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ H+1+x by linarith [h.h]),mul_self_nonneg (H-64)]
    linarith

lemma Big.resonance (h : Big K H R) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hu : x ≤ H+1) (ht : 1-1/R ≤ slope K s x) : H/4 ≤ x := by
  have hd : 0 < (K:ℝ)-x := by linarith [h.klarge,h.hp]
  have hr : 1/R ≤ 1/4 := by rw [div_le_iff₀ h.rp]; linarith [h.r]
  unfold slope at ht
  have hh : 1/4 ≤ (x^2+s*(1+2*x))/((K:ℝ)-x) := by linarith
  rw [le_div_iff₀ hd] at hh
  by_contra! hbad
  nlinarith only [h.h,h.k,hh,hbad,hx,
    mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ 1+2*x by linarith),
    mul_nonneg (sub_nonneg.mpr hbad.le) (show 0 ≤ H/4+x by linarith [h.h]),
    mul_self_nonneg (H-64)]

lemma Big.separate (h : Big K H R) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hu : y ≤ H+1) :
    (y^2-x^2)/(K:ℝ) ≤ slope K s y - slope K s x := by
  have hy := hx.trans hxy
  have hd : 0 < (K:ℝ)-y := by linarith [h.klarge,h.hp]
  have hd' : 0 < (K:ℝ)-x := by linarith
  have hs0 := hs.1
  have ha := div_le_div_of_nonneg_left (show 0 ≤ y^2+s*(1+2*y) by positivity)
    hd (show (K:ℝ)-y ≤ (K:ℝ)-x by linarith)
  have hb := div_le_div_of_nonneg_left (show 0 ≤ y^2-x^2 by nlinarith)
    hd' (show (K:ℝ)-x ≤ K by linarith)
  have hc : (y^2-x^2)/((K:ℝ)-x) ≤ (y^2+s*(1+2*y))/((K:ℝ)-x) -
      (x^2+s*(1+2*x))/((K:ℝ)-x) := by
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hd'.le
    nlinarith
  unfold slope
  linarith only [ha,hb,hc]

lemma Big.peaks (h : Big K H R) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Peaks (seq K s) (turn K s) R (width K) := by
  refine ⟨h.r,fun i => wave_norm _,fun d => seq_turn K d s,?_,?_,?_⟩
  · intro d hd
    obtain ⟨x,hx,he⟩ := h.pick hd s
    rw [he]
    exact h.bounds hs ((Nat.cast_nonneg d).trans hx.1.le) (by linarith [hx.2,h.lt hd])
  · intro i j hij hj
    rcases hij.eq_or_lt with he|hi
    · rw [he]
    obtain ⟨x,hx,he⟩ := h.pick (hi.trans hj) s
    obtain ⟨y,hy,hf⟩ := h.pick hj s
    have hx0 := (Nat.cast_nonneg i).trans hx.1.le
    have hxy : x ≤ y := by linarith [hx.2,hy.1,show (i:ℝ)+1 ≤ j by exact_mod_cast hi]
    have hd := h.separate hs hx0 hxy (by linarith [hy.2,h.lt hj])
    rw [he,hf]
    exact sub_nonneg.mp ((div_nonneg (by nlinarith) h.kp.le).trans hd)
  · intro i j hij hj hlo hhi
    rcases hij.eq_or_lt with he|hi
    · rw [he]; linarith [h.r]
    obtain ⟨x,hx,he⟩ := h.pick (hi.trans hj) s
    obtain ⟨y,hy,hf⟩ := h.pick hj s
    have hx0 := (Nat.cast_nonneg i).trans hx.1.le
    have hxy : x ≤ y := by linarith [hx.2,hy.1,show (i:ℝ)+1 ≤ j by exact_mod_cast hi]
    have hd := h.separate hs hx0 hxy (by linarith [hy.2,h.lt hj])
    have hr := h.resonance hs hx0 (by linarith [hx.2,h.lt (hi.trans hj)]) (he ▸ hlo)
    have ht : (y^2-x^2)/(K:ℝ) ≤ 2/R := by
      rw [show (2:ℝ)/R = 1/R+1/R by ring]
      linarith only [hd,he,hf,hlo,hhi]
    rw [div_le_iff₀ h.kp, show 2/R*(K:ℝ) = 2*R*H by
      rw [← h.k,← h.t]; have := h.rp; field_simp] at ht
    have hu : y-x ≤ 8*R := by
      apply le_of_mul_le_mul_right _ h.hp
      nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hxy)
        (show 0 ≤ y+x-H/4 by linarith)]
    linarith only [hu,hx.2,hy.1]

end TipMean
end

noncomputable section
namespace TipMean
open Real Finset

def mass (K i : ℕ) : ℝ := 1/√((K:ℝ)-i)
def denom (K : ℕ) : ℝ := ∑ i ∈ range (width K), (mass K i)^2
def weighted (K : ℕ) (s : ℝ) (w : ℕ → ℝ) :=
  ∑ i ∈ range (width K), (w i:ℂ)*seq K s i
def bary (K i : ℕ) : ℝ := (i:ℝ)*mass K i

variable {K i j : ℕ} {H R s : ℝ}

lemma mass_nn (K i : ℕ) : 0 ≤ mass K i := by unfold mass; positivity

lemma Big.mass_lower (h : Big K H R) (hi : i < width K) : 1/H ≤ mass K i := by
  apply one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (h.denom hi))
  exact (Real.sqrt_le_sqrt (show (K:ℝ)-i ≤ K by simp)).trans_eq h.sqrtK

lemma Big.mass_upper (h : Big K H R) (hi : i < width K) : mass K i ≤ 2/H := by
  have hp := Real.sqrt_pos_of_pos (h.denom hi)
  rw [mass,div_le_div_iff₀ hp h.hp]
  have ha : H/2 ≤ √((K:ℝ)-i) := by
    rw [Real.le_sqrt' (by linarith [h.hp])]
    nlinarith [h.k,h.lt hi,h.klarge]
  linarith

lemma Big.mono_mass (h : Big K H R) (hij : i ≤ j) (hj : j < width K) :
    mass K i ≤ mass K j := by
  apply one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (h.denom hj))
  exact Real.sqrt_le_sqrt (sub_le_sub le_rfl (by exact_mod_cast hij))

lemma Big.mass_sum (h : Big K H R) : ∑ i ∈ range (width K), mass K i ≤ 4 := by
  apply (sum_le_sum (fun i hi => h.mass_upper (mem_range.mp hi))).trans
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ h.hp]
  linarith [h.width_upper]

lemma Big.denom_lb (h : Big K H R) : 1/H ≤ TipMean.denom K := by
  unfold TipMean.denom
  apply le_trans (b := ∑ _ ∈ range (width K), (1/H)^2)
  · rw [sum_const,card_range,nsmul_eq_mul,div_pow,one_pow,mul_one_div,
      div_le_div_iff₀ h.hp (pow_pos h.hp _)]
    nlinarith [mul_le_mul_of_nonneg_right h.width_lower h.hp.le]
  · exact sum_le_sum (fun _ hi => pow_le_pow_left₀
      (div_nonneg zero_le_one h.hp.le) (h.mass_lower (mem_range.mp hi)) _)

lemma Big.mean_bound (h : Big K H R) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖weighted K s (mass K)‖ ≤ 60*R/H := by
  rw [show 60*R/H = 30*R*(2/H) by ring]
  exact (h.peaks hs).weighted h.width_pos _ _ (fun i hi => ⟨mass_nn K i,h.mass_upper hi⟩)
    (fun _ _ hij hj => h.mono_mass hij hj)

lemma Big.bary_bound (h : Big K H R) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖weighted K s (bary K)‖ ≤ 60*R := by
  rw [show 60*R = 30*R*2 by ring]
  apply (h.peaks hs).weighted h.width_pos
  · intro i hi
    have h1 := mass_nn K i
    unfold bary
    refine ⟨by positivity,?_⟩
    have hh := mul_le_mul (h.lt hi).le (h.mass_upper hi) h1 h.hp.le
    rwa [mul_div_cancel₀ _ h.hp.ne'] at hh
  · intro i j hij hj
    exact mul_le_mul (by exact_mod_cast hij : (i:ℝ) ≤ j)
      (h.mono_mass hij hj) (mass_nn K i) (Nat.cast_nonneg j)

end TipMean
end

noncomputable section
namespace TipMean
open Real

def discrepancy (u : ℝ) := (u+1)/2 * log u - (u-1)
def rate (u : ℝ) := (log u + 1/u - 1)/2

lemma discrepancy_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt discrepancy (rate u) u := by
  have hd := hasDerivAt_id' u
  have hh := ((((hd.add_const 1).div_const 2).mul (hd.log hu.ne')).sub (hd.sub_const 1))
  convert hh using 1
  · rfl
  unfold rate
  field_simp
  ring

lemma rate_bounds {u : ℝ} (hu : 1 ≤ u) : 0 ≤ rate u ∧ rate u ≤ (u-1)^2/2 := by
  have h0 : 0 < u := by linarith
  unfold rate
  constructor
  · rw [one_div]; linarith [Real.one_sub_inv_le_log_of_pos h0]
  · have h1 : u-1+1/u-1 = (u-1)^2/u := by field_simp; ring
    have h2 := div_le_self (sq_nonneg (u-1)) hu
    linarith [Real.log_le_sub_one_of_pos h0]

lemma discrepancy_bounds {r : ℝ} (hr : 1 < r) :
    0 ≤ discrepancy r ∧ discrepancy r ≤ (r-1)^2/2*(r-1) := by
  have hd : ∀ t ∈ Set.Icc 1 r, HasDerivAt discrepancy (rate t) t :=
    fun _ ht => discrepancy_deriv (by linarith [ht.1])
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope discrepancy rate hr
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  rw [show discrepancy 1 = 0 by simp [discrepancy],sub_zero,eq_div_iff (by linarith)] at he
  rw [← he]
  have hh := rate_bounds ht.1.le
  refine ⟨mul_nonneg hh.1 (by linarith),mul_le_mul_of_nonneg_right ?_ (by linarith)⟩
  exact hh.2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (sub_nonneg.mpr ht.1.le) (by linarith [ht.2]) _) (by norm_num))

variable {K i j : ℕ} {H R x y : ℝ}

lemma Big.log_mean (h : Big K H R) (hx : (K:ℝ)/2 ≤ x) (hy : y ≤ K)
    (hxy : x < y) (hgap : y-x ≤ H) :
    0 ≤ (x+y)/2 - (y-x)/log (y/x) ∧ (x+y)/2 - (y-x)/log (y/x) ≤ 4 := by
  let r := y/x
  have hx0 : 0 < x := by linarith [h.kp]
  have h1 : 1 < r := (one_lt_div hx0).mpr hxy
  have h2 : r ≤ 2 := by unfold r; rw [div_le_iff₀ hx0]; linarith
  have h3 : r-1 ≤ 2/H := by
    have hh : r-1 = (y-x)/x := by unfold r; field_simp
    rw [hh,div_le_div_iff₀ hx0 h.hp]
    nlinarith only [hx,h.k,mul_le_mul_of_nonneg_right hgap h.hp.le]
  have hlog := Real.log_pos h1
  have hok : r-1 ≤ 2*log r := by
    have ha := Real.one_sub_inv_le_log_of_pos (show 0 < r by linarith)
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ r by linarith)
    rw [mul_sub,mul_one,mul_inv_cancel₀ (show r ≠ 0 by linarith)] at hb
    nlinarith
  have h4 : (r-1)^2/2 ≤ 2/(K:ℝ) := by
    have he := pow_le_pow_left₀ (sub_nonneg.mpr h1.le) h3 2
    rw [div_pow,h.k] at he
    rw [le_div_iff₀ h.kp] at he
    rw [le_div_iff₀ h.kp]
    linarith
  have e : (x+y)/2 - (y-x)/log (y/x) = x*discrepancy r / log r := by
    change (x+y)/2 - (y-x)/log r = _
    unfold discrepancy
    have hx' : x*r=y := by unfold r; field_simp
    field_simp
    linear_combination -(log r - 2)*hx'
  rw [e]
  have hdisc := discrepancy_bounds h1
  refine ⟨div_nonneg (mul_nonneg hx0.le hdisc.1) hlog.le,?_⟩
  rw [div_le_iff₀ hlog]
  have hc := mul_le_mul h4 hok (by linarith)
    (show 0 ≤ 2/(K:ℝ) by positivity)
  have hh := mul_le_mul (hxy.le.trans hy) (hdisc.2.trans hc) hdisc.1 h.kp.le
  apply hh.trans
  rw [← mul_assoc,mul_div_cancel₀ _ h.kp.ne']
  linarith

def spread (K i j : ℕ) := (resid K i - resid K j)/(2*(K:ℝ)*(lg K i - lg K j))
def center (K i j : ℕ) := ((i:ℝ)+j)/(2*(K:ℝ))

lemma Big.lg_diff (h : Big K H R) (hi : i < width K) (hj : j < width K) :
    lg K i - lg K j = log (((K:ℝ)-j)/((K:ℝ)-i)) := by
  rw [Real.log_div (h.denom hj).ne' (h.denom hi).ne']
  unfold lg
  ring

lemma Big.lg_pos (h : Big K H R) (hi : i < width K) (hj : j < i) :
    0 < lg K i - lg K j := by
  rw [h.lg_diff hi (hj.trans hi)]
  exact Real.log_pos ((one_lt_div (h.denom hi)).mpr
    (by linarith [show (j:ℝ) < i by exact_mod_cast hj]))

lemma Big.spread_aux (h : Big K H R) (hi : i < width K) (hj : j < i) :
    |spread K i j - center K i j| ≤ 5/(K:ℝ) := by
  have hij : (j:ℝ) < i := by exact_mod_cast hj
  have hh := h.log_mean (x := (K:ℝ)-i) (y := (K:ℝ)-j)
    (by linarith [h.lt hi,h.klarge]) (by simp) (by linarith)
    (by linarith [h.lt hi,Nat.cast_nonneg (α := ℝ) j])
  rw [← h.lg_diff hi (hj.trans hi)] at hh
  have hk := h.kp
  have hd := h.lg_pos hi hj
  have he : spread K i j - center K i j =
      (1/2 + (((K:ℝ)-i+(K-j:ℝ))/2 - ((K-j:ℝ)-(K-i:ℝ))/(lg K i - lg K j)))/K := by
    unfold spread center resid
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hk]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩) hk.le

lemma Big.spread_bound (h : Big K H R) (hi : i < width K) (hj : j < width K)
    (hn : i ≠ j) :
    lg K i - lg K j ≠ 0 ∧ |spread K i j - center K i j| ≤ 5/(K:ℝ) := by
  rcases lt_or_gt_of_ne hn with hij|hij
  · refine ⟨by linarith [h.lg_pos hj hij],?_⟩
    have he : spread K i j = spread K j i := by
      unfold spread
      rw [← neg_sub (resid K j),← neg_sub (lg K j),mul_neg,neg_div_neg_eq]
    rw [he,show center K i j = center K j i by unfold center; rw [add_comm]]
    exact h.spread_aux hj hij
  · exact ⟨(h.lg_pos hi hij).ne',h.spread_aux hi hij⟩

end TipMean
end

noncomputable section
namespace TipMean
open Real MeasureTheory Finset

def avg (f : ℝ → ℂ) : ℂ := ∫ p in Set.Icc (0:ℝ) 1, f p

lemma avg_bound {f : ℝ → ℂ} {B : ℝ}
    (hb : ∀ p ∈ Set.Icc (0:ℝ) 1, ‖f p‖ ≤ B) : ‖avg f‖ ≤ B := by
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (measure_Icc_lt_top (a := (0:ℝ)) (b := 1)) hb
  simpa [avg,Real.volume_real_Icc] using h

lemma avg_const (c : ℂ) : avg (fun _ => c) = c := by
  simp [avg,Real.volume_real_Icc]

lemma avg_mul (a : ℂ) (g : ℝ → ℂ) : avg (fun x => a*g x) = a*avg g := by
  unfold avg
  exact integral_const_mul _ _

lemma avg_sum {m : ℕ} (f : ℕ → ℝ → ℂ) (hc : ∀ i, Continuous (f i)) :
    avg (fun x => ∑ i ∈ range m, f i x) = ∑ i ∈ range m, avg (f i) := by
  unfold avg
  exact integral_finsetSum _ (fun i _ => (hc i).integrableOn_Icc)

lemma avg_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg f - avg g = avg (fun x => f x - g x) := by
  unfold avg
  exact (integral_sub hf.integrableOn_Icc hg.integrableOn_Icc).symm

lemma avg_ftc {f g : ℝ → ℂ} {a : ℂ} (hg : Continuous g)
    (hf : ∀ x, HasDerivAt f (a*g x) x) : a*avg g = f 1-f 0 := by
  rw [← avg_mul,avg,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

def tau : ℂ := (2*π:ℝ)*Complex.I

lemma tau_nz : tau ≠ 0 := by
  unfold tau
  apply mul_ne_zero _ Complex.I_ne_zero
  exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)

lemma wave_deriv {f : ℝ → ℝ} {x v : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun u => wave (f u)) (tau*(v:ℂ)*wave (f x)) x := by
  have h := (((hf.const_mul (2*π)).ofReal_comp).mul_const Complex.I).cexp
  convert h using 1
  · rfl
  unfold tau wave
  rw [Complex.ofReal_mul (2*π) v]
  ring

lemma wave_linear (a b : ℝ) :
    (tau*(b:ℂ))*avg (fun s => wave (a+s*b)) = wave (a+b)-wave a := by
  have h : (tau*(b:ℂ))*avg (fun s => wave (a+s*b)) =
      wave (a+1*b)-wave (a+0*b) := by
    apply avg_ftc (f := fun s => wave (a+s*b)) (wave_cts.comp (by fun_prop))
    intro x
    apply wave_deriv
    simpa using (((hasDerivAt_id' x).mul_const b).const_add a)
  simpa using h

lemma wave_quadratic {k : ℝ} (hk : 0 < k) (b : ℝ) :
    (tau*↑(2*k*b))*avg (fun p => (↑(1+p/k):ℂ)*wave ((k+p)^2*b)) =
      wave ((k+1)^2*b)-wave (k^2*b) := by
  rw [show k^2*b = (k+0)^2*b by ring]
  apply avg_ftc (f := fun p => wave ((k+p)^2*b))
    (Continuous.mul (by fun_prop) (wave_cts.comp (by fun_prop)))
  intro p
  have hh : HasDerivAt (fun x => (k+x)^2*b) (2*(k+p)*b) p := by
    simpa using ((((hasDerivAt_id' p).const_add k).pow 2).mul_const b)
  convert wave_deriv hh using 1
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [← mul_assoc, mul_assoc tau,← Complex.ofReal_mul,
    show (2*k*b)*(1+p/k) = 2*(k+p)*b by field_simp]

end TipMean
end

noncomputable section
namespace TipMean
open Real MeasureTheory
open scoped ComplexConjugate

def raw (K i j : ℕ) (p : ℝ) :=
  wave (((K:ℝ)+p)^2 * (lg K i - lg K j))
def liftRaw (K i j : ℕ) (p : ℝ) :=
  ((1+p/(K:ℝ):ℝ):ℂ)*raw K i j p
def model (K i j : ℕ) (s : ℝ) :=
  wave ((K:ℝ)^2 * (lg K i - lg K j) + s * (resid K i - resid K j))
def off (K i j : ℕ) : ℂ :=
  avg (raw K i j) - (if i = j then 1 else 0) - (center K i j:ℂ) * avg (model K i j)

variable {K i j : ℕ} {H R : ℝ}

lemma raw_cts (K i j : ℕ) : Continuous (raw K i j) := wave_cts.comp (by fun_prop)
lemma lifted_cts (K i j : ℕ) : Continuous (liftRaw K i j) :=
  Continuous.mul (by fun_prop) (raw_cts _ _ _)
lemma model_cts (K i j : ℕ) : Continuous (model K i j) := wave_cts.comp (by fun_prop)

lemma model_eq (K i j : ℕ) (s : ℝ) : model K i j s = seq K s i * conj (seq K s j) := by
  unfold model seq
  rw [← wave_sub]
  congr 1
  unfold rot
  ring

lemma match_endpoint (K i j : ℕ) :
    wave (((K:ℝ)+1)^2 * (lg K i - lg K j)) =
      wave ((K:ℝ)^2 * (lg K i - lg K j) + (resid K i - resid K j)) := by
  have he : ((K:ℝ)+1)^2 * (lg K i - lg K j) =
      (K:ℝ)^2 * (lg K i - lg K j) + (resid K i - resid K j) + ((2*i:ℕ):ℝ) - ((2*j:ℕ):ℝ) := by
    unfold resid
    push_cast
    ring
  rw [he,wave_sub,wave_add,wave_nat,wave_nat,map_one,mul_one,mul_one]

lemma Big.lifted (h : Big K H R) (hδ : lg K i - lg K j ≠ 0) :
    avg (liftRaw K i j) = (spread K i j:ℂ)*avg (model K i j) := by
  have hk := h.kp
  have hu : 2*(K:ℝ)*(lg K i-lg K j) ≠ 0 := mul_ne_zero (by positivity) hδ
  apply mul_left_cancel₀ (mul_ne_zero tau_nz (Complex.ofReal_ne_zero.mpr hu))
  rw [← mul_assoc,mul_assoc tau _ (↑(spread K i j)),← Complex.ofReal_mul,spread,mul_div_cancel₀ _ hu]
  unfold liftRaw raw model
  rw [wave_quadratic hk,wave_linear,match_endpoint]

lemma Big.remove_weight (h : Big K H R) (i j : ℕ) :
    ‖avg (raw K i j) - avg (liftRaw K i j)‖ ≤ 1/(K:ℝ) := by
  rw [avg_sub (raw_cts _ _ _) (lifted_cts _ _ _)]
  apply avg_bound
  intro p hp
  have he : raw K i j p - liftRaw K i j p = -(↑(p/K:ℝ)*raw K i j p) := by
    unfold liftRaw
    push_cast
    ring
  rw [he,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hp.1 h.kp.le),raw,wave_norm,mul_one]
  exact div_le_div_of_nonneg_right hp.2 h.kp.le

lemma Big.error (h : Big K H R) (hi : i < width K) (hj : j < width K) :
    ‖off K i j‖ ≤ 6/(K:ℝ) + if i = j then 1/H else 0 := by
  by_cases he : i = j
  · subst j
    have h1 : raw K i i = fun _ => 1 := by funext p; simp [raw,wave_zero]
    have h2 : model K i i = fun _ => 1 := by funext p; simp [model,wave_zero]
    rw [off,h1,h2,avg_const,ite_eq_left rfl,sub_self,zero_sub,mul_one,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,center,abs_of_nonneg (by positivity),ite_eq_left rfl]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_le_div_iff₀ (show 0 < 2*(K:ℝ) by have := h.kp; positivity) h.hp]
    nlinarith only [mul_le_mul_of_nonneg_right (h.lt hi).le h.hp.le,h.k]
  obtain ⟨hδ,hb⟩ := h.spread_bound hi hj he
  have hnorm : ‖avg (model K i j)‖ ≤ 1 := avg_bound (fun _ _ => (wave_norm _).le)
  rw [off,ite_eq_right he,sub_zero,ite_eq_right he,add_zero]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (avg (liftRaw K i j)) _)
  have hl : ‖avg (liftRaw K i j) - ↑(center K i j)*avg (model K i j)‖ ≤ 5/(K:ℝ) := by
    rw [h.lifted hδ,← sub_mul,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hb hnorm (norm_nonneg _) (by positivity)).trans (by rw [mul_one])
  rw [show 6/(K:ℝ)=1/K+5/K by ring]
  exact add_le_add (h.remove_weight i j) hl

end TipMean
end

noncomputable section
namespace TipMean
open Real MeasureTheory Finset
open scoped ComplexConjugate

def each (K : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ i ∈ range (width K), ∑ j ∈ range (width K), ((mass K i*mass K j:ℝ):ℂ)*f i j

def osc (K : ℕ) (p : ℝ) (i : ℕ) := wave (((K:ℝ)+p)^2 * lg K i)
def amp (K : ℕ) (p : ℝ) := ∑ i ∈ range (width K), (mass K i:ℂ)*osc K p i
def corr (K : ℕ) (s : ℝ) :=
  each K (fun i j => (center K i j:ℂ) * model K i j s)

variable {K i j : ℕ} {H R s : ℝ}

lemma each_sub (K : ℕ) (f g : ℕ → ℕ → ℂ) :
    each K (fun i j => f i j - g i j) = each K f - each K g := by
  simp only [each,mul_sub,sum_sub_distrib]

lemma each_avg (K : ℕ) (f : ℕ → ℕ → ℝ → ℂ) (hc : ∀ i j, Continuous (f i j)) :
    avg (fun p => each K (fun i j => f i j p)) =
      each K (fun i j => avg (f i j)) := by
  unfold each
  have hm (i j : ℕ) : Continuous (fun p => ((mass K i*mass K j:ℝ):ℂ)*f i j p) :=
    continuous_const.mul (hc i j)
  rw [avg_sum (fun i p => ∑ j ∈ range (width K), ((mass K i*mass K j:ℝ):ℂ)*f i j p)
    (fun i => continuous_finsetSum _ (fun j _ => hm i j))]
  apply sum_congr rfl
  intro i _
  rw [avg_sum _ (hm i)]
  exact sum_congr rfl (fun j _ => avg_mul _ _)

lemma each_diag (K : ℕ) :
    each K (fun i j => if i = j then 1 else 0) = (denom K:ℂ) := by
  rw [each,denom,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  simp [mul_ite,hi,sq]

lemma osc_cts (K i : ℕ) : Continuous (fun p => osc K p i) := wave_cts.comp (by fun_prop)
lemma amp_cts (K : ℕ) : Continuous (amp K) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (osc_cts K i))

lemma raw_eq (K i j : ℕ) (p : ℝ) :
    raw K i j p = osc K p i * conj (osc K p j) := by
  rw [raw,mul_sub,wave_sub,osc,osc]

lemma each_raw (K : ℕ) (p : ℝ) :
    each K (fun i j => raw K i j p) = ((‖amp K p‖^2:ℝ):ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,amp,map_sum,sum_mul_sum,each]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [map_mul,Complex.conj_ofReal,raw_eq,Complex.ofReal_mul]
  ring

lemma corr_eq (K : ℕ) (s : ℝ) :
    corr K s = 1/((2*(K:ℝ):ℝ):ℂ) *
      (weighted K s (bary K)*conj (weighted K s (mass K)) +
       weighted K s (mass K)*conj (weighted K s (bary K))) := by
  unfold corr each weighted
  rw [map_sum,map_sum,sum_mul_sum,sum_mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  dsimp only
  rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,model_eq]
  unfold center bary
  push_cast
  ring

lemma Big.corr_bound (h : Big K H R) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖corr K s‖ ≤ 3600/(K:ℝ) := by
  have hk := h.kp
  have hr := h.rp
  have hh := h.hp
  have hw := h.mean_bound hs
  have hb := h.bary_bound hs
  have hp := mul_le_mul hb hw (norm_nonneg _) (by positivity)
  rw [show 60*R*(60*R/H)=3600 by rw [← h.t]; field_simp; ring] at hp
  rw [corr_eq,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have e : 1/(2*(K:ℝ))*7200 = 3600/K := by ring
  apply (mul_le_mul_of_nonneg_left _ (show 0 ≤ 1/(2*(K:ℝ)) by positivity)).trans_eq e
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  nlinarith only [hp]

lemma Big.model_bound (h : Big K H R) :
    ‖each K (fun i j => (center K i j:ℂ) * avg (model K i j))‖ ≤ 3600/(K:ℝ) := by
  have he := each_avg K (fun i j s => (center K i j:ℂ)*model K i j s)
    (fun i j => continuous_const.mul (model_cts K i j))
  simp only [avg_mul] at he
  rw [← he]
  exact avg_bound (fun _ hs => h.corr_bound hs)

lemma Big.off_bound (h : Big K H R) :
    ‖each K (off K)‖ ≤ 96/(K:ℝ) + TipMean.denom K/H := by
  let S := ∑ i ∈ range (width K), mass K i
  have hk := h.kp
  have hs : 0 ≤ S := sum_nonneg (fun i _ => mass_nn K i)
  have hs' : S ≤ 4 := h.mass_sum
  unfold each
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ i ∈ range (width K),
    (mass K i*S*(6/(K:ℝ)) + (mass K i)^2/H))
  · apply sum_le_sum
    intro i hi
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ j ∈ range (width K),
      (mass K i*mass K j*(6/(K:ℝ)) + (if i = j then (mass K i)^2/H else 0)))
    · apply sum_le_sum
      intro j hj
      have hab := mul_nonneg (mass_nn K i) (mass_nn K j)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hab]
      apply (mul_le_mul_of_nonneg_left (h.error (mem_range.mp hi) (mem_range.mp hj)) hab).trans
      split_ifs with h1
      · subst j; exact le_of_eq (by ring)
      · exact le_of_eq (by ring)
    · rw [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq,ite_eq_left hi]
  · rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_div]
    apply add_le_add_left
    change S*S*(6/(K:ℝ)) ≤ _
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hk]
    nlinarith only [mul_self_le_mul_self hs hs']

lemma Big.estimate (h : Big K H R) :
    ‖avg (fun p => ((‖amp K p‖^2:ℝ):ℂ)) - (TipMean.denom K:ℂ)‖ ≤
      3696/(K:ℝ)+TipMean.denom K/H := by
  have ha := each_avg K (raw K) (raw_cts K)
  simp only [each_raw] at ha
  have hb := h.off_bound
  unfold off at hb
  rw [each_sub,each_sub,each_diag,← ha] at hb
  have hc := h.model_bound
  apply (norm_le_norm_sub_add _
    (each K (fun i j => (center K i j:ℂ)*avg (model K i j)))).trans
  apply (add_le_add hb hc).trans
  exact le_of_eq (by ring)

end TipMean
end

noncomputable section
namespace TipMean
open Real MeasureTheory Finset
open scoped Classical

def top (K : ℕ) := (Finset.Icc 1 K).filter (fun n : ℕ => (K:ℝ)-Real.sqrt K < n)
def tone (K n : ℕ) (p : ℝ) :=
  Complex.exp (Complex.I*Complex.ofReal (2*π*((K:ℝ)+p)^2*log ((K:ℝ)/n))) / (Real.sqrt n:ℂ)
def energy (K : ℕ) (p : ℝ) :=
  ‖∑ n ∈ top K, tone K n p‖^2 / (∑ n ∈ top K, 1/(n:ℝ))

lemma energy_cts (K : ℕ) : Continuous (energy K) := by
  unfold energy tone
  fun_prop

variable {K d : ℕ} {H R : ℝ}

lemma Big.index_lt (h : Big K H R) (hd : d < width K) : d < K := by
  exact_mod_cast (show (d:ℝ) < K by linarith [h.lt hd,h.klarge,h.hp])

lemma Big.reindex (h : Big K H R) {M : Type*} [AddCommMonoid M]
    {f g : ℕ → M} (he : ∀ i < width K, f i = g (K-i)) :
    ∑ i ∈ range (width K), f i = ∑ n ∈ top K, g n := by
  apply sum_bij' (fun i _ => K-i) (fun n _ => K-n)
  · intro i hi
    have hd := mem_range.mp hi
    have hu := h.index_lt hd
    rw [top,mem_filter,mem_Icc,Nat.cast_sub hu.le]
    exact ⟨⟨by omega,by omega⟩,by linarith [h.lt hd,h.sqrtK]⟩
  · intro n hn
    rw [top,mem_filter,mem_Icc] at hn
    rw [mem_range,width,Nat.lt_ceil,Nat.cast_sub hn.1.2]
    linarith [hn.2]
  · intro i hi
    exact Nat.sub_sub_self (h.index_lt (mem_range.mp hi)).le
  · intro n hn
    exact Nat.sub_sub_self (mem_Icc.mp (mem_filter.mp hn).1).2
  · exact fun i hi => he i (mem_range.mp hi)

lemma Big.den_eq (h : Big K H R) :
    TipMean.denom K = ∑ n ∈ top K, 1/(n:ℝ) := by
  apply h.reindex
  intro i hi
  rw [mass,Nat.cast_sub (h.index_lt hi).le,div_pow,one_pow,Real.sq_sqrt (h.denom hi).le]

lemma Big.amp_eq (h : Big K H R) (p : ℝ) :
    amp K p = ∑ n ∈ top K, tone K n p := by
  apply h.reindex
  intro i hi
  rw [tone,Nat.cast_sub (h.index_lt hi).le,mass,Complex.ofReal_div,Complex.ofReal_one,osc,wave,
    Real.log_div h.kp.ne' (h.denom hi).ne',lg,mul_comm Complex.I,
    show 2*π*((K:ℝ)+p)^2*(log K-log ((K:ℝ)-i)) =
      2*π*(((K:ℝ)+p)^2*(log K-log ((K:ℝ)-i))) by ring]
  ring

lemma Big.close (h : Big K H R) :
    |(∫ p in Set.Icc (0:ℝ) 1, energy K p)-1| ≤ 3697 / H := by
  have hd := h.denom_lb
  have hp := h.hp
  have hk := h.kp
  have hD : 0 < TipMean.denom K := lt_of_lt_of_le (by positivity) hd
  have hm : energy K = fun p => ‖amp K p‖^2/TipMean.denom K := by
    funext p
    rw [energy,h.amp_eq,h.den_eq]
  have he := h.estimate
  rw [avg,integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  rw [hm,integral_div,div_sub_one hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD]
  apply he.trans
  have hw : 3696/K ≤ (3696/H)*TipMean.denom K := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (show 0 ≤ 3696/H by positivity))
    rw [← h.k]
    exact le_of_eq (by ring)
  exact (add_le_add_left hw _).trans (le_of_eq (by ring))

def err (K : ℕ) := |(∫ p in Set.Icc (0:ℝ) 1, energy K p)-1| * Real.sqrt K
lemma err_nonneg (K : ℕ) : 0 ≤ err K := by unfold err; positivity

lemma finite_bnd (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k < N, err k ≤ M := by
  refine ⟨∑ i ∈ range N, err i, sum_nonneg (fun i _ => err_nonneg i), ?_⟩
  exact fun k hk => single_le_sum (fun i _ => err_nonneg i) (mem_range.mpr hk)

lemma solution : ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 2 ≤ K →
    IntegrableOn (energy K) (Set.Icc 0 1) ∧
      |(∫ p in Set.Icc (0:ℝ) 1, energy K p)-1| ≤ B / Real.sqrt K := by
  obtain ⟨M,he,hl⟩ := finite_bnd 4096
  have hB := add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 3697) he
  refine ⟨3697+M,hB,?_⟩
  intro K hK
  refine ⟨(energy_cts K).integrableOn_Icc,?_⟩
  have hp := Real.sqrt_pos_of_pos (show 0 < (K:ℝ) by exact_mod_cast (by omega : 0 < K))
  by_cases hk : 4096 ≤ K
  · exact (big_of K hk).close.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right he) hp.le)
  rw [le_div_iff₀ hp]
  have hh : err K ≤ M := hl K (by omega)
  exact hh.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3697))

end TipMean
end

noncomputable section
namespace TipMean
open Real MeasureTheory Finset
open scoped Classical

def realTop (K : ℕ) := (Finset.Icc 1 K).filter (fun n => (K:ℝ)-Real.sqrt K < n)
def realEnergy (K : ℕ) (p : ℝ) :=
  ‖∑ n ∈ realTop K,
    Complex.exp (Complex.I * Complex.ofReal (2*π*((K:ℝ)+p)^2*log ((K:ℝ)/n))) /
      (Real.sqrt n:ℂ)‖^2 / (∑ n ∈ realTop K, 1/(n:ℝ))

lemma realTop_eq (K : ℕ) : realTop K = (top K).image (fun n : ℕ => (n:ℝ)) := by
  unfold realTop top
  simp only [Finset.bind_def,Finset.pure_def,Finset.sup_eq_biUnion,
    Finset.biUnion_singleton,Finset.filter_image]

lemma realEnergy_eq (K : ℕ) : realEnergy K = energy K := by
  funext p
  have hu : Set.InjOn (fun n : ℕ => (n:ℝ)) (top K : Set ℕ) := Nat.cast_injective.injOn
  rw [realEnergy,realTop_eq,sum_image hu,sum_image hu]
  rfl

end TipMean
end

theorem Conjectures.TriangleLogSaving.Am82b : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let I := fun K : ℕ => (Finset.Icc 1 K).filter (fun n => (K:ℝ)-Real.sqrt K < n)
let C := fun (K : ℕ) (p : ℝ) =>
 let t := 2*Real.pi*((K:ℝ)+p)^2
 let A := ∑ n ∈ I K, e (t*Real.log ((K:ℝ)/n)) / (Real.sqrt n:ℂ)
 ‖A‖^2 / (∑ n ∈ I K, 1/(n:ℝ))

∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 2 ≤ K →
 IntegrableOn (C K) (Set.Icc 0 1) ∧
 |(∫ p in Set.Icc (0:ℝ) 1, C K p)-1| ≤ B / Real.sqrt K
) := by
  obtain ⟨B,hB,h⟩ := TipMean.solution
  refine ⟨B,hB,?_⟩
  intro K hK
  have hh := h K hK
  rw [← TipMean.realEnergy_eq] at hh
  exact hh

