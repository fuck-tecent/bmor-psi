import Mathlib

open Filter Topology
open scoped Pointwise

namespace Green39

def proportionCoverable (p k c : ℕ) : ℚ :=
  if h : p = 0 then 0
  else if k > p then 0
  else
    have : NeZero p := ⟨h⟩
    let S : Finset (Finset (ZMod p)) := Finset.powersetCard k Finset.univ
    let coverable := S.filter (fun A => ∃ T : Finset (ZMod p), T.card ≤ c ∧ A + T = Finset.univ)
    (coverable.card : ℚ) / (S.card : ℚ)

def Variant101 : Prop :=
  Tendsto
    (fun p : {q : ℕ // q.Prime} ↦
      let k := Nat.sqrt p
      let c := ⌊1.01 * (k : ℝ)⌋₊
      (proportionCoverable p k c : ℝ))
    atTop (𝓝 1)

end Green39
section Retention



namespace Green39.Transcripts

open Finset

noncomputable section

def level (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | i + 1 => level x₀ i / 2

theorem zz24 (x₀ : ℝ) (i : ℕ) : level x₀ i = x₀ / 2 ^ i := by
  induction i with
  | zero => simp [level]
  | succ i ih => rw [level, ih, pow_succ, div_div]


theorem zz4v {x₀ : ℝ} (hx : 0 ≤ x₀) : Antitone (level x₀) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [level]
  have h : 0 ≤ level x₀ i := by rw [zz24]; positivity
  linarith

theorem last_level_bounds {x₀ : ℝ} {n : ℕ}
    (hactive : 5000 < level x₀ n) (hstop : level x₀ (n + 1) ≤ 5000) :
    5000 < level x₀ n ∧ level x₀ n ≤ 10000 := by
  rw [level] at hstop
  exact ⟨hactive, by linarith⟩


theorem exists_last_active {x₀ : ℝ} (hx : 5000 < x₀) :
    ∃ n, (∀ i ≤ n, 5000 < level x₀ i) ∧ level x₀ (n + 1) ≤ 5000 := by
  have hstop : ∃ n, level x₀ n ≤ 5000 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (x₀ / 5000)
    have hpow : n < 2 ^ n := Nat.lt_two_pow_self
    have hn' : (n : ℝ) < 2 ^ n := by exact_mod_cast hpow
    refine ⟨n, ?_⟩
    rw [zz24, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
    linarith
  obtain ⟨n, heq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hstop ≠ 0 by
      intro h
      have hspec := Nat.find_spec hstop
      rw [h, level] at hspec
      linarith)
  refine ⟨n, ?_, ?_⟩
  · intro i hi
    exact lt_of_not_ge (Nat.find_min hstop (by omega))
  · simpa only [heq] using Nat.find_spec hstop

def lossRate (x : ℝ) : ℝ := 1 / x ^ 2

theorem lossRate_halve (x : ℝ) : lossRate (x / 2) = 4 * lossRate x := by
  unfold lossRate
  rw [div_pow, div_div_eq_mul_div]
  ring


theorem sum_lossRate (x₀ : ℝ) (n : ℕ) :
    3 * (∑ i ∈ range (n + 1), lossRate (level x₀ i)) =
      4 * lossRate (level x₀ n) - lossRate x₀ := by
  induction n with
  | zero => simp [level]; ring
  | succ n ih =>
    have hs : lossRate (level x₀ (n + 1)) = 4 * lossRate (level x₀ n) := by
      rw [level, lossRate_halve]
    rw [sum_range_succ, hs]
    linarith

theorem sum_lossRate_lt {x₀ : ℝ} {n : ℕ} (hactive : 5000 < level x₀ n) :
    (∑ i ∈ range (n + 1), lossRate (level x₀ i)) < 4 / (3 * 5000 ^ 2) := by
  have hlast : lossRate (level x₀ n) < 1 / (5000 : ℝ) ^ 2 := by
    unfold lossRate
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [sq_nonneg (level x₀ n - 5000)]
  have hfirst : 0 ≤ lossRate x₀ := by unfold lossRate; positivity
  linarith [sum_lossRate x₀ n]

variable {Point : Type*} [DecidableEq Point]





end

end Green39.Transcripts

end Retention



section FourierDiscrepancy









open Finset
open scoped Pointwise ComplexConjugate

namespace OnePercent.Fourier

variable {p : ℕ} [NeZero p]


def indicator {R : Type*} [Zero R] [One R] (U : Finset (ZMod p)) (z : ZMod p) : R :=
  if z ∈ U then 1 else 0


noncomputable def convolution {R : Type*} [Semiring R] (f g : ZMod p → R) (z : ZMod p) : R :=
  ∑ u, f u * g (z - u)

lemma zz08 {R : Type*} [Semiring R] (U : Finset (ZMod p)) (g : ZMod p → R)
    (z : ZMod p) : convolution (indicator U) g z = ∑ u ∈ U, g (z - u) := by
  simp only [convolution, indicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]


noncomputable def normalizedDFT (f : ZMod p → ℂ) (a : ZMod p) : ℂ :=
  ZMod.dft f a / (p : ℂ)


noncomputable def uniformLaw (S : Finset (ZMod p)) (z : ZMod p) : ℂ :=
  indicator S z / (S.card : ℂ)


def observed (U S : Finset (ZMod p)) (z : ZMod p) : ℝ :=
  ((z +ᵥ S) ∩ U).card


noncomputable def predicted (U S : Finset (ZMod p)) (μ : ZMod p → ℝ) (z : ZMod p) : ℝ :=
  (S.card : ℝ) * ∑ u ∈ U, μ (u - z)


noncomputable def discrepancy (U S : Finset (ZMod p)) (μ : ZMod p → ℝ) (z : ZMod p) : ℝ :=
  observed U S z - predicted U S μ z


noncomputable def centeredKernel (S : Finset (ZMod p)) (μ : ZMod p → ℝ) (z : ZMod p) : ℝ :=
  indicator S z - (S.card : ℝ) * μ z

omit [NeZero p] in
lemma observed_eq_sum (U S : Finset (ZMod p)) (z : ZMod p) :
    observed U S z = ∑ u ∈ U, (indicator S (u - z) : ℝ) := by
  simp only [observed, indicator, ← Finset.sum_filter]
  have h : U.filter (fun u ↦ u - z ∈ S) = (z +ᵥ S) ∩ U := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨huU, huS⟩
      exact ⟨⟨u - z, huS, by abel⟩, huU⟩
    · rintro ⟨⟨v, hvS, rfl⟩, huU⟩
      exact ⟨huU, by simpa using hvS⟩
  rw [h]
  simp

lemma zz2r (U S : Finset (ZMod p)) (μ : ZMod p → ℝ) (z : ZMod p) :
    discrepancy U S μ z = convolution (indicator U) (fun t ↦ centeredKernel S μ (-t)) z := by
  rw [discrepancy, observed_eq_sum, predicted, Finset.mul_sum, ← Finset.sum_sub_distrib,
    zz08]
  simp only [centeredKernel, neg_sub]

lemma dft_convolution (f g : ZMod p → ℂ) (a : ZMod p) :
    ZMod.dft (convolution f g) a = ZMod.dft f a * ZMod.dft g a := by
  simp only [ZMod.dft_apply, smul_eq_mul, convolution]
  conv_lhs => enter [2, z]; rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun z ↦ ?_
  change ZMod.stdAddChar (-(z * a)) * (f u * g (z - u)) =
    (ZMod.stdAddChar (-(u * a)) * f u) * (ZMod.stdAddChar (-((z - u) * a)) * g (z - u))
  rw [show -(z * a) = -(u * a) + -((z - u) * a) by ring, AddChar.map_add_eq_mul]
  ring


lemma dft_uniformLaw (S : Finset (ZMod p)) (a : ZMod p) :
    ZMod.dft (uniformLaw S) a = ZMod.dft (indicator S) a / (S.card : ℂ) := by
  simp [uniformLaw, ZMod.dft_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]

lemma zz0v (S : Finset (ZMod p)) (hS : S.Nonempty)
    (a : ZMod p) :
    ZMod.dft (indicator S) a = (S.card : ℂ) * ZMod.dft (uniformLaw S) a := by
  have hcard : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  rw [dft_uniformLaw, mul_comm (S.card : ℂ), div_mul_cancel₀ _ hcard]


lemma dft_centeredKernel (S : Finset (ZMod p)) (μ : ZMod p → ℝ) (a : ZMod p) :
    ZMod.dft (fun z ↦ (centeredKernel S μ z : ℂ)) a =
      ZMod.dft (indicator S) a - (S.card : ℂ) * ZMod.dft (fun z ↦ (μ z : ℂ)) a := by
  have h : (fun z ↦ (centeredKernel S μ z : ℂ)) =
      indicator S - fun z ↦ (S.card : ℂ) * (μ z : ℂ) := by
    funext z
    simp only [Pi.sub_apply, centeredKernel, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    by_cases hz : z ∈ S <;> simp [indicator, hz]
  rw [h, map_sub, ZMod.dft_const_mul, Pi.sub_apply]


lemma dft_discrepancy (U S : Finset (ZMod p)) (μ : ZMod p → ℝ) (a : ZMod p) :
    ZMod.dft (fun z ↦ (discrepancy U S μ z : ℂ)) a =
      ZMod.dft (indicator U) a *
        (ZMod.dft (indicator S) (-a) -
          (S.card : ℂ) * ZMod.dft (fun z ↦ (μ z : ℂ)) (-a)) := by
  have h : (fun z ↦ (discrepancy U S μ z : ℂ)) =
      convolution (indicator U) (fun t ↦ (centeredKernel S μ (-t) : ℂ)) := by
    funext z
    rw [zz2r]
    simp only [convolution, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ U <;> simp [indicator, hu]
  rw [h, dft_convolution, ZMod.dft_comp_neg (fun t ↦ (centeredKernel S μ t : ℂ))]
  exact congrArg (ZMod.dft (indicator U) a * ·) (dft_centeredKernel S μ (-a))


lemma inverse_sum (f : ZMod p → ℂ) (x : ZMod p) :
    (∑ a : ZMod p, ZMod.stdAddChar (a * x) * ZMod.dft f a) = (p : ℂ) * f x := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  exact (inv_mul_eq_iff_eq_mul₀ (NeZero.ne (p : ℂ))).mp h


lemma zz43 (f : ZMod p → ℂ) :
    (∑ a : ZMod p, ‖ZMod.dft f a‖ ^ 2) = (p : ℝ) * ∑ x : ZMod p, ‖f x‖ ^ 2 := by
  have h : (∑ a : ZMod p, conj (ZMod.dft f a) * ZMod.dft f a) =
      (p : ℂ) * ∑ x : ZMod p, conj (f x) * f x := by
    calc
      _ = ∑ x : ZMod p, conj (f x) *
          (∑ a : ZMod p, ZMod.stdAddChar (a * x) * ZMod.dft f a) := by
        conv_lhs => enter [2, a, 1]; rw [ZMod.dft_apply, map_sum]
        simp only [Finset.sum_mul, Finset.mul_sum, smul_eq_mul, map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, mul_comm x a]
        ring
      _ = _ := by
        simp only [inverse_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast p,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  exact h


lemma zz2g (f : ZMod p → ℂ) :
    (∑ a : ZMod p, ‖normalizedDFT f a‖ ^ 2) = (∑ x : ZMod p, ‖f x‖ ^ 2) / (p : ℝ) := by
  simp only [normalizedDFT, norm_div, Complex.norm_natCast, div_pow, ← Finset.sum_div,
    zz43]
  have hp : (p : ℝ) ≠ 0 := NeZero.ne _
  field_simp


def FourierFit (S : Finset (ZMod p)) (μ : ZMod p → ℝ) (B : ℝ) : Prop :=
  ∀ a : ZMod p, ‖ZMod.dft (indicator S) a -
    (S.card : ℂ) * ZMod.dft (fun z ↦ (μ z : ℂ)) a‖ ≤ B

lemma zz2z (S : Finset (ZMod p)) (μ : ZMod p → ℝ) (hS : S.Nonempty)
    (B : ℝ) : FourierFit S μ (B * S.card) ↔ ∀ a : ZMod p,
      ‖ZMod.dft (uniformLaw S) a - ZMod.dft (fun z ↦ (μ z : ℂ)) a‖ ≤ B := by
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  simp only [FourierFit, zz0v S hS, ← mul_sub, norm_mul,
    Complex.norm_natCast, mul_comm (S.card : ℝ), mul_le_mul_iff_of_pos_right hs]

lemma zz3y (U S : Finset (ZMod p)) (μ : ZMod p → ℝ) {B : ℝ}
    (hfit : FourierFit S μ B) :
    (∑ z : ZMod p, |discrepancy U S μ z| ^ 2) / (p : ℝ) ≤
      B ^ 2 * ((U.card : ℝ) / (p : ℝ)) := by
  have hU : (∑ z : ZMod p, ‖(indicator U z : ℂ)‖ ^ 2) = (U.card : ℝ) := by
    simp [indicator, apply_ite (fun w : ℂ ↦ ‖w‖ ^ 2)]
  have hD := zz2g (fun z ↦ (discrepancy U S μ z : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs] at hD
  rw [← hD, ← hU, ← zz2g, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [normalizedDFT, dft_discrepancy, mul_div_right_comm, norm_mul, mul_pow]
  change ‖normalizedDFT (indicator U) a‖ ^ 2 * _ ≤ B ^ 2 * ‖normalizedDFT (indicator U) a‖ ^ 2
  rw [mul_comm (B ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hfit (-a)) _) (sq_nonneg _)


noncomputable def exceptional (f : ZMod p → ℝ) (δ : ℝ) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun z ↦ δ < |f z|

@[simp] lemma zz4e (f : ZMod p → ℝ) (δ : ℝ) (z : ZMod p) :
    z ∈ exceptional f δ ↔ δ < |f z| := by
  classical
  simp [exceptional]

lemma zz2q (f : ZMod p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((exceptional f δ).card : ℝ) * δ ^ 2 ≤ ∑ z : ZMod p, |f z| ^ 2 := by
  calc
    _ = ∑ z ∈ exceptional f δ, δ ^ 2 := by simp
    _ ≤ ∑ z ∈ exceptional f δ, |f z| ^ 2 := by
      exact Finset.sum_le_sum fun z hz ↦
        pow_le_pow_left₀ hδ ((zz4e f δ z).mp hz).le _
    _ ≤ _ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ ↦ sq_nonneg _)


lemma zz3p (U S : Finset (ZMod p)) (μ : ZMod p → ℝ) {B δ : ℝ}
    (hfit : FourierFit S μ B) (hδ : 0 < δ) :
    ((exceptional (discrepancy U S μ) δ).card : ℝ) / (p : ℝ) ≤
      (B / δ) ^ 2 * ((U.card : ℝ) / (p : ℝ)) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have h := (div_le_div_iff_of_pos_right hp).2
    (zz2q (discrepancy U S μ) hδ.le)
  have hbound := h.trans (zz3y U S μ hfit)
  have hscaled : (((exceptional (discrepancy U S μ) δ).card : ℝ) / (p : ℝ)) * δ ^ 2 ≤
      B ^ 2 * ((U.card : ℝ) / p) := by
    rwa [div_mul_eq_mul_div]
  calc
    _ ≤ (B ^ 2 * ((U.card : ℝ) / p)) / δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ)).2 hscaled
    _ = _ := by ring

noncomputable def cutoff (r s k : ℕ) : ℝ := (0.001 : ℝ) * r * s / k

lemma zz21 (U S : Finset (ZMod p)) (μ : ZMod p → ℝ)
    {r k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 ≤ η)
    (hr : (0.099 : ℝ) ≤ (r : ℝ) / k) (hfit : FourierFit S μ (7 * η * S.card)) :
    ((exceptional (discrepancy U S μ) (cutoff r S.card k)).card : ℝ) / (p : ℝ) ≤
      (71000 * η) ^ 2 := by
  classical
  by_cases hS : S.Nonempty
  · have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hr' : 0 < (r : ℝ) := (div_pos_iff_of_pos_right hk').mp (by linarith)
    have hs' : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hδ : 0 < cutoff r S.card k := by unfold cutoff; positivity
    have hcoeff : (7 : ℝ) ≤ 71000 * (0.001 * ((r : ℝ) / k)) := by linarith
    have hratio : 7 * η * (S.card : ℝ) / cutoff r S.card k ≤ 71000 * η := by
      apply (div_le_iff₀ hδ).2
      calc
        _ = 7 * (η * (S.card : ℝ)) := by ring
        _ ≤ 71000 * (0.001 * ((r : ℝ) / k)) * (η * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hη hs'.le)
        _ = _ := by unfold cutoff; ring
    have hU : (U.card : ℝ) / (p : ℝ) ≤ 1 := by
      have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
      have hcard : U.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ U
      apply (div_le_iff₀ hp).2
      simpa using (Nat.cast_le (α := ℝ)).2 hcard
    calc
      _ ≤ (7 * η * (S.card : ℝ) / cutoff r S.card k) ^ 2 * ((U.card : ℝ) / p) :=
        zz3p U S μ hfit hδ
      _ ≤ (7 * η * (S.card : ℝ) / cutoff r S.card k) ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) hU
      _ ≤ _ := pow_le_pow_left₀ (div_nonneg (by positivity) hδ.le) hratio _
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hEmpty, exceptional, discrepancy, observed, predicted, cutoff, sq_nonneg]

lemma zz30 (U S : Finset (ZMod p)) (μ : ZMod p → ℝ)
    {r k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 ≤ η)
    (hr : (0.099 : ℝ) ≤ (r : ℝ) / k) (hfit : FourierFit S μ (7 * η * S.card)) :
    ((exceptional (discrepancy U S μ) (cutoff r S.card k)).card : ℝ) ≤
      (71000 * η) ^ 2 * (p : ℝ) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  exact (div_le_iff₀ hp).mp (zz21 U S μ hk hη hr hfit)


lemma zz3w (A₂ U S : Finset (ZMod p)) (μ : ZMod p → ℝ) {ε : ℝ}
    (hL1 : (∑ u : ZMod p, |convolution (indicator A₂) μ u - (A₂.card : ℝ) / p|) ≤ ε) :
    (S.card : ℝ) * ((A₂.card : ℝ) * U.card / p - ε) ≤ ∑ z ∈ A₂, predicted U S μ z := by
  have hdiff : (∑ u ∈ U, ((A₂.card : ℝ) / p - convolution (indicator A₂) μ u)) ≤ ε := by
    calc
      _ ≤ ∑ u ∈ U, |convolution (indicator A₂) μ u - (A₂.card : ℝ) / p| := by
        apply Finset.sum_le_sum
        intro u _
        rw [← neg_sub]
        apply neg_le_abs
      _ ≤ ∑ u : ZMod p, |convolution (indicator A₂) μ u - (A₂.card : ℝ) / p| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
      _ ≤ ε := hL1
  have hmean : (∑ _ ∈ U, (A₂.card : ℝ) / p) = (A₂.card : ℝ) * U.card / p := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_sub_distrib, hmean] at hdiff
  calc
    _ ≤ (S.card : ℝ) * ∑ u ∈ U, convolution (indicator A₂) μ u :=
      mul_le_mul_of_nonneg_left (by linarith only [hdiff]) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [predicted, zz08, ← Finset.mul_sum]
      rw [Finset.sum_comm]


noncomputable def exceptionalHits (A₂ U S : Finset (ZMod p)) (μ : ZMod p → ℝ) (r k : ℕ) :
    Finset (ZMod p) :=
  A₂ ∩ exceptional (discrepancy U S μ) (cutoff r S.card k)


lemma zz0k (A₂ U S : Finset (ZMod p))
    (μ : ZMod p → ℝ) {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hS : S.Nonempty)
    (hA₂ : A₂.card ≤ k)
    (hpred : (0.244 : ℝ) * r * S.card ≤ ∑ z ∈ A₂, predicted U S μ z)
    (hobs : (∑ z ∈ A₂, observed U S z) ≤ (0.115 : ℝ) * r * S.card)
    (hcap : (∑ z ∈ exceptionalHits A₂ U S μ r k, predicted U S μ z) ≤
      (r : ℝ) * S.card *
        (0.51 * ((exceptionalHits A₂ U S μ r k).card : ℝ) / k + 0.001)) :
    (0.244 - 0.115 - 0.001 - 0.001 : ℝ) / 0.51 ≤
      ((exceptionalHits A₂ U S μ r k).card : ℝ) / k ∧
    (0.24 : ℝ) * k < (exceptionalHits A₂ U S μ r k).card := by
  classical
  let E := exceptionalHits A₂ U S μ r k
  let δ := cutoff r S.card k
  let rs : ℝ := (r : ℝ) * S.card
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hrs : 0 < rs := by dsimp [rs]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ, cutoff]; positivity
  have hE : E ⊆ A₂ := Finset.inter_subset_left
  have hcard : ((A₂ \ E).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : A₂ \ E ⊆ A₂)).trans hA₂
  have hgood : (∑ z ∈ A₂ \ E, (predicted U S μ z - observed U S z)) ≤ (k : ℝ) * δ := by
    calc
      _ ≤ ∑ _ ∈ A₂ \ E, δ := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        obtain ⟨hzA, hzE⟩ := Finset.mem_sdiff.mp hz
        have hzδ : |discrepancy U S μ z| ≤ δ := by
          apply le_of_not_gt
          intro hzbad
          exact hzE (Finset.mem_inter.mpr ⟨hzA, (zz4e _ _ _).mpr hzbad⟩)
        have hzLower := (abs_le.mp hzδ).1
        dsimp [discrepancy] at hzLower
        linarith only [hzLower]
      _ = ((A₂ \ E).card : ℝ) * δ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hδ
  have hbad : (∑ z ∈ E, (predicted U S μ z - observed U S z)) ≤
      rs * (0.51 * (E.card : ℝ) / k + 0.001) := by
    refine (Finset.sum_le_sum fun z _ ↦ sub_le_self _ ?_).trans hcap
    exact Nat.cast_nonneg _
  have htotal : (0.244 - 0.115 : ℝ) * rs ≤
      (∑ z ∈ A₂, (predicted U S μ z - observed U S z)) := by
    rw [Finset.sum_sub_distrib]
    dsimp [rs]
    linarith only [hpred, hobs]
  rw [← Finset.sum_sdiff hE] at htotal
  have hcutoff : (k : ℝ) * δ = 0.001 * rs := by
    dsimp [δ, cutoff, rs]
    field_simp
  have hgap := htotal.trans (add_le_add hgood hbad)
  rw [hcutoff] at hgap
  have hcancel : (0.244 - 0.115 : ℝ) ≤ 0.001 + (0.51 * (E.card : ℝ) / k + 0.001) := by
    apply (mul_le_mul_iff_right₀ hrs).mp
    convert hgap using 1 <;> ring
  have hratio : (0.244 - 0.115 - 0.001 - 0.001 : ℝ) / 0.51 ≤ (E.card : ℝ) / k := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.51)]
    rw [mul_div_assoc] at hcancel
    linarith only [hcancel]
  refine ⟨hratio, (lt_div_iff₀ hk').mp ?_⟩
  exact (by norm_num : (0.24 : ℝ) < (0.244 - 0.115 - 0.001 - 0.001) / 0.51).trans_le hratio


noncomputable def smoothed (A₁ : Finset (ZMod p)) (μ : ZMod p → ℝ) (z : ZMod p) : ℝ :=
  ∑ a ∈ A₁, μ (a - z)

lemma zz3g (A₁ : Finset (ZMod p)) (μ : ZMod p → ℝ) (z : ZMod p) :
    smoothed A₁ μ z = convolution (indicator A₁) (fun t ↦ μ (-t)) z := by
  simp [smoothed, zz08, neg_sub]

omit [NeZero p] in
lemma zz2w (A₁ R S : Finset (ZMod p)) (μ : ZMod p → ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (z : ZMod p) :
    predicted (A₁ + R) S μ z ≤ (S.card : ℝ) * ∑ v ∈ R, smoothed A₁ μ (z - v) := by
  unfold predicted
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    (∑ u ∈ A₁ + R, μ (u - z)) ≤ ∑ b ∈ R ×ˢ A₁, μ (b.1 + b.2 - z) := by
      rw [add_comm A₁ R, Finset.add_def]
      exact Finset.sum_image_le_of_nonneg (fun u _ ↦ hμ (u - z))
    _ = _ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      abel

omit [NeZero p] in

lemma zz1s (A₁ A₂ R S E : Finset (ZMod p)) (μ : ZMod p → ℝ) (k : ℕ)
    (hμ : ∀ z, 0 ≤ μ z) (hE : E ⊆ A₂)
    (hcap : ∀ v ∈ R, (∑ z ∈ A₂, max (smoothed A₁ μ (z - v) - (0.51 : ℝ) / k) 0) ≤ 0.001) :
    (∑ z ∈ E, predicted (A₁ + R) S μ z) ≤
      (R.card : ℝ) * S.card * (0.51 * (E.card : ℝ) / k + 0.001) := by
  have hshift (v : ZMod p) (hv : v ∈ R) :
      (∑ z ∈ E, smoothed A₁ μ (z - v)) ≤ 0.51 * (E.card : ℝ) / k + 0.001 := by
    have hexcess : (∑ z ∈ E, max (smoothed A₁ μ (z - v) - (0.51 : ℝ) / k) 0) ≤ 0.001 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ ↦ le_max_right _ _)).trans (hcap v hv)
    calc
      _ ≤ ∑ z ∈ E, ((0.51 : ℝ) / k + max (smoothed A₁ μ (z - v) - (0.51 : ℝ) / k) 0) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hz := le_max_left (smoothed A₁ μ (z - v) - (0.51 : ℝ) / k) 0
        linarith only [hz]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hconst : (E.card : ℝ) * ((0.51 : ℝ) / k) = 0.51 * E.card / k := by ring
        rw [hconst]
        exact add_le_add le_rfl hexcess
  calc
    _ ≤ ∑ z ∈ E, (S.card : ℝ) * ∑ v ∈ R, smoothed A₁ μ (z - v) :=
      Finset.sum_le_sum fun z _ ↦ zz2w A₁ R S μ hμ z
    _ = (S.card : ℝ) * ∑ v ∈ R, ∑ z ∈ E, smoothed A₁ μ (z - v) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (S.card : ℝ) * ∑ _ ∈ R, (0.51 * (E.card : ℝ) / k + 0.001) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring


lemma zz3a (A₁ A₂ R S : Finset (ZMod p)) (μ : ZMod p → ℝ) {k : ℕ}
    (hk : 0 < k) (hR : R.Nonempty) (hS : S.Nonempty) (hA₂ : A₂.card ≤ k)
    (hμ : ∀ z, 0 ≤ μ z)
    (hpred : (0.244 : ℝ) * R.card * S.card ≤ ∑ z ∈ A₂, predicted (A₁ + R) S μ z)
    (hobs : (∑ z ∈ A₂, observed (A₁ + R) S z) ≤ (0.115 : ℝ) * R.card * S.card)
    (hcap : ∀ v ∈ R, (∑ z ∈ A₂, max (smoothed A₁ μ (z - v) - (0.51 : ℝ) / k) 0) ≤ 0.001) :
    (0.244 - 0.115 - 0.001 - 0.001 : ℝ) / 0.51 ≤
      ((exceptionalHits A₂ (A₁ + R) S μ R.card k).card : ℝ) / k ∧
    (0.24 : ℝ) * k < (exceptionalHits A₂ (A₁ + R) S μ R.card k).card := by
  apply zz0k _ _ _ _ hR.card_pos hk hS hA₂ hpred hobs
  exact zz1s A₁ A₂ R S _ μ k hμ Finset.inter_subset_left hcap

end OnePercent.Fourier

end FourierDiscrepancy



section AssemblyModel

open Finset
open scoped Pointwise Classical
namespace Green39.Assembly
noncomputable section

abbrev Points (p : ℕ) := Finset (ZMod p)
abbrev Law (p : ℕ) := ZMod p → ℝ
abbrev Sample (p : ℕ) := Points p × Points p
abbrev W (p : ℕ) := Points p × Points p × Law p
abbrev half (k : ℕ) := k / 2
abbrev rest (k : ℕ) := k - k / 2
abbrev rSize (k : ℕ) := k / 10
abbrev sMax (k : ℕ) := k / 1000
def x (p i : ℕ) := Transcripts.level (Real.log ((p : ℝ) / p.sqrt)) i
def eta (x : ℝ) := Real.exp (-1000 - 0.22 * x)

structure Catalog (p : ℕ) where
  stages : ℕ
  containers : ℕ → Finset (Points p)
  laws : ℕ → Finset (Law p)

variable {p : ℕ} [NeZero p]
open OnePercent.Fourier



structure StageSpec (C : Catalog p) : Prop where
  initial : univ ∈ C.containers 0
  active : ∀ i < C.stages, 5000 < x p i
  stop : x p C.stages ≤ 5000
  containerSize : ∀ i ≤ C.stages, ∀ P ∈ C.containers i,
    (P.card : ℝ) ≤ p.sqrt * Real.exp (x p i)
  capped : ∀ i < C.stages, ∀ μ ∈ C.laws i, (∀ z, 0 ≤ μ z) ∧
    (∑ z, μ z) = 1 ∧ ∀ z, μ z ≤ 2 / (10 ^ 24 * (p.sqrt : ℝ))
  stageChoice : ∀ i < C.stages, ∀ P ∈ C.containers i, ∀ V ⊆ P,
    (0.11 : ℝ) * p.sqrt ≤ (V.card : ℝ) → (V.card : ℝ) ≤ 2 * p.sqrt →
    (∃ F ⊆ V, (p.sqrt : ℝ) * Transcripts.lossRate (x p i) ≤ (F.card : ℝ) ∧
      ∃ μ ∈ C.laws i, FourierFit F μ (5 * eta (x p i) * F.card)) ∨
    ∃ Q ∈ C.containers (i+1), ((V \ Q).card : ℝ) ≤
      p.sqrt * Transcripts.lossRate (x p i)

def witnesses (C : Catalog p) (i : ℕ) : Finset (W p) :=
  (C.containers i).biUnion fun P =>
    ((P.powersetCard (rSize p.sqrt)) ×ˢ
      ((P.powerset.filter fun S => S.Nonempty ∧ S.card ≤ sMax p.sqrt) ×ˢ C.laws i)).filter
      fun w => FourierFit w.2.1 w.2.2 (7 * eta (x p i) * w.2.1.card)

def hits (w : W p) (q : Sample p) : Prop :=
  (0.24 : ℝ) * p.sqrt ≤
    (exceptionalHits q.2 (q.1 + w.1) w.2.1 w.2.2 w.1.card p.sqrt).card

def typical (μ : Law p) (q : Sample p) : Prop :=
  (∑ u, |convolution (indicator q.2) μ u - (q.2.card : ℝ) / p|) ≤
    (0.00000001 : ℝ) * p.sqrt ∧
  ∀ v, (∑ z ∈ q.2, max (smoothed q.1 μ (z-v) - 0.51 / p.sqrt) 0) ≤ 0.001

theorem numerical {k : ℕ} (hk : 100000 ≤ k) (hp : p < (k+1)^2) :
    (p : ℝ) ≤ 1.0001 * k^2 ∧
    (0.0999 : ℝ) * k ≤ (rSize k : ℝ) ∧
    (0.244 : ℝ) * rSize k ≤
      (rest k : ℝ) * ((half k : ℝ) - 0.0114*k) * rSize k / p - 0.00000001*k := by
  have hk' : (100000 : ℝ) ≤ k := by exact_mod_cast hk
  have hp' : (p : ℝ) < ((k : ℝ)+1)^2 := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hk2 : (100000 : ℝ) * k ≤ (k : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (Nat.cast_nonneg k)]
  have hpc : (p : ℝ) ≤ 1.0001 * k^2 := by nlinarith
  have hr : (k : ℝ) ≤ 10*(rSize k : ℝ)+9 := by exact_mod_cast (show k ≤ 10*rSize k+9 by dsimp [rSize]; omega)
  have hr' : (0.0999 : ℝ)*k ≤ (rSize k : ℝ) := by linarith
  refine ⟨hpc, hr', ?_⟩
  have h1 : (k : ℝ) ≤ 2*(half k : ℝ)+1 := by exact_mod_cast (show k ≤ 2*half k+1 by dsimp [half]; omega)
  have h2 : (k : ℝ) ≤ 2*(rest k : ℝ) := by exact_mod_cast (show k ≤ 2*rest k by dsimp [rest]; omega)
  have hmul := mul_le_mul (show (0.5:ℝ)*k ≤ rest k by linarith)
    (show (0.48859:ℝ)*k ≤ (half k : ℝ) - 0.0114*k by linarith)
    (by positivity) (Nat.cast_nonneg _)
  have hmul' : (0.2441:ℝ)*p ≤ (rest k : ℝ)*((half k : ℝ)-0.0114*k) := by nlinarith
  have htimes := mul_le_mul_of_nonneg_right hmul' (Nat.cast_nonneg (rSize k))
  have hdiv : (0.2441:ℝ)*rSize k ≤ (rest k : ℝ)*((half k : ℝ)-0.0114*k)*rSize k/p := by
    apply (le_div_iff₀ hp0).mpr
    linarith only [htimes]
  linarith


theorem iterate {C : Catalog p} (spec : StageSpec C) (G : Points p)
    (_hk : 0 < p.sqrt) (hstart : (p.sqrt : ℝ)/9 ≤ G.card)
    (hsize : (G.card : ℝ) ≤ 2*p.sqrt) :
    (∃ i < C.stages, ∃ P ∈ C.containers i, ∃ V ⊆ P, V ⊆ G ∧
      (0.11 : ℝ)*p.sqrt ≤ V.card ∧ ∃ F ⊆ V,
      (p.sqrt : ℝ)*Transcripts.lossRate (x p i) ≤ F.card ∧
      ∃ μ ∈ C.laws i, FourierFit F μ (5*eta (x p i)*F.card)) ∨
    ∃ P ∈ C.containers C.stages, (0.11 : ℝ)*p.sqrt ≤ (G ∩ P).card := by
  classical
  by_cases hf : ∃ i < C.stages, ∃ P ∈ C.containers i, ∃ V ⊆ P, V ⊆ G ∧
      (0.11 : ℝ)*p.sqrt ≤ V.card ∧ ∃ F ⊆ V,
      (p.sqrt : ℝ)*Transcripts.lossRate (x p i) ≤ F.card ∧
      ∃ μ ∈ C.laws i, FourierFit F μ (5*eta (x p i)*F.card)
  · exact Or.inl hf
  right
  let loss (j : ℕ) := ∑ i ∈ range j, Transcripts.lossRate (x p i)
  have margin (j : ℕ) (hj : j ≤ C.stages) :
      (0.11:ℝ)*p.sqrt ≤ (G.card : ℝ) - p.sqrt * loss j := by
    have h : loss j ≤ 4/(3*(5000:ℝ)^2) := by
      cases j with
      | zero => norm_num [loss]
      | succ i => exact (Transcripts.sum_lossRate_lt (spec.active i (by omega))).le
    have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg p.sqrt)
    linarith
  have path (j : ℕ) (hj : j ≤ C.stages) : ∃ P ∈ C.containers j,
      (G.card : ℝ) - p.sqrt * loss j ≤ (G ∩ P).card := by
    induction j with
    | zero => exact ⟨univ, spec.initial, by simp [loss]⟩
    | succ i ih =>
      obtain ⟨P,hP,hV⟩ := ih (by omega)
      let V := G ∩ P
      have hG : V ⊆ G := inter_subset_left
      have hVP : V ⊆ P := inter_subset_right
      have hbig := (margin i (by omega)).trans hV
      rcases spec.stageChoice i (by omega) P hP V hVP hbig
          ((Nat.cast_le.mpr (card_le_card hG)).trans hsize) with hfit | ⟨Q,hQ,hcut⟩
      · exact (hf ⟨i,by omega,P,hP,V,hVP,hG,hbig,hfit⟩).elim
      · refine ⟨Q,hQ,?_⟩
        have he := card_sdiff_add_card_inter V Q
        have he' : ((V \ Q).card : ℝ) + (V ∩ Q).card = V.card := by exact_mod_cast he
        have hle : ((V ∩ Q).card : ℝ) ≤ (G ∩ Q).card :=
          Nat.cast_le.mpr (card_le_card (inter_subset_inter_right hG))
        have hl : loss (i+1) = loss i + Transcripts.lossRate (x p i) := sum_range_succ _ _
        change _ ≤ (V.card : ℝ) at hV
        rw [hl]
        linarith
  obtain ⟨P,hP,h⟩ := path _ le_rfl
  exact ⟨P,hP,(margin _ le_rfl).trans h⟩

end
end Green39.Assembly

end AssemblyModel



section SliceConcentration









open MeasureTheory
open scoped BigOperators Classical


namespace Green39.Concentration

noncomputable section

variable {α : Type*} [DecidableEq α]


def mean (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ a ∈ s, f a) / s.card


def sliceMean (s : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  mean (s.powersetCard k) f



def ExchangeLipschitz (s : Finset α) (k : ℕ) (f : Finset α → ℝ) (L : ℝ) : Prop :=
  ∀ A ∈ s.powersetCard k, ∀ B ∈ s.powersetCard k,
    (A \ B).card ≤ 1 → |f A - f B| ≤ L

theorem zz12 {s A : Finset α} {k : ℕ} {x : α} (hx : x ∈ s)
    (hA : A ∈ (s.erase x).powersetCard k) :
    insert x A ∈ s.powersetCard (k + 1) := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
  have hnot : x ∉ A := fun h ↦ Finset.notMem_erase x s (hsub h)
  exact Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset_iff.mpr ⟨hx, hsub.trans (Finset.erase_subset _ _)⟩,
      by rw [Finset.card_insert_of_notMem hnot, hcard]⟩


theorem ExchangeLipschitz.insert {s : Finset α} {k : ℕ} {f : Finset α → ℝ} {L : ℝ}
    (hf : ExchangeLipschitz s (k + 1) f L) {x : α} (hx : x ∈ s) :
    ExchangeLipschitz (s.erase x) k (fun A ↦ f (insert x A)) L := by
  intro A hA B hB hd
  apply hf _ (zz12 hx hA) _ (zz12 hx hB)
  refine (Finset.card_le_card ?_).trans hd
  intro z hz
  simp only [Finset.mem_sdiff, Finset.mem_insert] at hz ⊢
  tauto

theorem zz23 (s : Finset α) (k : ℕ) (f : Finset α → ℝ)
    {x : α} (hx : x ∈ s) :
    ∑ A ∈ (s.erase x).powersetCard k, f (insert x A) =
      ∑ B ∈ (s.powersetCard (k + 1)).filter (fun B ↦ x ∈ B), f B := by
  refine Finset.sum_bij (fun A _ ↦ insert x A) (fun A hA ↦ ?_) (fun A hA B hB h ↦ ?_)
    (fun B hB ↦ ?_) (fun _ _ ↦ rfl)
  · simp [zz12 hx hA]
  · have erase_insert (C : Finset α) (hC : C ∈ (s.erase x).powersetCard k) :
        (insert x C).erase x = C :=
      Finset.erase_insert <| fun hxC ↦ Finset.notMem_erase x s ((Finset.mem_powersetCard.mp hC).1 hxC)
    simpa only [erase_insert A hA, erase_insert B hB] using congrArg (fun C ↦ C.erase x) h
  · obtain ⟨hB, hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
    refine ⟨B.erase x, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hxB⟩
    · exact Finset.erase_subset_erase _ hsub
    · rw [Finset.card_erase_of_mem hxB, hcard, Nat.add_sub_cancel]

theorem zz4c (s : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (∑ x ∈ s, ∑ A ∈ (s.erase x).powersetCard k, f (insert x A)) =
      (k + 1 : ℝ) * ∑ B ∈ s.powersetCard (k + 1), f B := by
  calc
    _ = ∑ x ∈ s, ∑ B ∈ s.powersetCard (k + 1), if x ∈ B then f B else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [zz23 s k f hx, Finset.sum_filter]
    _ = ∑ B ∈ s.powersetCard (k + 1), ∑ x ∈ s, if x ∈ B then f B else 0 :=
      Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
      have hfilter : s.filter (fun x ↦ x ∈ B) = B := by
        ext x
        exact Finset.mem_filter.trans ⟨And.right, fun hx ↦ ⟨hsub hx, hx⟩⟩
      rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add,
        Nat.cast_one]



theorem zz4t (s : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    sliceMean s (k + 1) f =
      mean s (fun x ↦ sliceMean (s.erase x) k (fun A ↦ f (insert x A))) := by
  let d := (s.card - 1).choose k
  have hcard (x : α) (hx : x ∈ s) : ((s.erase x).powersetCard k).card = d := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  have hcounts : (s.card : ℝ) * d = (k + 1 : ℝ) * (s.powersetCard (k + 1)).card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using
      calc
        (s.card : ℝ) * d = ∑ x ∈ s, (∑ _A ∈ (s.erase x).powersetCard k, (1 : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          calc
            _ = ∑ _x ∈ s, (d : ℝ) := by simp [nsmul_eq_mul]
            _ = _ := Finset.sum_congr rfl (fun x hx ↦ by rw [hcard x hx])
        _ = _ := zz4c s k (fun _ ↦ 1)
  unfold sliceMean mean
  have hsum :
      (∑ x ∈ s, (∑ A ∈ (s.erase x).powersetCard k, f (insert x A)) /
        ((s.erase x).powersetCard k).card) =
      (∑ x ∈ s, ∑ A ∈ (s.erase x).powersetCard k, f (insert x A)) / d := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun x hx ↦ by rw [hcard x hx])
  rw [hsum, zz4c, div_div, mul_comm (d : ℝ), hcounts, mul_div_mul_left _ _ (by positivity)]

theorem zz0f (s : Finset α) (k : ℕ)
    (f : Finset α → ℝ) {x : α} (hx : x ∈ s) :
    sliceMean (s.erase x) k (fun A ↦ f (insert x A)) =
      mean ((s.powersetCard (k + 1)).filter (fun B ↦ x ∈ B)) f := by
  have hcard :
      (((s.erase x).powersetCard k).card : ℝ) =
        (((s.powersetCard (k + 1)).filter (fun B ↦ x ∈ B)).card : ℝ) := by
    simpa using zz23 s k (fun _ ↦ 1) hx
  unfold sliceMean mean
  rw [zz23 s k f hx, hcard]

def swapSet (x y : α) (A : Finset α) : Finset α :=
  A.map (Equiv.swap x y).toEmbedding

theorem mem_swapSet {x y z : α} {A : Finset α} :
    z ∈ swapSet x y A ↔ Equiv.swap x y z ∈ A := by
  rw [swapSet, Finset.mem_map]
  exact ⟨fun ⟨a, ha, haz⟩ ↦ by
    change Equiv.swap x y a = z at haz
    simpa [← haz] using ha,
    fun hz ↦ ⟨Equiv.swap x y z, hz, Equiv.swap_apply_self _ _ _⟩⟩

theorem zz4b (x y : α) (A : Finset α) :
    swapSet x y (swapSet x y A) = A := by
  ext z
  simp only [mem_swapSet, Equiv.swap_apply_self]

theorem swap_mem {s : Finset α} {x y z : α}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) : Equiv.swap x y z ∈ s := by
  by_cases hzx : z = x
  · simpa [hzx] using hy
  by_cases hzy : z = y
  · simpa [hzy] using hx
  simpa [Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz

theorem zz1d {s A : Finset α} {k : ℕ} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s)
    (hA : A ∈ (s.powersetCard k).filter (fun B ↦ x ∈ B)) :
    swapSet x y A ∈ (s.powersetCard k).filter (fun B ↦ y ∈ B) := by
  obtain ⟨hA, hxA⟩ := Finset.mem_filter.mp hA
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    have hm := swap_mem hx hy (hsub (mem_swapSet.mp hz))
    simpa only [Equiv.swap_apply_self] using hm
  · simpa [swapSet] using hcard
  · simpa only [mem_swapSet, Equiv.swap_apply_right] using hxA

theorem zz32 {x y : α} {A : Finset α} (hx : x ∈ A) :
    (A \ swapSet x y A).card ≤ 1 := by
  have hsub : A \ swapSet x y A ⊆ {x} := by
    intro z hz
    obtain ⟨hzA, hzswap⟩ := Finset.mem_sdiff.mp hz
    by_contra hzx
    have hne : z ≠ x := by simpa using hzx
    apply hzswap
    rw [mem_swapSet]
    by_cases hzy : z = y
    · simpa [hzy] using hx
    simpa [Equiv.swap_apply_of_ne_of_ne hne hzy] using hzA
  simpa using Finset.card_le_card hsub

theorem abs_mean_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {L : ℝ} (hf : ∀ x ∈ s, |f x| ≤ L) : |mean s f| ≤ L := by
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  rw [mean, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, L := Finset.sum_le_sum hf
    _ = _ := by simp [nsmul_eq_mul, mul_comm]



theorem zz2f {s : Finset α} {k : ℕ} {f : Finset α → ℝ} {L : ℝ}
    (hk : k + 1 ≤ s.card) (hf : ExchangeLipschitz s (k + 1) f L)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    |sliceMean (s.erase x) k (fun A ↦ f (insert x A)) -
      sliceMean (s.erase y) k (fun A ↦ f (insert y A))| ≤ L := by
  rw [zz0f s k f hx, zz0f s k f hy]
  let S := (s.powersetCard (k + 1)).filter (fun B ↦ x ∈ B)
  let T := (s.powersetCard (k + 1)).filter (fun B ↦ y ∈ B)
  change |mean S f - mean T f| ≤ L
  have hS : S.Nonempty := by
    have hle : k ≤ (s.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨A, hA⟩ := Finset.powersetCard_nonempty.mpr hle
    exact ⟨insert x A, Finset.mem_filter.mpr ⟨zz12 hx hA, Finset.mem_insert_self _ _⟩⟩
  have sum_swap (g : Finset α → ℝ) : ∑ A ∈ S, g (swapSet x y A) = ∑ B ∈ T, g B := by
    refine Finset.sum_bij (fun A _ ↦ swapSet x y A) (fun A hA ↦ zz1d hx hy hA)
      (fun A _ B _ h ↦ ?_) (fun B hB ↦ ?_) (fun _ _ ↦ rfl)
    · simpa only [zz4b] using congrArg (swapSet x y) h
    · have hs : swapSet x y B = swapSet y x B := by simp [swapSet, Equiv.swap_comm x y]
      exact ⟨swapSet x y B, hs.symm ▸ zz1d hy hx hB, zz4b x y B⟩
  have hcard : (S.card : ℝ) = (T.card : ℝ) := by
    simpa using sum_swap (fun _ ↦ 1)
  have hdiff : mean S f - mean T f = mean S (fun A ↦ f A - f (swapSet x y A)) := by
    rw [mean, mean, mean, Finset.sum_sub_distrib, sum_swap, hcard, sub_div]
  rw [hdiff]
  apply abs_mean_le hS
  intro A hA
  obtain ⟨hAA, hxA⟩ := Finset.mem_filter.mp hA
  exact hf A hAA _ (Finset.mem_filter.mp (zz1d hx hy hA)).1
    (zz32 (y := y) hxA)

theorem mean_congr {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ x ∈ s, f x = g x) : mean s f = mean s g := by
  unfold mean
  rw [Finset.sum_congr rfl h]

theorem mean_mono {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : mean s f ≤ mean s g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    mean s (fun _ ↦ c) = c := by
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  rw [mean, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hpos.ne']

theorem zz4u {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℝ) :
    mean s (fun x ↦ a * f x) = a * mean s f := by
  rw [mean, ← Finset.mul_sum, mul_div_assoc, mean]

theorem mean_sub {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    mean s (fun x ↦ f x - g x) = mean s f - mean s g := by
  unfold mean
  rw [Finset.sum_sub_distrib, sub_div]

theorem abs_sub_mean_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {L : ℝ} {x : ι} (hx : x ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, |f a - f b| ≤ L) : |f x - mean s f| ≤ L := by
  rw [← mean_const hs (f x), ← mean_sub]
  exact abs_mean_le hs (h x hx)

theorem zz4o {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ s, |f x - mean s f| ≤ L) (t : ℝ) :
    mean s (fun x ↦ Real.exp (t * (f x - mean s f))) ≤ Real.exp (L ^ 2 * t ^ 2 / 2) := by
  let : MeasurableSpace ↥s := ⊤
  let : Nonempty ↥s := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨⟨x, hx⟩⟩
  let p : PMF ↥s := PMF.ofFintype
    (fun _ => (Fintype.card ↥s : ENNReal)⁻¹)
    (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel
        (by exact_mod_cast (Fintype.card_ne_zero (α := ↥s))) (by simp))
  have integral_mean (g : ι → ℝ) :
      (∫ x : ↥s, g x ∂p.toMeasure) = mean s g := by
    rw [PMF.integral_eq_sum]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_coe, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_subtype s (fun _ ↦ Iff.rfl), mean, div_eq_mul_inv, mul_comm]
  let X : ↥s → ℝ := fun x ↦ f x - mean s f
  have hmeas : AEMeasurable X p.toMeasure := Measurable.of_discrete.aemeasurable
  have hbound : ∀ᵐ x ∂p.toMeasure, X x ∈ Set.Icc (-L) L :=
    Filter.Eventually.of_forall (fun x ↦ abs_le.mp (hf x x.2))
  have hzero : (∫ x, X x ∂p.toMeasure) = 0 := by
    change (∫ x : ↥s, (f x - mean s f) ∂p.toMeasure) = 0
    rw [integral_mean (fun x ↦ f x - mean s f), mean_sub, mean_const hs, sub_self]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hmeas hbound hzero).mgf_le t
  change (∫ x : ↥s, Real.exp (t * (f x - mean s f)) ∂p.toMeasure) ≤ _ at h
  rw [integral_mean (fun x ↦ Real.exp (t * (f x - mean s f)))] at h
  have hwidth : (↑‖L - -L‖₊ : ℝ) / 2 = L := by
    change ‖L - -L‖ / 2 = L
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    ring
  simpa only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hwidth] using h



theorem zz2v {s : Finset α} {k : ℕ} {f : Finset α → ℝ} {L : ℝ}
    (hk : k ≤ s.card) (hf : ExchangeLipschitz s k f L) (hL : 0 ≤ L) (t : ℝ) :
    sliceMean s k (fun A ↦ Real.exp (t * (f A - sliceMean s k f))) ≤
      Real.exp ((k : ℝ) * L ^ 2 * t ^ 2 / 2) := by
  induction k generalizing s f with
  | zero => simp [sliceMean, mean, Finset.powersetCard_zero]
  | succ k ih =>
      let g : α → ℝ := fun x ↦ sliceMean (s.erase x) k (fun A ↦ f (insert x A))
      let m := sliceMean s (k + 1) f
      have hs : s.Nonempty := Finset.card_pos.mp (by omega)
      have hm : m = mean s g := zz4t s k f
      have hg (x : α) (hx : x ∈ s) : |g x - mean s g| ≤ L :=
        abs_sub_mean_le hs hx (fun _ ha _ hb ↦ zz2f hk hf ha hb)
      let C := Real.exp ((k : ℝ) * L ^ 2 * t ^ 2 / 2)
      rw [zz4t]
      change mean s (fun x ↦ sliceMean (s.erase x) k
        (fun A ↦ Real.exp (t * (f (insert x A) - m)))) ≤ _
      calc
        _ = mean s (fun x ↦
            Real.exp (t * (g x - m)) * sliceMean (s.erase x) k
              (fun A ↦ Real.exp (t * (f (insert x A) - g x)))) := by
          apply mean_congr
          intro x _
          unfold sliceMean
          rw [← zz4u]
          apply mean_congr
          intro A _
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ mean s (fun x ↦ C * Real.exp (t * (g x - m))) := by
          apply mean_mono
          intro x hx
          have hcard : k ≤ (s.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (ih hcard (hf.insert hx)) (Real.exp_nonneg _)
        _ = C * mean s (fun x ↦ Real.exp (t * (g x - mean s g))) := by
          rw [hm, zz4u]
        _ ≤ C * Real.exp (L ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (zz4o hs hL hg t) (Real.exp_nonneg _)
        _ = _ := by
          dsimp only [C]
          rw [← Real.exp_add, Nat.cast_succ]
          congr 1
          ring


def sliceProbability (s : Finset α) (k : ℕ) (E : Finset α → Prop) : ℝ :=
  (((s.powersetCard k).filter E).card : ℝ) / (s.powersetCard k).card

omit [DecidableEq α] in
theorem zz3h (s : Finset α) {k : ℕ} (hk : k ≤ s.card)
    (E : Finset α → Prop) : sliceProbability s k E ≤ 1 := by
  have hpos : 0 < ((s.powersetCard k).card : ℝ) := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr hk).card_pos
  rw [sliceProbability, div_le_one₀ hpos]
  exact_mod_cast Finset.card_filter_le _ _

theorem sliceProbability_or_le (s : Finset α) (k : ℕ) (E F : Finset α → Prop) :
    sliceProbability s k (fun A ↦ E A ∨ F A) ≤
      sliceProbability s k E + sliceProbability s k F := by
  let S := s.powersetCard k
  let events (P : Finset α → Prop) := S.filter P
  change ((events (fun A ↦ E A ∨ F A)).card : ℝ) / S.card ≤
    (events E).card / (S.card : ℝ) + (events F).card / (S.card : ℝ)
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have mem_events (P : Finset α → Prop) (A : Finset α) :
      A ∈ events P ↔ A ∈ S ∧ P A := Finset.mem_filter
  have hsub : events (fun A ↦ E A ∨ F A) ⊆ events E ∪ events F := by
    intro A hA
    obtain ⟨hA, hE | hF⟩ := (mem_events (fun B ↦ E B ∨ F B) A).mp hA
    · exact Finset.mem_union_left _ ((mem_events E A).mpr ⟨hA, hE⟩)
    · exact Finset.mem_union_right _ ((mem_events F A).mpr ⟨hA, hF⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

omit [DecidableEq α] in
theorem zz2c (s : Finset α) (k : ℕ)
    (X : Finset α → ℝ) (u t : ℝ) (ht : 0 ≤ t) :
    sliceProbability s k (fun A ↦ u ≤ X A) * Real.exp (t * u) ≤
      sliceMean s k (fun A ↦ Real.exp (t * X A)) := by
  rw [sliceProbability, sliceMean, mean, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _A ∈ (s.powersetCard k).filter (fun A ↦ u ≤ X A), Real.exp (t * u) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ (s.powersetCard k).filter (fun A ↦ u ≤ X A), Real.exp (t * X A) := by
      apply Finset.sum_le_sum
      intro A hA
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hA).2 ht)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ Real.exp_nonneg _)


theorem zz05 {s : Finset α} {k : ℕ} {f : Finset α → ℝ} {L u : ℝ}
    (hk : k ≤ s.card) (hf : ExchangeLipschitz s k f L) (hL : 0 ≤ L) (hu : 0 ≤ u) :
    sliceProbability s k (fun A ↦ u ≤ f A - sliceMean s k f) ≤
      Real.exp (-u ^ 2 / (2 * (k : ℝ) * L ^ 2)) := by
  let v := (k : ℝ) * L ^ 2
  have hden : 2 * (k : ℝ) * L ^ 2 = 2 * v := by dsimp [v]; ring
  rw [hden]
  by_cases hv : v = 0
  · simpa [hv] using zz3h s hk (fun A ↦ u ≤ f A - sliceMean s k f)
  have hvpos : 0 < v := lt_of_le_of_ne (by dsimp [v]; positivity) (Ne.symm hv)
  let t := u / v
  have ht : 0 ≤ t := div_nonneg hu hvpos.le
  have hmarkov := zz2c s k (fun A ↦ f A - sliceMean s k f) u t ht
  have hmgf := zz2v hk hf hL t
  calc
    _ ≤ Real.exp (v * t ^ 2 / 2) / Real.exp (t * u) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      field_simp [hv]
      ring

omit [DecidableEq α] in
theorem sliceMean_neg (s : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    sliceMean s k (fun A ↦ -f A) = -sliceMean s k f := by
  simp [sliceMean, mean, Finset.sum_neg_distrib, neg_div]


theorem zz1i {s : Finset α} {k : ℕ} {f : Finset α → ℝ} {L u : ℝ}
    (hk : k ≤ s.card) (hf : ExchangeLipschitz s k f L) (hL : 0 ≤ L) (hu : 0 ≤ u) :
    sliceProbability s k (fun A ↦ u ≤ sliceMean s k f - f A) ≤
      Real.exp (-u ^ 2 / (2 * (k : ℝ) * L ^ 2)) := by
  have hneg : ExchangeLipschitz s k (fun A ↦ -f A) L := by
    intro A hA B hB hAB
    change |-f A - -f B| ≤ L
    rw [show -f A - -f B = -(f A - f B) by ring, abs_neg]
    exact hf A hA B hB hAB
  simpa only [sliceMean_neg, neg_sub_neg] using zz05 hk hneg hL hu


theorem zz2o {s : Finset α} {k : ℕ} {f : Finset α → ℝ} {L u : ℝ}
    (hk : k ≤ s.card) (hf : ExchangeLipschitz s k f L) (hL : 0 ≤ L) (hu : 0 ≤ u) :
    sliceProbability s k (fun A ↦ u ≤ |f A - sliceMean s k f|) ≤
      2 * Real.exp (-u ^ 2 / (2 * (k : ℝ) * L ^ 2)) := by
  let m := sliceMean s k f
  have hE : (fun A : Finset α ↦ u ≤ |f A - m|) =
      (fun A ↦ u ≤ f A - m ∨ u ≤ m - f A) := by
    funext A
    exact propext (by rw [abs_eq_max_neg, le_max_iff, neg_sub])
  change sliceProbability s k (fun A ↦ u ≤ |f A - m|) ≤ _
  rw [hE]
  calc
    _ ≤ sliceProbability s k (fun A ↦ u ≤ f A - m) +
        sliceProbability s k (fun A ↦ u ≤ m - f A) := sliceProbability_or_le s k _ _
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (zz05 hk hf hL hu) (zz1i hk hf hL hu)


end

end Green39.Concentration

end SliceConcentration



section SplitLaws








open Finset
open scoped BigOperators Classical


namespace Green39.Split

open Concentration

noncomputable section

variable {α : Type*} [DecidableEq α]


def orderedPairs (s : Finset α) (k₁ k₂ : ℕ) : Finset (Finset α × Finset α) :=
  (s.powersetCard k₁ ×ˢ s.powersetCard k₂).filter fun q ↦ Disjoint q.1 q.2

@[simp] theorem mem_orderedPairs {s : Finset α} {k₁ k₂ : ℕ} {q : Finset α × Finset α} :
    q ∈ orderedPairs s k₁ k₂ ↔
      q.1 ⊆ s ∧ q.1.card = k₁ ∧ q.2 ⊆ s ∧ q.2.card = k₂ ∧ Disjoint q.1 q.2 := by
  simp only [orderedPairs, mem_filter, mem_product, mem_powersetCard]
  tauto


def probability {β : Type*} (S : Finset β) (E : β → Prop) : ℝ :=
  ((S.filter E).card : ℝ) / S.card

omit [DecidableEq α] in
theorem zz0b {S : Finset α} {E F : α → Prop}
    (h : ∀ x ∈ S, E x → F x) :
    probability S E ≤ probability S F := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show S.filter E ⊆ S.filter F from fun x hx ↦
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩)

omit [DecidableEq α] in
theorem zz00 (s : Finset α) (k : ℕ) (E : Finset α → Prop) :
    sliceProbability s k E = probability (s.powersetCard k) E := rfl

theorem zz1j {s : Finset α} {k₁ k₂ : ℕ} {q : Finset α × Finset α}
    (hq : q ∈ orderedPairs s k₁ k₂) : q.1 ∪ q.2 ∈ s.powersetCard (k₁ + k₂) := by
  obtain ⟨h₁, hc₁, h₂, hc₂, hd⟩ := mem_orderedPairs.mp hq
  exact mem_powersetCard.mpr ⟨union_subset h₁ h₂, by rw [card_union_of_disjoint hd, hc₁, hc₂]⟩


theorem zz2m {s A₁ : Finset α} {k₁ k₂ : ℕ} (hA₁ : A₁ ∈ s.powersetCard k₁)
    (E : Finset α × Finset α → Prop) :
    (((orderedPairs s k₁ k₂).filter E).filter fun q ↦ q.1 = A₁).card =
      (((s \ A₁).powersetCard k₂).filter fun A₂ ↦ E (A₁, A₂)).card := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA₁
  refine card_bij' (fun q _ ↦ q.2) (fun A₂ _ ↦ (A₁, A₂)) ?_ ?_ ?_ ?_
  · rintro ⟨B, C⟩ hq
    simp only [mem_filter, mem_orderedPairs, mem_powersetCard] at hq ⊢
    obtain ⟨⟨⟨_, _, hC, hsize, hd⟩, he⟩, rfl⟩ := hq
    refine ⟨⟨?_, hsize⟩, he⟩
    exact fun x hx ↦ mem_sdiff.mpr ⟨hC hx, fun hx' ↦ disjoint_left.mp hd hx' hx⟩
  · intro C hC
    simp only [mem_filter, mem_powersetCard] at hC
    obtain ⟨⟨hC, hc⟩, he⟩ := hC
    simp only [mem_filter, mem_orderedPairs]
    exact ⟨⟨⟨hsub, hcard, hC.trans sdiff_subset, hc, disjoint_left.mpr
      (fun _ hx hx' ↦ (mem_sdiff.mp (hC hx')).2 hx)⟩, he⟩, trivial⟩
  · rintro ⟨B, C⟩ hq
    have heq : B = A₁ := (mem_filter.mp hq).2
    simp [heq]
  · intro C _
    rfl


theorem zz2l {s A : Finset α} {k₁ k₂ : ℕ} (hA : A ∈ s.powersetCard (k₁ + k₂))
    (E : Finset α × Finset α → Prop) :
    (((orderedPairs s k₁ k₂).filter E).filter fun q ↦ q.1 ∪ q.2 = A).card =
      ((A.powersetCard k₁).filter fun A₁ ↦ E (A₁, A \ A₁)).card := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
  refine card_bij' (fun q _ ↦ q.1) (fun B _ ↦ (B, A \ B)) ?_ ?_ ?_ ?_
  · rintro ⟨B, C⟩ hq
    simp only [mem_filter, mem_orderedPairs, mem_powersetCard] at hq ⊢
    obtain ⟨⟨⟨_, hc, _, _, hd⟩, he⟩, rfl⟩ := hq
    exact ⟨⟨subset_union_left, hc⟩, by rwa [union_sdiff_cancel_left hd]⟩
  · intro B hB
    obtain ⟨⟨hB, hc⟩, he⟩ := (show (B ⊆ A ∧ B.card = k₁) ∧ E (B, A \ B) from
      ⟨mem_powersetCard.mp (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩)
    simp only [mem_filter, mem_orderedPairs]
    refine ⟨⟨⟨hB.trans hsub, hc, sdiff_subset.trans hsub, ?_,
        disjoint_left.mpr (fun _ hx hx' ↦ (mem_sdiff.mp hx').2 hx)⟩, he⟩, ?_⟩
    · rw [card_sdiff_of_subset hB, hcard, hc]
      omega
    · exact sup_sdiff_cancel_right hB
  · rintro ⟨B, C⟩ hq
    simp only [mem_filter, mem_orderedPairs] at hq
    obtain ⟨⟨⟨_, _, _, _, hd⟩, _⟩, hUnion⟩ := hq
    rw [← hUnion, union_sdiff_cancel_left hd]
  · intro B _
    rfl


theorem zz1r {s A₁ : Finset α} {k₁ k₂ : ℕ} (hA₁ : A₁ ∈ s.powersetCard k₁)
    (E : Finset α × Finset α → Prop) :
    probability ((orderedPairs s k₁ k₂).filter fun q ↦ q.1 = A₁) E =
      sliceProbability (s \ A₁) k₂ (fun A₂ ↦ E (A₁, A₂)) := by
  unfold probability sliceProbability
  rw [filter_comm, zz2m hA₁, ← filter_true (orderedPairs s k₁ k₂),
    zz2m hA₁, filter_true]


theorem conditional_union {s A : Finset α} {k₁ k₂ : ℕ} (hA : A ∈ s.powersetCard (k₁ + k₂))
    (E : Finset α × Finset α → Prop) :
    probability ((orderedPairs s k₁ k₂).filter fun q ↦ q.1 ∪ q.2 = A) E =
      sliceProbability A k₁ (fun A₁ ↦ E (A₁, A \ A₁)) := by
  unfold probability sliceProbability
  rw [filter_comm, zz2l hA, ← filter_true (orderedPairs s k₁ k₂),
    zz2l hA, filter_true]

theorem zz0r {β γ : Type*} [DecidableEq γ]
    {S : Finset β} {T : Finset γ} {f : β → γ} {d : ℕ}
    (hmaps : ∀ x ∈ S, f x ∈ T) (hsize : ∀ y ∈ T, (S.filter fun x ↦ f x = y).card = d)
    (E : β → Prop) :
    probability S E = mean T (fun y ↦ probability (S.filter fun x ↦ f x = y) E) := by
  have htotal : S.card = T.card * d := calc
    S.card = ∑ y ∈ T, (S.filter fun x ↦ f x = y).card := card_eq_sum_card_fiberwise hmaps
    _ = ∑ _y ∈ T, d := sum_congr rfl hsize
    _ = T.card * d := by simp
  have hevent : (S.filter E).card =
      ∑ y ∈ T, ((S.filter fun x ↦ f x = y).filter E).card := by
    rw [card_eq_sum_card_fiberwise (fun x hx ↦ hmaps x (mem_filter.mp hx).1)]
    exact sum_congr rfl (fun y _ ↦ by rw [filter_comm])
  unfold probability mean
  rw [htotal, hevent, Nat.cast_mul, Nat.cast_sum]
  have hs : (∑ y ∈ T, (((S.filter fun x ↦ f x = y).filter E).card : ℝ) /
        ((S.filter fun x ↦ f x = y).card : ℝ)) =
      ∑ y ∈ T, (((S.filter fun x ↦ f x = y).filter E).card : ℝ) / (d : ℝ) :=
    sum_congr rfl (fun y hy ↦ by rw [hsize y hy])
  rw [hs, ← sum_div, div_div, mul_comm (d : ℝ)]


theorem zz0y (s : Finset α) (k₁ k₂ : ℕ)
    (E : Finset α × Finset α → Prop) :
    probability (orderedPairs s k₁ k₂) E =
      mean (s.powersetCard k₁)
        (fun A₁ ↦ sliceProbability (s \ A₁) k₂ (fun A₂ ↦ E (A₁, A₂))) := by
  have hmaps : ∀ q ∈ orderedPairs s k₁ k₂, q.1 ∈ s.powersetCard k₁ := fun _ hq ↦
    mem_powersetCard.mpr ⟨(mem_orderedPairs.mp hq).1, (mem_orderedPairs.mp hq).2.1⟩
  have hsize : ∀ A₁ ∈ s.powersetCard k₁,
      ((orderedPairs s k₁ k₂).filter fun q ↦ q.1 = A₁).card = (s.card - k₁).choose k₂ := by
    intro A₁ hA₁
    have h := zz2m (k₂ := k₂) hA₁ (fun _ ↦ True)
    simp only [filter_true, card_powersetCard] at h
    rw [h, card_sdiff_of_subset (mem_powersetCard.mp hA₁).1, (mem_powersetCard.mp hA₁).2]
  rw [zz0r hmaps hsize]
  unfold mean
  congr 1
  exact sum_congr rfl (fun _ hA₁ ↦ zz1r hA₁ E)


theorem zz0x (s : Finset α) (k₁ k₂ : ℕ)
    (E : Finset α × Finset α → Prop) :
    probability (orderedPairs s k₁ k₂) E =
      mean (s.powersetCard (k₁ + k₂))
        (fun A ↦ sliceProbability A k₁ (fun A₁ ↦ E (A₁, A \ A₁))) := by
  have hmaps : ∀ q ∈ orderedPairs s k₁ k₂, q.1 ∪ q.2 ∈ s.powersetCard (k₁ + k₂) :=
    fun _ ↦ zz1j
  have hsize : ∀ A ∈ s.powersetCard (k₁ + k₂),
      ((orderedPairs s k₁ k₂).filter fun q ↦ q.1 ∪ q.2 = A).card = (k₁ + k₂).choose k₁ := by
    intro A hA
    have h := zz2l hA (k₁ := k₁) (k₂ := k₂) (fun _ ↦ True)
    simpa only [filter_true, card_powersetCard, (mem_powersetCard.mp hA).2] using h
  rw [zz0r hmaps hsize]
  unfold mean
  congr 1
  exact sum_congr rfl (fun _ hA ↦ conditional_union hA E)


omit [DecidableEq α] in
theorem zz27 {S : Finset α} {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ S, f x ≤ b) : mean S f ≤ b := by
  by_cases hS : S.Nonempty
  · unfold mean
    rw [div_le_iff₀ (by exact_mod_cast hS.card_pos : (0 : ℝ) < S.card), mul_comm]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h
  · simp [mean, not_nonempty_iff_eq_empty.mp hS, hb]

omit [DecidableEq α] in
theorem zz02 {β : Type*} (S : Finset α) (T : Finset β) (E : β → α → Prop) :
    probability S (fun x ↦ ∃ y ∈ T, E y x) ≤ ∑ y ∈ T, probability S (E y) := by
  classical
  unfold probability
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← Nat.cast_sum, Nat.cast_le]
  apply (card_le_card (t := T.biUnion (fun y ↦ S.filter (E y))) ?_).trans card_biUnion_le
  intro x hx
  simp only [mem_filter] at hx
  obtain ⟨hx, y, hy, he⟩ := hx
  exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hx, he⟩⟩


theorem zz2d (A : Finset α) (k₁ k₂ : ℕ)
    (hA : A.card = k₁ + k₂) (E : Finset α → Prop) :
    sliceProbability A k₁ (fun B ↦ E (A \ B)) = sliceProbability A k₂ E := by
  have hmem {i j : ℕ} (hij : A.card = i + j) {B : Finset α}
      (hB : B ∈ A.powersetCard i) : A \ B ∈ A.powersetCard j := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hB
    refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hsub, hij, hcard]
    omega
  have hrev : A.card = k₂ + k₁ := hA.trans (Nat.add_comm _ _)
  have hinv {i : ℕ} {B : Finset α} (hB : B ∈ A.powersetCard i) :
      A \ (A \ B) = B := Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1
  unfold sliceProbability
  congr 1
  · congr 1
    refine card_bij' (fun B _ ↦ A \ B) (fun B _ ↦ A \ B) ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨hb, he⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hmem hA hb, he⟩
    · intro B hB
      obtain ⟨hb, he⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hmem hrev hb, by rwa [hinv hb]⟩
    · intro B hB
      exact hinv (mem_filter.mp hB).1
    · intro B hB
      exact hinv (mem_filter.mp hB).1
  · congr 1
    exact card_bij' (fun B _ ↦ A \ B) (fun B _ ↦ A \ B)
      (fun _ ↦ hmem hA) (fun _ ↦ hmem hrev) (fun _ ↦ hinv) (fun _ ↦ hinv)


theorem zz0w (s C : Finset α) (j : ℕ) (hC : C ⊆ s) (hj : C.card ≤ j) :
    sliceProbability s j (fun B ↦ C ⊆ B) =
      ((s.card - C.card).choose (j - C.card) : ℝ) / (s.card.choose j : ℝ) := by
  unfold sliceProbability
  rw [filter_congr_decidable _ (fun B ↦ C ⊆ B) _,
    card_filter_powersetCard_subset C s j hC hj, card_powersetCard]

end

end Green39.Split

end SplitLaws



