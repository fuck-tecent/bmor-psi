import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WedgeOdd
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.FiberScale

/- Adapted from @zhengjieji, Seven, Part022 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/

open Seven
-- WedgeJensen
section
open scoped Matrix.Norms.L2Operator Classical BigOperators ComplexConjugate
open Finset
namespace Twenty
noncomputable section
namespace WedgeGrid

variable {ι : Type*} [Fintype ι] {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def RealGram (b : ι → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ j, x i * b i j * x j

lemma RealGram.complex {b : ι → ι → ℝ} (hb : RealGram b) (f : ι → ℂ) :
    0 ≤ gramValue b f := by
  have h := add_nonneg (hb (fun i => (f i).re)) (hb (fun i => (f i).im))
  refine h.trans_eq ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma RealGram.off {b : ι → ι → ℝ} (hb : RealGram b) (hs : ∀ i j, b i j = b j i)
    (i j : ι) (x y : ℝ) :
    2*x*y*b i j ≤ x^2*b i i + y^2*b j j := by
  let f (k : ι) := (if k = i then x else 0) - (if k = j then y else 0)
  have h := hb f
  simp only [f,mul_sub,sub_mul,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at h
  rw [hs j i] at h
  linarith

def localValue (a φ : ι → ℝ) := ∑ i, a i * φ i

lemma localValue_nonneg {a φ : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ φ i) :
    0 ≤ localValue a φ := sum_nonneg fun i _ => mul_nonneg (ha i) (hp i)

lemma gram_jensen {b : ι → ι → ℝ} (hb : RealGram b) (hs : ∀ i j, b i j = b j i)
    {a φ : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ φ i) (hφ : ∑ i, φ i ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) (hd : ∀ i, (a i)^2 * b i i ≤ C * a i) (z : ℂ) :
    gramValue b (fun i => ((a i * φ i:ℝ):ℂ) * z) ≤ C * localValue a φ * ‖z‖^2 := by
  have hu (i j : ι) : b i j *
      (star (((a i * φ i:ℝ):ℂ) * z) * (((a j * φ j:ℝ):ℂ) * z)).re ≤
      C/2 * ((a i*φ i)*φ j + φ i*(a j*φ j)) * ‖z‖^2 := by
    have he : star (((a i * φ i:ℝ):ℂ) * z) * (((a j * φ j:ℝ):ℂ) * z) =
        (((a i * φ i)*(a j * φ j)*‖z‖^2:ℝ):ℂ) := by
      rw [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.ofReal_mul _ (‖z‖^2),
        Complex.ofReal_mul (a i*φ i) (a j*φ j), ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    rw [he,Complex.ofReal_re]
    have hm := (hb.off hs i j (a i) (a j)).trans (add_le_add (hd i) (hd j))
    linarith only [mul_le_mul_of_nonneg_right hm
      (mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg ‖z‖))]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hu i j).trans ?_
  simp only [← sum_mul, ← mul_sum, sum_add_distrib]
  have ht := mul_le_mul_of_nonneg_left hφ
    (mul_nonneg (mul_nonneg hc (localValue_nonneg ha hp)) (sq_nonneg ‖z‖))
  unfold localValue at ht ⊢
  linarith only [ht]

lemma weighted_square {a φ : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hp : ∀ i, 0 ≤ φ i) (hφ : ∑ i, φ i ≤ 1) (z : ℂ) :
    ∑ i, ‖((a i * φ i:ℝ):ℂ) * z‖^2 ≤ localValue a φ * ‖z‖^2 := by
  rw [localValue,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hi := (single_le_sum (fun j _ => hp j) (mem_univ i)).trans hφ
  have h₀ := mul_nonneg (ha i) (hp i)
  have h₁ := (mul_le_of_le_one_left (hp i) (ha' i)).trans hi
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right h₀ h₁) (sq_nonneg _)

lemma paired_parseval (P Q : Γ → ℂ) :
    ∑ x, star (P x)*Q x = 𝔼 ξ, star (fiberFourier P ξ)*fiberFourier Q ξ := by
  have hp (ξ : AddChar Γ ℂ) (x y : Γ) :
      star (P x * ξ x) * (Q y * ξ y) = (star (P x)*Q y)*ξ (y-x) := by
    rw [star_mul,Complex.star_def,AddChar.map_sub_eq_div,div_eq_mul_inv,
      AddChar.inv_apply_eq_conj]
    ac_rfl
  simp only [fiberFourier,star_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.expect_sum_comm]
  simp_rw [hp, ← Finset.mul_expect, AddChar.expect_apply_eq_ite, sub_eq_zero]
  simp

lemma gram_parseval (b : ι → ι → ℝ) (f : ι → Γ → ℂ) :
    ∑ x, gramValue b (fun i => f i x) =
      𝔼 ξ, gramValue b (fun i => fiberFourier (f i) ξ) := by
  unfold gramValue
  rw [Finset.sum_comm,Finset.expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_expect, ← Complex.re_sum, ← Complex.re_expect,
    paired_parseval]

def layerTest (P : Γ → ℝ) (a : ι → ℝ) (φ : AddChar Γ ℂ → ι → ℝ)
    (i : ι) : Γ → ℂ :=
  wedgeInv fun ξ => ((a i * φ ξ i:ℝ):ℂ) * realTransform P ξ

omit [Fintype ι] in
lemma layerTest_fourier (P : Γ → ℝ) (a : ι → ℝ) (φ : AddChar Γ ℂ → ι → ℝ)
    (i : ι) (ξ : AddChar Γ ℂ) :
    fiberFourier (layerTest P a φ i) ξ = ((a i * φ ξ i:ℝ):ℂ) * realTransform P ξ :=
  wedge_fourier_inv _ _

def gain (P : Γ → ℝ) (a : ι → ℝ) (φ : AddChar Γ ℂ → ι → ℝ) :=
  𝔼 ξ, localValue a (φ ξ) * ‖realTransform P ξ‖^2

theorem gain_eq (P : Γ → ℝ) (a : ι → ℝ) (φ : AddChar Γ ℂ → ι → ℝ) :
    ∑ x, P x * (∑ i, layerTest P a φ i x).re = gain P a φ := by
  have he (i : ι) : ∑ x, P x * (layerTest P a φ i x).re =
      𝔼 ξ, a i * φ ξ i * ‖realTransform P ξ‖^2 := by
    have hr := congrArg Complex.re (paired_parseval (fun x => (P x : ℂ)) (layerTest P a φ i))
    rw [Complex.re_sum,Complex.re_expect] at hr
    simp only [Complex.star_def, Complex.conj_ofReal, layerTest_fourier] at hr
    refine (Eq.trans ?_ hr).trans ?_
    · exact sum_congr rfl fun x _ => by
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    refine Finset.expect_congr rfl fun ξ _ => ?_
    change (conj (realTransform P ξ) * (((a i * φ ξ i:ℝ):ℂ) * realTransform P ξ)).re = _
    rw [mul_left_comm,mul_comm (conj _), Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_sq_real]
  simp only [gain,localValue,Complex.re_sum,mul_sum,sum_mul]
  rw [sum_comm,expect_sum_comm]
  exact sum_congr rfl fun i _ => he i

theorem layerTest_gram (P : Γ → ℝ) {b : ι → ι → ℝ} (hb : RealGram b)
    (hs : ∀ i j, b i j = b j i) {a : ι → ℝ} {φ : AddChar Γ ℂ → ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ ξ i, 0 ≤ φ ξ i) (hφ : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) (hd : ∀ i, (a i)^2 * b i i ≤ C * a i) :
    ∑ x, gramValue b (fun i => layerTest P a φ i x) ≤ C * gain P a φ := by
  rw [gram_parseval _ (layerTest P a φ), gain, mul_expect]
  simp_rw [layerTest_fourier]
  refine expect_le_expect fun ξ _ => ?_
  rw [← mul_assoc]
  exact gram_jensen hb hs ha (hp ξ) (hφ ξ) hc hd _

theorem layerTest_sq (P : Γ → ℝ) {a : ι → ℝ} {φ : AddChar Γ ℂ → ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (hp : ∀ ξ i, 0 ≤ φ ξ i)
    (hφ : ∀ ξ, ∑ i, φ ξ i ≤ 1) :
    (∑ i, ∑ x, ‖layerTest P a φ i x‖^2) ≤ gain P a φ := by
  simp_rw [← fiber_fourier_parseval,layerTest_fourier]
  rw [← expect_sum_comm]
  exact expect_le_expect fun ξ _ => weighted_square ha ha' (hp ξ) (hφ ξ) _

lemma gain_nonneg (P : Γ → ℝ) {a : ι → ℝ} {φ : AddChar Γ ℂ → ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ ξ i, 0 ≤ φ ξ i) : 0 ≤ gain P a φ :=
  expect_nonneg fun ξ _ => mul_nonneg (localValue_nonneg ha (hp ξ)) (sq_nonneg _)

variable {m k N : ℕ} [NeZero k] [NeZero N] {η C : ℝ} (G : WedgeGrid m k N η C)
  {γ δ : ℝ}

theorem gain_bound (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    {a : ι → ℝ} {φ : AddChar Γ ℂ → ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : RealGram b)
    (hs : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i j, a i ≤ a j →
      ((S.filter (fun x => δ ≤ ‖WedgeWalk.patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖)).card:ℝ) ≤ B)
    {L K t E r e : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (ht' : 0 < t) (hr : 0 < r)
    (hdiag : ∀ i, (a i)^2 * b i i ≤ L * a i)
    (hsmall : ∑ x, w x * gramValue b (fun i => layerTest P a φ i x) ≤
      K * (∑ x, gramValue b (fun i => layerTest P a φ i x)) + e)
    (hmain : K * L + (r + δ * (G.V.card:ℝ)^(2*η)) * Fintype.card ι ≤ t)
    (herr : e + t^2/r*(Fintype.card ι:ℝ)^2*B ≤ t * E) :
    gain P a φ ≤ t * (∑ x, P x^2) + E := by
  have hnon (i : ι) (ξ : AddChar Γ ℂ) (hh : fiberFourier (layerTest P a φ i) ξ ≠ 0) :
      a i ≤ G.localCost π z g ξ := by
    apply hf
    intro hz
    simp [layerTest_fourier,hz] at hh
  have he := G.selected_cauchy π z g hγ hγ' hk a (layerTest P a φ) hnon P w hw hp u b
    hb.complex hs S hS hU hd hB ht t hr
  rw [gain_eq] at he
  have h₁ := hsmall.trans (add_le_add
    (mul_le_mul_of_nonneg_left (layerTest_gram P hb hs ha hφ hφ' hL hdiag) hK) le_rfl)
  have h₂ := mul_le_mul_of_nonneg_left (layerTest_sq P ha ha' hφ hφ')
    (show 0 ≤ (r + δ * (G.V.card:ℝ)^(2*η)) * Fintype.card ι by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hmain (gain_nonneg P ha hφ)
  apply le_of_mul_le_mul_left _ ht'
  linarith only [he,h₁,h₂,h₃,herr]

theorem high_aggregate (π : O →+ Γ) (z : O) (T : ℕ) (hm : 0 < m) (hc : 1 ≤ C)
    (F : Fin 4 → Γ → ℝ) (hF : ∀ i x, F i x = 0 ∨ F i x = 1)
    (a : ι → ℝ) (φ : (ℤ × ℤ) → AddChar Γ ℂ → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ g ∈ unitSquare m T, ∀ ξ i, 0 ≤ φ g ξ i)
    {θ d ω R E : ℝ} (hd : 0 ≤ d)
    (hshift : ω + 40 * (C*N) / (unitRadius m T + (1:ℝ)) ≤ d * θ)
    (hgain : ∀ g ∈ unitSquare m T, ∀ i, gain (F i) a (φ g) ≤ R * (∑ x, F i x ^ 2) + E)
    (hcost : ∀ g ∈ unitSquare m T, ∀ ξ,
      θ < cost6 (edgeSymbol π z (positions realPeriod) (unitPool m T) ξ) →
      G.localCost π z g ξ ≤ localValue a (φ g ξ) + ω) :
    (1-d) * (𝔼 ξ, highLoss π z (positions realPeriod) (unitPool m T) F θ ξ) ≤
      R * totalMass F + 4 * E := by
  have hu : (unitSquare m T).Nonempty := card_pos.mp (by rw [unitSquare_card]; positivity)
  have h₀ (ξ : AddChar Γ ℂ) :
      (1-d) * highLoss π z (positions realPeriod) (unitPool m T) F θ ξ ≤
      𝔼 g ∈ unitSquare m T, localValue a (φ g ξ) * spectralPower F ξ := by
    rw [highLoss,← expect_mul]
    have hs : 0 ≤ spectralPower F ξ := power6_nonneg _
    split
    · rename_i h
      have he := G.shift hm hc T π z ξ
      have hh := expect_le_expect (s := unitSquare m T) (fun g hg => hcost g hg ξ h)
      rw [expect_add_distrib, expect_const hu] at hh
      rw [loss,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [he,hh,hshift,mul_le_mul_of_nonneg_left h.le hd]) hs
    rw [mul_zero]
    exact mul_nonneg (expect_nonneg fun g hg => localValue_nonneg ha (hp g hg ξ)) hs
  rw [mul_expect]
  refine (expect_le_expect fun ξ _ => h₀ ξ).trans ?_
  rw [expect_comm]
  refine expect_le hu fun g hg => ?_
  have he : (4:ℝ)*E = ∑ _i : Fin 4, E := by simp
  unfold spectralPower power6 totalMass
  simp only [Finset.mul_sum]
  rw [he,← sum_add_distrib,expect_sum_comm]
  refine sum_le_sum fun i _ => ?_
  have he : (∑ x, F i x ^ 2) = ∑ x, F i x := by
    refine sum_congr rfl fun x _ => ?_
    rcases hF i x with h|h <;> simp [h]
  rw [← mul_sum,← he]
  exact hgain g hg i

theorem high_fixed (π : O →+ Γ) (z : O) (T : ℕ) (hm : 0 < m) (hc : 1 ≤ C)
    (F : Fin 4 → Γ → ℝ) (hF : ∀ i x, F i x = 0 ∨ F i x = 1)
    (a : ι → ℝ) (φ : (ℤ × ℤ) → AddChar Γ ℂ → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ g ∈ unitSquare m T, ∀ ξ i, 0 ≤ φ g ξ i)
    {θ ω p : ℝ} (hpos : 0 ≤ p)
    (hshift : ω + 40 * (C*N) / (unitRadius m T + (1:ℝ)) ≤ (1/500) * θ)
    (hgain : ∀ g ∈ unitSquare m T, ∀ i, gain (F i) a (φ g) ≤
      (122/25*p) * (∑ x, F i x ^ 2) + 1/1000*p*totalMass F)
    (hcost : ∀ g ∈ unitSquare m T, ∀ ξ,
      θ < cost6 (edgeSymbol π z (positions realPeriod) (unitPool m T) ξ) →
      G.localCost π z g ξ ≤ localValue a (φ g ξ) + ω) :
    (𝔼 ξ, highLoss π z (positions realPeriod) (unitPool m T) F θ ξ) ≤
      49/10 * p * totalMass F := by
  have hmain := G.high_aggregate π z T hm hc F hF a φ ha hp (by norm_num)
    hshift hgain hcost
  have hmass : 0 ≤ totalMass F := sum_nonneg fun i _ => sum_nonneg fun x _ => by
    rcases hF i x with h|h <;> simp [h]
  linarith only [hmain,mul_nonneg hpos hmass]

structure Ramp (t w x v : ℝ) : Prop where
  pos : 0 ≤ v
  le : v ≤ 1
  low : x ≤ t → v = 0
  high : t+w ≤ x → v = 1

def gateLevel (D : ℕ) (i : Fin D) := (i.val + (1:ℝ)) * (D:ℝ)⁻¹
def gateWeight (D : ℕ) (q : ℝ) (h : ℕ → ℝ) (i : Fin D) := q * (h i.val - h (i.val+1))

lemma gateLevel_pos {D : ℕ} (i : Fin D) : 0 < gateLevel D i := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  unfold gateLevel
  positivity

lemma gateLevel_le {D : ℕ} (i : Fin D) : gateLevel D i ≤ 1 := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [gateLevel, ← div_eq_mul_inv, div_le_one hd]
  exact_mod_cast i.isLt

private lemma gate_count (x w : ℝ) (h : ℕ → ℝ) (hw : 0 ≤ w)
    (hh : ∀ i : ℕ, Ramp ((i+1:ℝ)*w) w x (h i)) (n : ℕ) :
    min x ((n+2:ℝ)*w) ≤ w * (∑ i ∈ range n, h i) + 2*w := by
  induction n with
  | zero => simpa using min_le_right x (2*w)
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases ht : (n+2:ℝ)*w ≤ x
    · rw [(hh n).high (by linarith)]
      linarith only [ih,min_eq_right ht,min_le_right x ((n+1+2:ℝ)*w)]
    rw [min_eq_left (lt_of_not_ge ht).le] at ih
    linarith only [ih,mul_nonneg hw (hh n).pos,min_le_left x ((n+1+2:ℝ)*w)]

private lemma gate_sum (h : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ((i+1:ℝ)*(h i-h (i+1))) = (∑ i ∈ range n, h i) - n*h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,Nat.cast_succ]
    ring

theorem gate_pack {D : ℕ} [NeZero D] {q x : ℝ} (hx : x ≤ 1)
    (hg : 0 ≤ q) (hg' : q ≤ 1)
    {h : ℕ → ℝ} (hh : ∀ i : ℕ, Ramp ((i+1:ℝ)*(D:ℝ)⁻¹) (D:ℝ)⁻¹ x (h i)) :
    (∀ i, 0 ≤ gateWeight D q h i) ∧
    (∑ i, gateWeight D q h i) ≤ 1 ∧
    (∀ i, gateWeight D q h i ≠ 0 → gateLevel D i ≤ x) ∧
    (q = 1 → x ≤ localValue (gateLevel D) (gateWeight D q h) + 2*(D:ℝ)⁻¹) := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hd' := mul_inv_cancel₀ hd.ne'
  have hD := (hh D).low (by linarith [inv_pos.mpr hd])
  have hm (i : ℕ) : h (i+1) ≤ h i := by
    by_cases ht : (i+1:ℝ)*(D:ℝ)⁻¹ + (D:ℝ)⁻¹ ≤ x
    · rw [(hh i).high ht]
      exact (hh _).le
    rw [(hh (i+1)).low (by rw [Nat.cast_succ]; linarith)]
    exact (hh _).pos
  refine ⟨fun i => mul_nonneg hg (sub_nonneg.mpr (hm _)),?_,?_,?_⟩
  · rw [show (∑ i, gateWeight D q h i) =
        q * ∑ i ∈ range D, (h i - h (i+1)) by
          simp only [gateWeight,← mul_sum,Fin.sum_univ_eq_sum_range (fun i => h i - h (i+1)) D],
        sum_range_sub',hD,sub_zero]
    exact (mul_le_of_le_one_left (hh 0).pos hg').trans (hh _).le
  · intro i hi
    by_contra! h₀
    have h₁ := (hh i.val).low h₀.le
    have h₂ := le_antisymm ((hm i.val).trans h₁.le) (hh _).pos
    simp [gateWeight,h₁,h₂] at hi
  intro he
  subst q
  have hv : localValue (gateLevel D) (gateWeight D 1 h) =
      (D:ℝ)⁻¹ * ∑ i ∈ range D, h i := by
    conv_rhs => rw [← sub_zero (∑ i ∈ range D, h i),
      ← show (D:ℝ)*h D = 0 by rw [hD,mul_zero], ← gate_sum h D]
    rw [← Fin.sum_univ_eq_sum_range, mul_sum]
    exact sum_congr rfl fun i _ => by rw [gateLevel,gateWeight]; ring
  rw [hv]
  have hu := gate_count x (D:ℝ)⁻¹ h (by positivity) hh D
  rwa [min_eq_left (by linarith [inv_pos.mpr hd] : x ≤ (D+2:ℝ)*(D:ℝ)⁻¹)] at hu

end WedgeGrid
end
end Twenty
end

-- WedgeOrder
section
open scoped Matrix.Norms.L2Operator Classical BigOperators Topology
open Filter Finset
namespace Twenty
noncomputable section
namespace WedgeGrid
open Twenty.WedgeWalk

/-- The floor chooses one of two consecutive lengths. An odd length
bridges the region in which the shorter even walk cannot give decay. -/
theorem wedge_order {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1) :
    ∃ s : ℕ, 0 < s ∧
      ((2*(s:ℝ)*(a+b) ≤ 4 ∧ 1-b < (s:ℝ)*a) ∨
       (4*(s:ℝ)*(a+b) ≤ 4 ∧ 1-b < (s:ℝ)*(a+b)) ∨
       (2*(2*(s:ℝ)+1)*(a+b) ≤ 4 ∧ 1-b < a + (s:ℝ)*(a+b))) := by
  by_cases ht : 1 < a+b
  · refine ⟨1, one_pos, Or.inl ⟨?_,?_⟩⟩ <;> push_cast <;> linarith
  have hpos : 0 < a+b := by linarith
  let q : ℕ := ⌊1/(a+b)⌋₊
  have hq : (q:ℝ)*(a+b) ≤ 1 :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have hq' : 1 < ((q:ℝ)+1)*(a+b) :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  have hqn : 0 < q := Nat.floor_pos.mpr ((le_div_iff₀ hpos).mpr (by linarith))
  refine ⟨q,hqn,Or.inr ?_⟩
  by_cases hx : 1-b < (q:ℝ)*(a+b)
  · exact Or.inl ⟨by linarith,hx⟩
  exact Or.inr ⟨by linarith,by linarith⟩

/-- Each budget specifies a strict exponent gain before the slack is chosen. -/
def OrderBudget (a b γ : ℝ) (s : ℕ) : Prop :=
  0 < s ∧
   ((2*(s:ℝ)*(a+b) ≤ 4 ∧ 1 + (40*(s:ℝ)+40)*γ ≤ b + (s:ℝ)*a) ∨
    (4*(s:ℝ)*(a+b) ≤ 4 ∧ 1 + (40*(s:ℝ)+40)*γ ≤ b + (s:ℝ)*(a+b)) ∨
    (2*(2*(s:ℝ)+1)*(a+b) ≤ 4 ∧ 1 + (40*(s:ℝ)+40)*γ ≤ b + (a+(s:ℝ)*(a+b))))

theorem orderBudget_eventually {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ s : ℕ, OrderBudget a b γ s := by
  obtain ⟨s,hs,h⟩ := wedge_order ha hab hb
  have small {x : ℝ} (hx : 1-b < x) :
      ∀ᶠ γ : ℝ in 𝓝[>] 0, 1 + (40*(s:ℝ)+40)*γ ≤ b+x := by
    have he : Tendsto (fun γ : ℝ => 1 + (40*(s:ℝ)+40)*γ) (𝓝[>] 0) (𝓝 1) := by
      have ht := ((continuous_const.add (continuous_const.mul continuous_id) :
        Continuous (fun γ : ℝ => 1 + (40*(s:ℝ)+40)*γ)).continuousWithinAt
          (s := Set.Ioi 0) (x := 0)).tendsto
      change Tendsto (fun γ : ℝ => 1 + (40*(s:ℝ)+40)*γ) (𝓝[>] 0)
        (𝓝 (1 + (40*(s:ℝ)+40)*0)) at ht
      simpa only [mul_zero,add_zero] using ht
    exact he.eventually (ge_mem_nhds (by linarith))
  rcases h with h|h|h
  · exact (small h.2).mono fun _ h' => ⟨s,hs,Or.inl ⟨h.1,h'⟩⟩
  · exact (small h.2).mono fun _ h' => ⟨s,hs,Or.inr (Or.inl ⟨h.1,h'⟩)⟩
  exact (small h.2).mono fun _ h' => ⟨s,hs,Or.inr (Or.inr ⟨h.1,h'⟩)⟩

theorem gate_orders (D : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ i, 64*γ ≤ gateLevel D i) ∧
      (∀ i j, gateLevel D i ≤ gateLevel D j →
        ∃ s : ℕ, OrderBudget (gateLevel D i) (gateLevel D j) γ s) := by
  have h : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ i, 64*γ ≤ gateLevel D i := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < gateLevel D i / 64 by linarith [gateLevel_pos i]))] with γ hγ
    change γ < _ at hγ
    linarith
  have h' : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ i j, gateLevel D i ≤ gateLevel D j →
      ∃ s : ℕ, OrderBudget (gateLevel D i) (gateLevel D j) γ s := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : gateLevel D i ≤ gateLevel D j
    · exact (orderBudget_eventually (gateLevel_pos i) hij (gateLevel_le j)).mono
        fun _ hs _ => hs
    exact Eventually.of_forall fun _ h₀ => (hij h₀).elim
  exact ((eventually_mem_nhdsWithin.and (h.and h')) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, γ ∈ Set.Ioi (0:ℝ) ∧ _).exists

private lemma tail_exponent {s : ℕ} {A B n V γ d cost Z : ℝ}
    (hn : 1 ≤ n) (hV : 0 ≤ V) (hZ : 0 ≤ Z)
    (h₂ : 2 ≤ n^γ) (hc : cost ≤ n^γ) (hc' : (2:ℝ)^(2*s) ≤ n^γ)
    (hm : 1-B-(s:ℝ)*A + 2*γ ≤ -(16*s+4)*γ)
    (he : -(2+(s:ℝ))+1-B ≤ -(16*s+4)*γ)
    (hd : (n^(-4*γ))^2 / 2 ≤ d)
    (ht : Z * d^(2*s) ≤
       V * n^γ * (cost * (n * n^(-B) * (n^(-A))^s)) +
       V * n^(-(2+(s:ℝ))) * (n * n^(-B))) :
    Z ≤ V * n^(-2*γ) := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have ha : n * n^(-B) * (n^(-A))^s = n^(1-B-(s:ℝ)*A) := by
    rw [← Real.rpow_mul_natCast hn'.le]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn',← Real.rpow_add hn']
    congr 1
    ring
  have hb : n*n^(-B) = n^(1-B) := by
    rw [sub_eq_add_neg,Real.rpow_add hn',Real.rpow_one]
  have hu : V*n^γ*(cost*(n*n^(-B)*(n^(-A))^s)) ≤ V*n^(-(16*s+4)*γ) := by
    rw [ha]
    calc
      _ ≤ V*n^γ*(n^γ*n^(1-B-(s:ℝ)*A)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
          (by positivity)) (by positivity)
      _ = V*n^(1-B-(s:ℝ)*A + 2*γ) := by
        rw [mul_assoc,← Real.rpow_add hn',← Real.rpow_add hn']
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hm) hV
  have hv : V*n^(-(2+(s:ℝ)))*(n*n^(-B)) ≤ V*n^(-(16*s+4)*γ) := by
    rw [hb,mul_assoc,← Real.rpow_add hn']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
      (by linarith only [he])) hV
  have hw : n^(-(16*s+1)*γ) ≤ d^(2*s) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd _)
    rw [div_pow,le_div_iff₀ (by positivity : (0:ℝ)<2^(2*s)),← pow_mul,
      ← Real.rpow_mul_natCast hn'.le]
    refine (mul_le_mul_of_nonneg_left hc' (by positivity)).trans ?_
    rw [← Real.rpow_add hn']
    apply le_of_eq
    congr 1
    push_cast
    ring
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn' (-(16*s+1)*γ))
  refine (mul_le_mul_of_nonneg_left hw hZ).trans (ht.trans ((add_le_add hu hv).trans ?_))
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  rw [mul_left_comm,← Real.rpow_add hn',mul_assoc,← Real.rpow_add hn']
  exact le_of_eq (by congr 2; ring)

private lemma threshold_gap {n γ a : ℝ} (hn : 1 ≤ n) (ha : 16*γ ≤ a)
    (hγ : 0 < γ) (h₂ : 2 ≤ n^γ) :
    n^(-(a-5*γ))*n^γ ≤ (n^(-4*γ))^2/2 := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  rw [← Real.rpow_add hn',← Real.rpow_add hn',← Real.rpow_mul_natCast hn'.le]
  apply Real.rpow_le_rpow_of_exponent_le hn
  push_cast
  linarith

variable {m k N : ℕ} [NeZero k] {γ C : ℝ} (G : WedgeGrid m k N γ C)
variable {Ω : Type*} {s : ℕ} {V a b : ℝ}

def cold : ℝ := (G.V.card:ℝ)^(-4*γ)

set_option maxHeartbeats 1200000 in
private lemma odd_exponent {s : ℕ} {a b n V γ d k l Z : ℝ}
    (hn : 1 ≤ n) (hV : 0 ≤ V) (hZ : 0 ≤ Z)
    (h₂ : 2 ≤ n^γ) (hk : k ≤ n^γ) (hl : l ≤ n^γ)
    (hγ : 0 < γ) (h₁ : 64*γ ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hm : 1 + (40*(s:ℝ)+40)*γ ≤ b + (a+(s:ℝ)*(a+b)))
    (hd : (n^(-4*γ))^2 / 2 ≤ d)
    (ht : Z * d^(2*s+1) ≤
      V*n^γ * ((k + 2*n^γ*l) *
        (n * n^(-(b-5*γ)) * n^(-(a-5*γ)) * (n^(-(a-5*γ)) * n^(-(b-5*γ)))^s)) +
      (1+2*n^γ) * (V*n^(-(2+(s:ℝ)))) * (n*n^(-(b-5*γ)))) :
    Z ≤ V*n^(-2*γ) := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hsg : 0 ≤ (s:ℝ)*γ := by positivity
  have hspan : (s:ℝ)*(64*γ) ≤ (s:ℝ)*1 :=
    mul_le_mul_of_nonneg_left (h₁.trans (hab.trans hb)) (by positivity)
  have he : 1+2*n^γ ≤ n^(3*γ) := by
    rw [show 3*γ = γ+(γ+γ) by ring,Real.rpow_add hn',Real.rpow_add hn']
    nlinarith only [h₂,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ n^γ*n^γ)]
  have he' : k+2*n^γ*l ≤ n^(4*γ) := by
    rw [show 4*γ=3*γ+γ by ring,Real.rpow_add hn']
    exact le_trans (by linarith only [hk,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ n^γ)] : k+2*n^γ*l ≤ (1+2*n^γ)*n^γ)
      (mul_le_mul_of_nonneg_right he (by positivity))
  have hd' : n^(-9*γ) ≤ d := by
    apply le_trans _ hd
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    rw [← Real.rpow_add hn',← Real.rpow_mul_natCast hn'.le]
    apply le_of_eq; congr 1; push_cast; ring
  apply le_of_mul_le_mul_right _ (pow_pos (Real.rpow_pos_of_pos hn' (-9*γ)) (2*s+1))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' _) hZ).trans (ht.trans ?_)
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he'
    (by positivity : 0 ≤ n * n^(-(b-5*γ)) * n^(-(a-5*γ)) *
      (n^(-(a-5*γ)) * n^(-(b-5*γ)))^s)) (by positivity : 0 ≤ V*n^γ)
  have hy := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ V*n^(-(2+(s:ℝ)))))
      (by positivity : 0 ≤ n*n^(-(b-5*γ)))
  apply (add_le_add hx hy).trans
  let E := -2*γ + (-9*γ)*(2*(s:ℝ)+1)
  have hs : V*n^(E-γ)+V*n^(E-γ) ≤ V*n^(-2*γ)*(n^(-9*γ))^(2*s+1) := by
    rw [← two_mul,mul_left_comm,mul_assoc,← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn']
    apply mul_le_mul_of_nonneg_left _ hV
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn']; congr 1; unfold E; push_cast; ring
  apply le_trans _ hs
  apply add_le_add
  · rw [mul_assoc V,← Real.rpow_add hn',← Real.rpow_mul_natCast hn'.le]
    rw [show n * n^(-(b-5*γ)) = n^(1+ -(b-5*γ)) by rw [Real.rpow_add hn',Real.rpow_one],
      ← Real.rpow_add hn',← Real.rpow_add hn',← Real.rpow_add hn',← Real.rpow_add hn']
    apply mul_le_mul_of_nonneg_left _ hV
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold E
    linarith only [hm,hsg,hγ]
  · rw [mul_left_comm (n^(3*γ)) V,mul_assoc V,← Real.rpow_add hn',
      show n * n^(-(b-5*γ)) = n^(1+ -(b-5*γ)) by rw [Real.rpow_add hn',Real.rpow_one],
      ← Real.rpow_add hn']
    apply mul_le_mul_of_nonneg_left _ hV
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold E
    linarith

set_option maxHeartbeats 1500000 in
theorem pair_mass (hγ : 0 < γ) (h₁ : 64*γ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ 1)
    (ho : OrderBudget a b γ s)
    (hV : 0 ≤ V)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → G.V → ℝ)
    (hβ : ∀ x ∈ S, 0 ≤ β x)
    (hY : ∀ x ∈ S, ∀ v, |Y x v| ≤ (G.V.card:ℝ)^γ)
    (hn : 2 ≤ (G.V.card:ℝ)^γ)
    (hc : (2:ℝ)^(2*s) ≤ (G.V.card:ℝ)^γ)
    (hf : ∀ n, 0 < n ∧ n ≤ 2*s+1 → costFactor n ≤ (G.V.card:ℝ)^γ)
    (hm : ∀ (d : Bool) (n : ℕ), 0 < n ∧ n ≤ 2*s+1 → 2*(n:ℝ)*(a+b) ≤ 4 →
      ∀ f : Slot n → G.V, models d S β X Y f ≤
        if regular d f then V * (G.V.card:ℝ)^γ else V * (G.V.card:ℝ)^(-(2+(s:ℝ)))) :
    (∑ x ∈ S.filter (fun x =>
      G.cold ≤ ‖patchOp (G.mat (a-5*γ)) (G.mat (b-5*γ)) (X x)‖), β x) ≤
      V * (G.V.card:ℝ)^(-2*γ) := by
  have hcard : 1 ≤ (G.V.card:ℝ) := Nat.one_le_cast.mpr G.rows_pos
  have hcold : 0 < G.cold := Real.rpow_pos_of_pos (by linarith) _
  have ha : 0 ≤ a-5*γ := by linarith
  have hab : a-5*γ ≤ b-5*γ := by linarith
  have he : -(2+(s:ℝ)) + 1 - (b-5*γ) ≤ -(16*s+4)*γ := by
    have hz : (s:ℝ)*(16*γ) ≤ (s:ℝ)*1 := mul_le_mul_of_nonneg_left
      (by linarith) (by positivity)
    linarith
  have hz : 0 ≤ ∑ x ∈ S.filter (fun x =>
      G.cold ≤ ‖patchOp (G.mat (a-5*γ)) (G.mat (b-5*γ)) (X x)‖), β x :=
    sum_nonneg fun x hx => hβ x (mem_filter.mp hx).1
  have hsg : 0 ≤ (s:ℝ)*γ := by positivity
  obtain ⟨hs,ho⟩ := ho
  let : NeZero s := ⟨hs.ne'⟩
  rcases ho with h|h|h
  · have hm' := hm false s (by omega) h.1
    have ht := G.direct_bound (s := s) (M := V * (G.V.card:ℝ)^γ)
      (ε := V * (G.V.card:ℝ)^(-(2+(s:ℝ))))
      ha hab S β X Y hβ (by positivity) (by positivity)
      (fun f hr => by simpa only [ite_eq_left hr] using hm' f)
      (fun f hr => by simpa only [ite_eq_right hr] using hm' f) hcold.le
    have hu : G.cold ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hcard (by linarith)
    have hd : G.cold^2 / 2 ≤ G.cold := by nlinarith [hcold.le]
    exact tail_exponent (A := a-5*γ) hcard hV hz hn (hf s (by omega)) hc
      (by linarith only [h.2,hsg,hγ]) he hd ht
  · have hm' := hm true (2*s) (by omega) (by push_cast; linarith only [h.1])
    have hgap : G.radiusCost (a-5*γ) * (G.V.card:ℝ)^γ ≤ G.cold^2/2 :=
      threshold_gap hcard (by linarith) hγ hn
    have ht := G.centered_bound (s := s) (M := V * (G.V.card:ℝ)^γ)
      (ε := V * (G.V.card:ℝ)^(-(2+(s:ℝ))))
      ha hab S β X Y hβ (by positivity) (by positivity) (by positivity) hY
      (fun f hr => by simpa only [ite_eq_left hr] using hm' f)
      (fun f hr => by simpa only [ite_eq_right hr] using hm' f) hcold.le (by linarith [sq_nonneg G.cold])
    have heq : G.radiusCost (a-5*γ) * G.radiusCost (b-5*γ) =
        (G.V.card:ℝ)^(-((a-5*γ)+(b-5*γ))) := by
      rw [radiusCost,radiusCost,← Real.rpow_add (by linarith : 0 < (G.V.card:ℝ)),neg_add]
    rw [heq] at ht
    have hd : G.cold^2 / 2 ≤ G.cold^2 - G.radiusCost (a-5*γ) * (G.V.card:ℝ)^γ := by
      linarith
    exact tail_exponent (A := (a-5*γ)+(b-5*γ)) hcard hV hz hn (hf (2*s) (by omega)) hc
      (by linarith only [h.2,hsg,hγ]) he hd ht
  have hm₀ := hm true (2*s) (by omega) (by push_cast; linarith only [h.1,h₁,h₂,hγ])
  have hm₁ := hm true (2*s+1) (by omega) (by push_cast; exact h.1)
  have hgap : G.radiusCost (a-5*γ) * (G.V.card:ℝ)^γ ≤ G.cold^2/2 :=
    threshold_gap hcard (by linarith) hγ hn
  have ht := G.odd_bound (s := s) (M := V * (G.V.card:ℝ)^γ)
    (ε := V * (G.V.card:ℝ)^(-(2+(s:ℝ))))
    ha hab S β X Y hβ (by positivity) (by positivity) (by positivity) hY
    (fun f hr => by simpa only [ite_eq_left hr] using hm₀ f)
    (fun f hr => by simpa only [ite_eq_right hr] using hm₀ f)
    (fun f hr => by simpa only [ite_eq_left hr] using hm₁ f)
    (fun f hr => by simpa only [ite_eq_right hr] using hm₁ f) hcold.le (by linarith [sq_nonneg G.cold])
  have hd : G.cold^2 / 2 ≤ G.cold^2 - G.radiusCost (a-5*γ) * (G.V.card:ℝ)^γ := by
    linarith
  exact odd_exponent hcard hV hz hn (hf (2*s+1) (by omega)) (hf (2*s) (by omega))
    hγ h₁ h₂ h₃ h.2 hd ht

variable {D : ℕ}

theorem orderBudget_le (i j : Fin D)
    (ho : OrderBudget (gateLevel D i) (gateLevel D j) γ s) :
    s ≤ D := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have h₀ (k : Fin D) : 1 ≤ gateLevel D k * D := by
    rw [gateLevel,mul_assoc, inv_mul_cancel₀ hd.ne',mul_one]
    linarith [(Nat.cast_nonneg (α := ℝ) k.val)]
  have h₁ : 2 ≤ (gateLevel D i + gateLevel D j)*D := by linarith [h₀ i,h₀ j]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) s)
  suffices (s:ℝ) ≤ D by exact_mod_cast this
  rcases ho.2 with h|h|h <;> linarith [mul_le_mul_of_nonneg_right h.1 hd.le]

structure OrderPack (D : ℕ) (γ : ℝ) : Prop where
  pos : 0 < γ
  small : ∀ i, 64*γ ≤ gateLevel D i
  pick : ∀ i j, gateLevel D i ≤ gateLevel D j →
    ∃ s : ℕ, OrderBudget (gateLevel D i) (gateLevel D j) γ s

lemma OrderPack.small' (ho : OrderPack D γ) (i : Fin D) : 16*γ ≤ gateLevel D i := by
  linarith [ho.pos,ho.small i]

theorem exists_orderPack (D : ℕ) : ∃ γ, OrderPack D γ := by
  obtain ⟨γ,hγ,h₁,h₂⟩ := gate_orders D
  exact ⟨γ,hγ,h₁,h₂⟩

structure SizePack (D : ℕ) (γ n : ℝ) : Prop where
  two : 2 ≤ n^γ
  pow : (2:ℝ)^(4*D) ≤ n^γ
  cost : ∀ l ≤ 4*D, costFactor l ≤ n^γ

def ModelBound (D : ℕ) (γ n : ℝ) {α : Type*} {m : ℕ} (d : Bool) (f : Slot m → α) : ℝ :=
  if regular d f then n^γ else n^(-(2+2*(D:ℝ)))

def CenterDom {α σ : Type*} (S : Finset α) (T : Finset Ω) (β : Ω → ℝ)
    (x : α → σ) (center : Ω → σ) (V : ℝ) : Prop :=
  ∀ F : σ → ℝ, (∀ x, 0 ≤ F x) →
    ∑ i ∈ S, F (x i) ≤ V * ∑ u ∈ T, β u * F (center u)

lemma CenterDom.card {α σ : Type*} {S : Finset α} {T : Finset Ω} {β : Ω → ℝ} {x : α → σ} {center : Ω → σ}
    (h : CenterDom S T β x center V) (F : σ → Prop) [DecidablePred F] :
    ((S.filter (fun i => F (x i))).card:ℝ) ≤ V * ∑ u ∈ T.filter (fun u => F (center u)), β u := by
  have ht := h (fun x => if F x then 1 else 0) (fun x => by split <;> norm_num)
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] using ht

theorem pair_count {α : Type*} (ho : OrderPack D γ) (hc : SizePack D γ G.V.card)
    (i j : Fin D) (hij : gateLevel D i ≤ gateLevel D j)
    (hV : 0 < V)
    (S : Finset α) (T : Finset Ω) (β : Ω → ℝ)
    (X : α → G.V → ℝ) (Z Y : Ω → G.V → ℝ)
    (hβ : ∀ x ∈ T, 0 ≤ β x) (hc' : CenterDom S T β X Z V)
    (hY : ∀ x ∈ T, ∀ v, |Y x v| ≤ (G.V.card:ℝ)^γ)
    (hm : ∀ (d : Bool) (n : ℕ), 0 < n → n ≤ 4*D →
      2*(n:ℝ)*(gateLevel D i + gateLevel D j) ≤ 4 →
      ∀ f : Slot n → G.V, models d T β Z Y f ≤ ModelBound D γ G.V.card d f) :
    ((S.filter (fun x =>
      G.cold ≤ ‖patchOp (G.mat (gateLevel D i-5*γ)) (G.mat (gateLevel D j-5*γ))
        (X x)‖)).card:ℝ) ≤ V * (G.V.card:ℝ)^(-2*γ) := by
  obtain ⟨s,hs⟩ := ho.pick i j hij
  have hs' := orderBudget_le i j hs
  have hpos := hs.1
  have hp : (2:ℝ)^(2*s) ≤ (G.V.card:ℝ)^γ :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*s ≤ 4*D)).trans hc.pow
  have hf : ∀ n, 0 < n ∧ n ≤ 2*s+1 → costFactor n ≤ (G.V.card:ℝ)^γ := by
    intro n hn
    exact hc.cost n (by omega)
  have ht := G.pair_mass ho.pos (ho.small i) hij (gateLevel_le j) hs zero_le_one
    T β Z Y hβ hY hc.two hp hf (by
      intro d n hn h f
      refine (hm d n (by omega) (by omega) h f).trans ?_
      simp only [ModelBound,one_mul]
      split
      · exact le_rfl
      apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr G.rows_pos)
      have : (s:ℝ) ≤ D := by exact_mod_cast hs'
      have : 0 < (D:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
      linarith)
  rw [one_mul] at ht
  exact (hc'.card (fun x =>
    G.cold ≤ ‖patchOp (G.mat (gateLevel D i-5*γ)) (G.mat (gateLevel D j-5*γ))
      x‖)).trans (mul_le_mul_of_nonneg_left ht hV.le)

structure LossPack (D : ℕ) (γ n p V M : ℝ) : Prop extends SizePack D γ n where
  cost_small : 200*D ≤ p*n^γ
  bad_small : 20000*(D:ℝ)^2*V ≤ M*n^γ

lemma LossPack.main {n p M K L : ℝ} (hb : LossPack D γ n p V M)
    (hn : 1 ≤ n) (hγ : 0 < γ) (h : K*L ≤ (487/100)*p) :
    K*L + (n^(-γ) + n^(-4*γ)*n^(2*γ))*D ≤ 122/25*p := by
  have hn' := lt_of_lt_of_le zero_lt_one hn
  have he : n^(-4*γ)*n^(2*γ) ≤ n^(-γ) := by
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hh : 200*D*n^(-γ) ≤ p := by
    rw [Real.rpow_neg hn'.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hb.cost_small
  linarith only [h,hh,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) D)]

lemma LossPack.error {n p e M : ℝ} (hb : LossPack D γ n p V M)
    (hn : 0 < n) (hM : 0 ≤ M) (he : e ≤ p^2*M/500) :
    e + (122/25*p)^2/n^(-γ)*(D:ℝ)^2*(V*n^(-2*γ)) ≤ (122/25*p)*(1/1000*p*M) := by
  have hu : 20000*(D:ℝ)^2*V*n^(-γ) ≤ M := by
    rw [Real.rpow_neg hn.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hb.bad_small
  have hv : n^(-2*γ) = (n^(-γ))^2 := by
    rw [← Real.rpow_mul_natCast hn.le]
    congr 1
    push_cast
    ring
  rw [hv,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,
     mul_div_assoc V, pow_two (n^(-γ)), mul_div_cancel_right₀ _ (by positivity : n^(-γ) ≠ 0)]
  linarith only [he,mul_le_mul_of_nonneg_left hu (sq_nonneg p),mul_nonneg (sq_nonneg p) hM]

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [NeZero N] [NeZero D]

theorem gate_gain (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (ho : OrderPack D γ) (hk : 36/γ^2 ≤ (k:ℝ)^γ)
    {φ : AddChar Γ ℂ → Fin D → ℝ}
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → gateLevel D i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → Fin D → ℝ) (b : Fin D → Fin D → ℝ) (hb : RealGram b)
    (hs : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    {L K p M e : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hp' : 0 < p) (hM : 0 ≤ M)
    (hV : 0 < V) (hloss : LossPack D γ G.V.card p V M)
    (hdiag : ∀ i, (gateLevel D i)^2 * b i i ≤ L * gateLevel D i)
    (hsmall : ∑ x, w x * gramValue b (fun i => layerTest P (gateLevel D) φ i x) ≤
      K * (∑ x, gramValue b (fun i => layerTest P (gateLevel D) φ i x)) + e)
    (hmain : K*L ≤ 487/100*p) (herr : e ≤ p^2*M/500)
    (T : Finset Ω) (β : Ω → ℝ)
    (hβ : ∀ x ∈ T, 0 ≤ β x)
    (X Y : Fin D → Fin D → Ω → G.V → ℝ)
    (hc' : ∀ i j, CenterDom S T β (G.diffWeight π z g w u b i j) (X i j) V)
    (hY : ∀ i j, gateLevel D i ≤ gateLevel D j →
      ∀ x ∈ T, ∀ v, |Y i j x v| ≤ (G.V.card:ℝ)^γ)
    (hm : ∀ i j, gateLevel D i ≤ gateLevel D j →
      ∀ (d : Bool) (n : ℕ), 0 < n → n ≤ 4*D →
      2*(n:ℝ)*(gateLevel D i + gateLevel D j) ≤ 4 →
      ∀ f : Slot n → G.V, models d T β (X i j) (Y i j) f ≤
        ModelBound D γ G.V.card d f) :
    gain P (gateLevel D) φ ≤ 122/25*p * (∑ x, P x^2) + 1/1000*p*M := by
  have hγ : γ ≤ 1 := by linarith [ho.small 0,gateLevel_le (D := D) 0]
  have hn : 1 ≤ (G.V.card:ℝ) := Nat.one_le_cast.mpr G.rows_pos
  have hn' := lt_of_lt_of_le zero_lt_one hn
  refine G.gain_bound π z g ho.pos hγ hk (fun i => (gateLevel_pos i).le) gateLevel_le
    hφ hφ' hf P w hw hp u b hb hs S hS hU (δ := G.cold) (by unfold cold; positivity)
    (B := V*(G.V.card:ℝ)^(-2*γ)) (by positivity)
    (fun i j hij => G.pair_count ho hloss.toSizePack i j hij hV S T β _ (X i j) (Y i j) hβ (hc' i j)
      (hY i j hij) (hm i j hij)) hL hK (by positivity)
    (r := (G.V.card:ℝ)^(-γ)) (by positivity) hdiag hsmall ?_ ?_
  · rw [Fintype.card_fin]
    exact hloss.main hn ho.pos hmain
  rw [Fintype.card_fin]
  exact hloss.error hn' hM herr

end WedgeGrid
end
end Twenty
end

-- WedgeSchedule
section
open scoped Matrix.Norms.L2Operator Classical BigOperators Topology
open Filter Finset
namespace Twenty
noncomputable section
namespace WedgeGrid
open Twenty.WedgeWalk

variable {m k N A D : ℕ} {t γ C θ : ℝ}

def depth (k A : ℕ) (t : ℝ) : ℕ :=
  ⌈(A:ℝ) * Real.log t / (4 * Real.log (k:ℝ))⌉₊

theorem depth_atTop (hk : 1 < k) (ha : 0 < A) :
    Tendsto (depth k A) atTop atTop := by
  have hk' : 0 < Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast hk)
  apply tendsto_nat_ceil_atTop.comp
  change Tendsto (fun t : ℝ => (A:ℝ)*Real.log t / (4*Real.log (k:ℝ))) atTop atTop
  exact (Real.tendsto_log_atTop.const_mul_atTop (by positivity :
    0 < (A:ℝ))).atTop_div_const (by positivity)

theorem depth_bounds (hk : 1 < k) (A : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      t^A ≤ (k:ℝ)^(4*depth k A t) ∧ (k:ℝ)^(4*depth k A t) ≤ t^(A+1) ∧
      (depth k A t:ℝ) ≤ ((A:ℝ)/(4*Real.log (k:ℝ))+1)*t := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hk'' := Real.log_pos hk'
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*Real.log (k:ℝ)))] with t ht hl
  have ht' := lt_of_lt_of_le zero_lt_one ht
  have h₀ : 0 ≤ (A:ℝ)*Real.log t/(4*Real.log (k:ℝ)) :=
    div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg ht)) (by positivity)
  have h₁ : (A:ℝ)*Real.log t ≤ (depth k A t:ℝ)*(4*Real.log (k:ℝ)) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h₂ : (depth k A t:ℝ)-1 < (A:ℝ)*Real.log t/(4*Real.log (k:ℝ)) :=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one h₀)
  have h₃ := (lt_div_iff₀ (by positivity : 0 < 4*Real.log (k:ℝ))).mp h₂
  refine ⟨?_,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,Real.log_pow]
    push_cast
    linarith
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,Real.log_pow]
    push_cast
    linarith
  have h₄ : (A:ℝ)*Real.log t/(4*Real.log (k:ℝ)) ≤ (A:ℝ)*t/(4*Real.log (k:ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos ht']) (by positivity)
  rw [add_mul,div_mul_eq_mul_div]
  linarith

theorem depth_shift (hm : 0 < m) (hk : 1 < k) (A : ℕ)
    (hC : 1 ≤ C) (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in atTop,
      40*(C*depth k A t) / (unitRadius m (scaleT t) + (1:ℝ)) ≤ θ/1000 := by
  let B := (A:ℝ)/(4*Real.log (k:ℝ))+1
  have h₀ := unitIndexCost_pos hm
  filter_upwards [depth_bounds hk A,scaleT_log,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (80000*C*B*unitIndexCost m/θ)] with t hd hl ht h₁
  have ht' : 0 < t := by linarith
  have ht₂ : t^2 ≤ t^100 := pow_le_pow_right₀ ht (by decide)
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hθ).mp h₁) ht'.le
  have h₃ : Real.log (scaleT t:ℝ)/(unitIndexCost m) ≤
      unitRadius m (scaleT t) + (1:ℝ) := (Nat.lt_floor_add_one _).le
  have h₄ := mul_le_mul_of_nonneg_right hd.2.2 (show 0 ≤ C*unitIndexCost m by
    exact mul_nonneg (by linarith) h₀.le)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ h₀
  dsimp [B] at h₂
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_right
    ((ht₂.trans (by linarith only [hl.2.1] : t^100 ≤ 2 * Real.log (scaleT t:ℝ))).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ h₀).mp h₃) (by norm_num : (0:ℝ) ≤ 2))) hθ.le]

/-- All moment costs to be absorbed by a fixed depth exponent. -/
structure LongEnough (D : ℕ) (γ : ℝ) (P : ℕ → ℕ) (A : ℕ) : Prop where
  pos : 0 < A
  gamma : γ ≤ 1
  large : 102 ≤ A*γ
  moment : ∀ j ≤ 4*D, 101*(P j:ℝ)+1 ≤ A*γ

theorem exists_longEnough (D : ℕ) (P : ℕ → ℕ) (hγ : 0 < γ) (h₁ : γ ≤ 1) :
    ∃ A : ℕ, LongEnough D γ P A := by
  have hl : Tendsto (fun A : ℕ => (A:ℝ)*γ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hγ
  have he : ∀ᶠ A : ℕ in atTop, ∀ j ≤ 4*D, 101*(P j:ℝ)+1 ≤ A*γ := by
    have he' : ∀ᶠ A : ℕ in atTop, ∀ j : Fin (4*D+1), 101*(P j.val:ℝ)+1 ≤ A*γ :=
      eventually_all.mpr fun j => hl.eventually (eventually_ge_atTop _)
    exact he'.mono fun A h j hj => h ⟨j,by omega⟩
  obtain ⟨A,hA,hB,hC⟩ := ((eventually_gt_atTop 0).and
    ((hl.eventually (eventually_ge_atTop 102)).and he)).exists
  exact ⟨A,hA,h₁,hB,hC⟩

variable {P : ℕ → ℕ} {n L : ℝ}

theorem LongEnough.size (ha : LongEnough D γ P A) (hγ : 0 < γ) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℝ, t^A ≤ n →
      SizePack D γ n ∧ t^102 ≤ n^γ := by
  have he : ∀ᶠ t : ℝ in atTop, ∀ j : Fin (4*D+1), costFactor j.val ≤ t^102 :=
    eventually_all.mpr fun j => (tendsto_pow_atTop (by decide : 102 ≠ 0)).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1:ℝ),he,
    (tendsto_pow_atTop (by decide : 102 ≠ 0)).eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_pow_atTop (by decide : 102 ≠ 0)).eventually (eventually_ge_atTop ((2:ℝ)^(4*D)))]
    with t ht hcost h₁ h₂ n hn
  have ht' := (lt_of_lt_of_le zero_lt_one ht).le
  have hh : t^102 ≤ n^γ := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity : 0 ≤ t^A) hn hγ.le)
    rw [← Real.rpow_natCast_mul ht',← Real.rpow_natCast t 102]
    exact Real.rpow_le_rpow_of_exponent_le ht (by simpa using ha.large)
  exact ⟨⟨h₁.trans hh,h₂.trans hh,fun j hj =>
    (hcost ⟨j,by omega⟩).trans hh⟩,hh⟩

theorem LongEnough.loss (ha : LongEnough D γ P A) (hγ : 0 < γ) :
    ∀ᶠ t : ℝ in atTop, ∀ n p M V : ℝ, t^A ≤ n → 0 ≤ p → 0 ≤ M →
      1 ≤ p*t^101 → V ≤ M*t^101 → LossPack D γ n p V M := by
  filter_upwards [ha.size hγ,eventually_ge_atTop (200*(D:ℝ)),
    eventually_ge_atTop (20000*(D:ℝ)^2),eventually_ge_atTop (0:ℝ)]
    with t ht h₁ h₂ h₀ n p M V hn hp hM hp' hV
  obtain ⟨hs,h₃⟩ := ht n hn
  refine ⟨hs, ?_, ?_⟩
  · refine (h₁.trans ?_).trans (mul_le_mul_of_nonneg_left h₃ hp)
    rw [show 102 = 101 + 1 by decide,pow_succ,← mul_assoc]
    exact le_mul_of_one_le_left h₀ hp'
  refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  rw [show t*(M*t^101) = M*t^102 by ring]
  exact mul_le_mul_of_nonneg_left h₃ hM

def spare (D A : ℕ) := A + (A+1)*(2+2*D)

theorem LongEnough.moment_le (ha : LongEnough D γ P A)
    (hγ : 0 < γ) (ht : 2 ≤ t) (hn : t^A ≤ n) (hL : 0 ≤ L) (hL' : L ≤ t^101)
    {j : ℕ} (hj : j ≤ 4*D) : L^(P j)*t ≤ n^γ := by
  have h := ha.moment j hj
  have ht' : 1 ≤ t := by linarith
  have ht₀ : 0 ≤ t := by linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hL' (P j)) ht₀).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity : 0 ≤ t^A) hn hγ.le)
  rw [← pow_mul,← pow_succ,← Real.rpow_natCast_mul ht₀,← Real.rpow_natCast t (101*P j+1)]
  apply Real.rpow_le_rpow_of_exponent_le ht'
  push_cast
  exact h

theorem LongEnough.model (ha : LongEnough D γ P A) (hγ : 0 < γ)
    (ht : 2 ≤ t) (hn : t^A ≤ n) (hn' : n ≤ t^(A+1))
    (hL : 0 ≤ L) (hL' : L ≤ t^101) {j : ℕ} (hj : j ≤ 4*D)
    {g : ℝ} (hg : g ≤ (t^spare D A)⁻¹) {α : Type*} (d : Bool) (f : Slot j → α) :
    L^(P j)*(g + if regular d f then 1 else 0) ≤ ModelBound D γ n d f := by
  have ht' : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h := ha.moment_le hγ ht hn hL hL' hj
  rw [ModelBound]
  split
  · have hg' := hg.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ht'))
    exact (mul_le_mul_of_nonneg_left (by linarith : g+1 ≤ t) (by positivity)).trans h
  rw [add_zero]
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  have hp : L^(P j) ≤ t^A := by
    refine (pow_le_pow_left₀ hL hL' (P j)).trans ?_
    rw [← pow_mul]
    apply pow_le_pow_right₀ ht'
    suffices (101:ℝ)*(P j:ℝ) ≤ A by exact_mod_cast this
    linarith [ha.moment j hj,mul_le_mul_of_nonneg_left ha.gamma
      (Nat.cast_nonneg (α := ℝ) A)]
  have hq : n^(2+2*D) ≤ t^((A+1)*(2+2*D)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hn₀.le hn' _
  rw [Real.rpow_neg hn₀.le,show 2+2*(D:ℝ) = ((2+2*D:ℕ):ℝ) by push_cast; rfl,
    Real.rpow_natCast,mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
    spare,pow_add t A]
  exact mul_le_mul hp hq (by positivity) (by positivity)

/-- A single choice of the geometric constants before passing to the scale. -/
structure Plan (m D : ℕ) (P : ℕ → ℕ) where
  γ : ℝ
  k : ℕ
  A : ℕ
  C : ℝ
  order : OrderPack D γ
  long : LongEnough D γ P A
  base : 1 < k
  large : 36 / γ^2 ≤ (k:ℝ)^γ
  one : 1 ≤ C
  geometry : ∀ [_i : NeZero k], ∀ᶠ N : ℕ in atTop, Nonempty (WedgeGrid m k N γ C)

theorem choose_plan (hm : 0 < m) (D : ℕ) [NeZero D] (P : ℕ → ℕ) :
    Nonempty (Plan m D P) := by
  obtain ⟨γ,ho⟩ := exists_orderPack D
  have hγ : γ ≤ 1 := by linarith [ho.small 0,gateLevel_le (D := D) 0]
  obtain ⟨A,ha⟩ := exists_longEnough D P ho.pos hγ
  have hlarge : Tendsto (fun k : ℕ => (k:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop ho.pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,h₁,hkg⟩ := ((eventually_gt_atTop 1).and
    ((hlarge.eventually (eventually_ge_atTop (36 / γ^2))).and (wedge_grid hm ho.pos))).exists
  let : NeZero k := ⟨by omega⟩
  obtain ⟨C,hC,hg⟩ := hkg
  exact ⟨γ,k,A,C,ho,ha,hk,h₁,hC,fun {_} => hg⟩

instance (p : Plan m D P) : NeZero p.k := ⟨(one_pos.trans p.base).ne'⟩

theorem Plan.schedule (p : Plan m D P) (hm : 0 < m) (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in atTop, ∃ N : ℕ, 0 < N ∧
      40*(p.C*N) / (unitRadius m (scaleT t) + (1:ℝ)) ≤ θ/1000 ∧
      ∃ G : WedgeGrid m p.k N p.γ p.C,
        t^p.A ≤ (G.V.card:ℝ) ∧ (G.V.card:ℝ) ≤ t^(p.A+1) ∧
        ∀ x M V : ℝ, 0 ≤ x → 0 ≤ M → 1 ≤ x*t^101 → V ≤ M*t^101 →
          LossPack D p.γ G.V.card x V M := by
  have h := depth_atTop p.base p.long.pos
  filter_upwards [h.eventually p.geometry,h.eventually (eventually_gt_atTop 0),
    depth_shift hm p.base p.A p.one hθ,depth_bounds p.base p.A,p.long.loss p.order.pos]
    with t hg hN hh hd hl
  obtain ⟨G⟩ := hg
  have hrow : (G.V.card:ℝ) = (p.k:ℝ)^(4*depth p.k p.A t) := by rw [G.rows,Nat.cast_pow]
  refine ⟨_,hN,hh,G,hd.1.trans_eq hrow.symm,hrow.le.trans hd.2.1,?_⟩
  exact fun x M V => hl _ x M V (hd.1.trans_eq hrow.symm)

end WedgeGrid
end
end Twenty
end

