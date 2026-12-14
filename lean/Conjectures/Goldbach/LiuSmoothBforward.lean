import Mathlib
import Conjectures.Goldbach.LiuSmoothArecover
import Conjectures.Goldbach.LiuSmoothBtodiag
import Conjectures.Goldbach.LiuSmoothBrestrict
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.RhSchoenfeldPsi

open scoped Classical
noncomputable section
namespace LiuBridge

def grh : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

def small (W : ℝ → ℂ) : Prop :=
  (ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0) ∧
    tsupport W ⊆ Set.Ioo 0 1

def V (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m
def seg (n : ℕ) := Finset.Icc 1 (n - 1)
def seq (W : ℝ → ℂ) (n m : ℕ) : ℂ := (V m : ℂ) * W ((m:ℝ) / n)
def row (W : ℝ → ℂ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ m ∈ seg n, seq W n m * χ (m : ZMod n)
def prow (W : ℝ → ℂ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ m ∈ seg n, seq W n m * χ.primitiveCharacter (m : ZMod χ.conductor)
def zeros (W : ℝ → ℂ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑' γ : ℝ,
    let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let L := χ.primitiveCharacter.completedLFunction
    if L s = 0 then ((analyticOrderAt L s).toNat:ℂ)*mellin W s*
      Complex.exp (((1*γ*Real.log n:ℝ):ℂ)*Complex.I) else 0
def diag (W : ℝ → ℂ) (n : ℕ) : ℝ := ∑ m ∈ seg n, ‖seq W n m‖^2
def mt (W : ℝ → ℂ) (n : ℕ) : ℝ :=
  1 * Real.log n * (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) +
    (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
def refl (W : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ seg n, seq W n m * star (seq W n (n-m))
def oddAvg (n : ℕ) [NeZero n] (g : DirichletCharacter ℂ n → ℂ) : ℝ :=
  2/(n.totient:ℝ) * ∑ χ : DirichletCharacter ℂ n,
    if χ (-1 : ZMod n) = -1 then ‖g χ‖^2 else 0

end LiuBridge
end

open scoped Classical ComplexConjugate
noncomputable section
namespace LiuBridge

open Finset

private theorem bridge_conj_inv {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) {a : ZMod n} (ha : IsUnit a) :
    conj (χ a) = χ a⁻¹ := by
  have hnorm : ‖χ a‖ = 1 := by
    obtain ⟨u, rfl⟩ := ha
    exact χ.unit_norm_eq_one u
  have hmul : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  rw [← Complex.inv_eq_conj hnorm]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

private theorem bridge_recover (W : ℝ → ℂ) {n m : ℕ} [NeZero n] (hm : m ∈ seg n) :
    (∑ χ : DirichletCharacter ℂ n, χ (m : ZMod n) * conj (row W n χ)) =
      if Nat.Coprime m n then (n.totient : ℂ) * conj (seq W n m) else 0 := by
  by_cases hc : Nat.Coprime m n
  · rw [ite_eq_left hc]
    have hu := (ZMod.isUnit_iff_coprime m n).mpr hc
    have hrec : (∑ χ : DirichletCharacter ℂ n, conj (χ (m : ZMod n)) * row W n χ) =
        (n.totient : ℂ) * seq W n m := by
      have hswap (χ : DirichletCharacter ℂ n) :
          conj (χ (m : ZMod n)) * row W n χ =
            ∑ k ∈ seg n, (χ (m : ZMod n)⁻¹ * χ (k : ZMod n)) * seq W n k := by
        rw [bridge_conj_inv χ hu, row, mul_sum]
        exact sum_congr rfl (fun k _ => by ring)
      rw [sum_congr rfl (fun χ _ => hswap χ), sum_comm]
      simp only [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      rw [sum_eq_single_of_mem m hm]
      · rw [ite_eq_left rfl]
      · intro k hk hne
        have hcast : (m : ZMod n) ≠ (k : ZMod n) := by
          intro h
          have hval := congrArg ZMod.val h
          simp only [seg, mem_Icc] at hm hk
          rw [ZMod.val_natCast_of_lt (by omega : m < n),
            ZMod.val_natCast_of_lt (by omega : k < n)] at hval
          exact hne hval.symm
        rw [ite_eq_right hcast, zero_mul]
    simpa only [map_sum, map_mul, starRingEnd_self_apply,
      Complex.conj_natCast] using congrArg (starRingEnd ℂ) hrec
  · have hu := (ZMod.isUnit_iff_coprime m n).not.mpr hc
    rw [ite_eq_right hc]
    exact sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ hu, zero_mul]

private theorem bridge_weight {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ) :
    2 * ((if χ (-1 : ZMod n) = -1 then ‖z‖ ^ 2 else 0 : ℝ) : ℂ) =
      (1 - χ (-1 : ZMod n)) * (z * conj z) := by
  rw [Complex.mul_conj']
  rcases χ.even_or_odd with he | ho
  · have h : χ (-1 : ZMod n) = 1 := he
    rw [h, ite_eq_right (by norm_num : ¬ (1 : ℂ) = -1)]
    simp
  · have h : χ (-1 : ZMod n) = -1 := ho
    rw [h, ite_eq_left rfl, Complex.ofReal_pow]
    ring

private theorem bridge_expand (W : ℝ → ℂ) {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) :
    (1 - χ (-1 : ZMod n)) * (row W n χ * conj (row W n χ)) =
      ∑ m ∈ seg n, seq W n m *
        (χ (m : ZMod n) * conj (row W n χ) -
          χ ((n-m : ℕ) : ZMod n) * conj (row W n χ)) := by
  conv_lhs => arg 2; arg 1; unfold row
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by
    simp only [seg, mem_Icc] at hm
    omega
  have hr : χ ((n-m : ℕ) : ZMod n) = χ (-1) * χ (m : ZMod n) := by
    rw [Nat.cast_sub hmn, ZMod.natCast_self, zero_sub, ← map_mul, neg_one_mul]
  rw [hr]
  ring

theorem odd_projection (W : ℝ → ℂ) (n : ℕ) [NeZero n] (hn : 2 < n) :
    (oddAvg n (row W n) : ℂ) =
      ∑ m ∈ seg n, if Nat.Coprime m n then
        ((‖seq W n m‖ ^ 2 : ℝ) : ℂ) - seq W n m * star (seq W n (n-m)) else 0 := by
  have hφ : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < n)).ne'
  apply mul_left_cancel₀ hφ
  rw [oddAvg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_sum, ← mul_assoc, mul_div_cancel₀ _ hφ, mul_sum]
  rw [sum_congr rfl (fun χ _ => bridge_weight χ (row W n χ)),
    sum_congr rfl (fun χ _ => bridge_expand W χ), sum_comm, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by
    simp only [seg, mem_Icc] at hm
    omega
  have href : n-m ∈ seg n := by
    simp only [seg, mem_Icc] at hm ⊢
    omega
  rw [← mul_sum, sum_sub_distrib, bridge_recover W hm, bridge_recover W href]
  simp only [Nat.coprime_self_sub_left hmn]
  split_ifs
  · rw [Complex.star_def, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  · ring

end LiuBridge
end

noncomputable section
namespace LiuBridge
open GoldbachR581 Filter Complex Set MeasureTheory
open scoped Classical Topology ContDiff

/-- A coordinate of the translated weight on the logarithmic scale. -/
def lweight (W : ℝ → ℂ) (n : ℕ) (L : ℂ →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  L (W (Real.exp (t - Real.log n)))

theorem lweight_smooth {W : ℝ → ℂ} (hw : small W) (n : ℕ) (L : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (lweight W n L) := by
  have h := hw.1.1
  unfold lweight
  fun_prop

theorem lweight_support {W : ℝ → ℂ} (hw : small W) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ L : ℂ →L[ℝ] ℝ,
      tsupport (lweight W n L) ⊆ Icc 1 (Real.log n) := by
  have ht : IsCompact (tsupport W) := hw.1.2.1
  have hl : ContinuousOn Real.log (tsupport W) := fun x hx =>
    (Real.continuousAt_log (ne_of_gt (hw.1.2.2 hx))).continuousWithinAt
  obtain ⟨a, ha⟩ := (ht.image_of_continuousOn hl).bddBelow
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 - a)))
  refine ⟨M, fun n hn L => closure_minimal ?_ isClosed_Icc⟩
  intro t h
  have he : W (Real.exp (t - Real.log n)) ≠ 0 := by
    intro he
    exact h (by simp [lweight, he])
  have ht' := subset_tsupport W he
  have hlo : a ≤ Real.log (Real.exp (t - Real.log n)) := ha (mem_image_of_mem _ ht')
  have hhi := Real.log_nonpos (Real.exp_pos _).le (hw.2 ht').2.le
  rw [Real.log_exp] at hlo hhi
  have hn' : 1 - a ≤ Real.log n := hM n hn
  exact ⟨by linarith, by linarith⟩

/-- The change of variables rolls the Mellin measure into the exponential. -/
theorem log_mellin (W : ℝ → ℂ) (z : ℂ) :
    mellin W z = ∫ t : ℝ, W (Real.exp t) * Complex.exp (z * (t : ℂ)) := by
  have him : Real.exp '' (univ : Set ℝ) = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  rw [mellin, ← him, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    Real.exp_injective.injOn, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul, smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp,
    ← mul_assoc, ← Complex.exp_add, mul_comm _ (W _)]
  congr 2
  ring

theorem log_mellin_shift (W : ℝ → ℂ) (n : ℕ) (z : ℂ) :
    (∫ t : ℝ, W (Real.exp (t - Real.log n)) * Complex.exp (z * (t : ℂ))) =
    Complex.exp (z * (Real.log n : ℂ)) * mellin W z := by
  rw [log_mellin, ← integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun t : ℝ => W (Real.exp (t - Real.log n)) * Complex.exp (z * (t : ℂ))) (Real.log n)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem log_laplace {W : ℝ → ℂ} {n : ℕ} (hw : small W)
    (hs : ∀ L : ℂ →L[ℝ] ℝ, tsupport (lweight W n L) ⊆ Icc 1 (Real.log n)) (z : ℂ) :
    laplaceTransform (lweight W n reCLM) z + Complex.I * laplaceTransform (lweight W n imCLM) z =
      Complex.exp (z * (Real.log n : ℂ)) * mellin W z := by
  have hi (L : ℂ →L[ℝ] ℝ) : Integrable (fun t : ℝ =>
      (lweight W n L t : ℂ) * Complex.exp (z * (t : ℂ))) := by
    have hc := (lweight_smooth hw n L).continuous
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_support_subset_isCompact (K := Icc 1 (Real.log n)) isCompact_Icc ?_)
    intro t ht
    apply (hs L)
    apply subset_tsupport
    intro he
    apply ht
    simp [he]
  rw [← log_mellin_shift, laplaceTransform, laplaceTransform, ← integral_const_mul,
    ← integral_add (hi reCLM) ((hi imCLM).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  let w := W (Real.exp (t - Real.log n))
  change (w.re : ℂ) * Complex.exp _ + Complex.I * ((w.im : ℂ) * Complex.exp _) =
    w * Complex.exp _
  nth_rw 3 [← Complex.re_add_im w]
  ring



def bridgeLine (γ : ℝ) : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I

theorem exp_line {n : ℕ} [NeZero n] (γ : ℝ) :
    Complex.exp (bridgeLine γ * (Real.log n : ℂ)) =
      (Real.sqrt n : ℂ) * Complex.exp (((1 * γ * Real.log n : ℝ) : ℂ) * Complex.I) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : (Real.sqrt n : ℂ) = Complex.exp ((Real.log n : ℂ) / 2) := by
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div, ← Complex.ofReal_exp,
      Real.exp_half, Real.exp_log hn]
  rw [he, ← Complex.exp_add]
  congr 1
  unfold bridgeLine
  push_cast
  ring

theorem conductor_ne_one {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (ho : χ (-1 : ZMod n) = -1) : χ.conductor ≠ 1 := by
  intro h1
  have he := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
  have he' : χ (-1 : ZMod n) = 1 := he.symm ▸ DirichletCharacter.even_one
  rw [he'] at ho
  norm_num at ho


theorem log_weights_eval (W : ℝ → ℂ) (n m : ℕ) [NeZero n] (hm : m ≠ 0)
    (L : ℂ →L[ℝ] ℝ) :
    lweight W n L (Real.log m) = L (W ((m : ℝ) / n)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [lweight, Real.exp_sub, Real.exp_log hm', Real.exp_log hn']

theorem mangoldt_coord {W : ℝ → ℂ} (hw : small W) {n : ℕ} [NeZero n]
    {q : ℕ} (χ : DirichletCharacter ℂ q) (L : ℂ →L[ℝ] ℝ) :
    mangoldtSum χ (lweight W n L) =
      ∑ m ∈ seg n, (χ (m : ZMod q) * (V m : ℂ)) * (L (W ((m : ℝ) / n)) : ℂ) := by
  rw [mangoldtSum, tsum_eq_sum (s := seg n)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [log_weights_eval W n m (by
      have h1 := (Finset.mem_Icc.mp hm).1
      omega)]
    rfl
  · intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    have hnm : n ≤ m := by
      simp only [seg, Finset.mem_Icc] at hm
      omega
    have hz : W ((m : ℝ) / n) = 0 := by
      by_contra h
      have hlt : (m : ℝ) / n < 1 := (hw.2 (subset_tsupport W h)).2
      have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
      exact (not_lt_of_ge (by exact_mod_cast hnm : (n : ℝ) ≤ m)) ((div_lt_one hn).mp hlt)
    rw [log_weights_eval W n m hm0, hz, map_zero, ofReal_zero, mul_zero]

theorem prow_coord {W : ℝ → ℂ} (hw : small W) {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) :
    prow W n χ = mangoldtSum χ.primitiveCharacter (lweight W n reCLM) +
      Complex.I * mangoldtSum χ.primitiveCharacter (lweight W n imCLM) := by
  rw [prow, mangoldt_coord hw, mangoldt_coord hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  let w := W ((m : ℝ) / n)
  let c := χ.primitiveCharacter (m : ZMod χ.conductor)
  change (V m : ℂ) * w * c =
    c * (V m : ℂ) * w.re + Complex.I * (c * (V m : ℂ) * w.im)
  nth_rw 1 [← Complex.re_add_im w]
  ring


def logMass (W : ℝ → ℂ) (L : ℂ →L[ℝ] ℝ) : ℝ :=
  ∫ t : ℝ, ‖L (W (Real.exp t))‖

def logBound (W : ℝ → ℂ) (L : ℂ →L[ℝ] ℝ) : ℝ :=
  ∑' k : ℕ, logMass W L * Real.exp ((k : ℝ) * (-2))

theorem logBound_nonneg (W : ℝ → ℂ) (L : ℂ →L[ℝ] ℝ) : 0 ≤ logBound W L := by
  have h0 : 0 ≤ logMass W L := integral_nonneg fun _ => norm_nonneg _
  exact tsum_nonneg fun _ => mul_nonneg h0 (Real.exp_pos _).le

theorem trivial_bound
    (hbound : ∀ {h : ℝ → ℝ}, Integrable h → ∀ {a : ℝ}, Function.support h ⊆ Ici a →
       ∀ {z : ℂ}, z.re ≤ 0 →
       ‖laplaceTransform h z‖ ≤ (∫ s : ℝ, ‖h s‖) * Real.exp (z.re * a))
    {W : ℝ → ℂ} (hw : small W) {n : ℕ} (L : ℂ →L[ℝ] ℝ)
    (hs : tsupport (lweight W n L) ⊆ Icc 1 (Real.log n))
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑' k : ℕ, laplaceTransform (lweight W n L) (dirichletTrivialZero χ k)‖ ≤
      logBound W L := by
  have hc : HasCompactSupport (lweight W n L) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hi : Integrable (lweight W n L) :=
    (lweight_smooth hw n L).continuous.integrable_of_hasCompactSupport hc
  have hmass : (∫ t : ℝ, ‖lweight W n L t‖) = logMass W L :=
    integral_sub_right_eq_self (fun t : ℝ => ‖L (W (Real.exp t))‖) (Real.log n)
  have h0 : 0 ≤ logMass W L := integral_nonneg fun _ => norm_nonneg _
  have hS := (Real.summable_exp_nat_mul_iff.mpr (show (-2 : ℝ) < 0 by norm_num)).mul_left
    (logMass W L)
  have hle (k : ℕ) : ‖laplaceTransform (lweight W n L) (dirichletTrivialZero χ k)‖ ≤
      logMass W L * Real.exp ((k : ℝ) * (-2)) := by
    have hz : (dirichletTrivialZero χ k).re ≤ (k : ℝ) * (-2) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp <;> linarith
    have hneg : (dirichletTrivialZero χ k).re ≤ 0 :=
      hz.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by norm_num))
    refine (hbound hi ((subset_tsupport _).trans (hs.trans Icc_subset_Ici_self)) hneg).trans ?_
    rw [hmass, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) h0
  have hsum := hS.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle hS)

/-- On the open critical strip completion does not change the vanishing order. -/
theorem completed_order {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re ∈ Set.Ioo (0 : ℝ) 1) :
    dirichletOrder χ z = ((analyticOrderAt χ.completedLFunction z).toNat : ℤ) := by
  have h0 : z ≠ 0 := by
    intro h
    exact hz.1.ne (by rw [h, zero_re])
  have h1 : z ≠ 1 := by
    intro h
    exact hz.2.ne (by rw [h, one_re])
  have ha : AnalyticAt ℂ χ.completedLFunction z := by
    have hd : DifferentiableOn ℂ χ.completedLFunction
        (({0}ᶜ ∩ {1}ᶜ) : Set ℂ) := fun w hw =>
      (χ.differentiableAt_completedLFunction w (.inl hw.1) (.inl hw.2)).differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_compl_singleton.inter isOpen_compl_singleton) z ⟨h0, h1⟩
  have hi : Differentiable ℂ (fun w => (χ.gammaFactor w)⁻¹) := by
    rcases χ.even_or_odd with he | ho
    · simp_rw [he.gammaFactor_def]
      exact differentiable_Gammaℝ_inv
    · simp_rw [ho.gammaFactor_def]
      exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have hg : χ.gammaFactor z ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos hz.1
    · rw [ho.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; exact add_pos hz.1 zero_lt_one)
  have he : χ.LFunction =ᶠ[𝓝[≠] z]
      (fun w => (χ.gammaFactor w)⁻¹) * χ.completedLFunction := by
    filter_upwards [(eventually_ne_nhds h0).filter_mono nhdsWithin_le_nhds] with w hw
    rw [χ.LFunction_eq_completed_div_gammaFactor w (.inl hw), div_eq_mul_inv, mul_comm]
    rfl
  rw [dirichletOrder, meromorphicOrderAt_congr he,
    meromorphicOrderAt_mul_of_ne_zero (hi.analyticAt z) (inv_ne_zero hg),
    ha.meromorphicOrderAt_eq]
  cases analyticOrderAt χ.completedLFunction z <;> rfl



theorem critical_support (hg : grh) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (F : ℂ → ℂ) :
    Function.support (dirichletCriticalZeroTerm χ F) ⊆ Set.range bridgeLine := by
  intro z hz
  have hne := Function.mem_support.mp hz
  unfold dirichletCriticalZeroTerm at hne
  split at hne
  next h =>
    have hn : χ.completedLFunction z = 0 := by
      by_contra hn
      rw [completed_order χ h, analyticOrderAt_eq_zero.mpr (.inr hn)] at hne
      simp at hne
    have hz0 : z ≠ 0 := by
      intro he
      exact h.1.ne (by rw [he, zero_re])
    have hL : χ.LFunction z = 0 := by
      rw [χ.LFunction_eq_completed_div_gammaFactor z (.inl hz0), hn, zero_div]
    have hre := hg q χ hp z h.1 h.2 hL
    refine ⟨z.im, Complex.ext ?_ ?_⟩ <;> simp [bridgeLine, hre]
  next => exact False.elim (hne rfl)

theorem critical_sum (hg : grh) {W : ℝ → ℂ} (hw : small W) {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n)
    (hs : ∀ L : ℂ →L[ℝ] ℝ, tsupport (lweight W n L) ⊆ Icc 1 (Real.log n))
    (hsum : ∀ {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {h : ℝ → ℝ},
      ContDiff ℝ ∞ h → ∀ {a b : ℝ}, tsupport h ⊆ Icc a b →
      Summable (fun z : ℂ => ‖dirichletCriticalZeroTerm ψ (laplaceTransform h) z‖)) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    (Real.sqrt n : ℂ) * zeros W n χ =
      (∑' z, dirichletCriticalZeroTerm χ.primitiveCharacter
        (laplaceTransform (lweight W n reCLM)) z) +
      Complex.I * ∑' z, dirichletCriticalZeroTerm χ.primitiveCharacter
        (laplaceTransform (lweight W n imCLM)) z := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let F (L : ℂ →L[ℝ] ℝ) : ℂ → ℂ :=
    dirichletCriticalZeroTerm ψ (laplaceTransform (lweight W n L))
  have hline : Function.Injective bridgeLine := by
    intro x y h
    simpa [bridgeLine] using congrArg Complex.im h
  have hsub (L : ℂ →L[ℝ] ℝ) : Function.support (F L) ⊆ Set.range bridgeLine :=
    critical_support hg ψ χ.primitiveCharacter_isPrimitive _
  have hS (L : ℂ →L[ℝ] ℝ) : Summable (fun γ => F L (bridgeLine γ)) :=
    (hsum ψ (lweight_smooth hw n L) (hs L)).of_norm.comp_injective hline
  change (Real.sqrt n : ℂ) * zeros W n χ =
    (∑' z, F reCLM z) + Complex.I * ∑' z, F imCLM z
  rw [← hline.tsum_eq (hsub reCLM), ← hline.tsum_eq (hsub imCLM),
    ← tsum_mul_left (a := Complex.I), ← (hS reCLM).tsum_add ((hS imCLM).mul_left Complex.I),
    zeros, ← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  let z := bridgeLine γ
  have hz : z.re ∈ Ioo (0 : ℝ) 1 := by norm_num [z, bridgeLine]
  change (Real.sqrt n : ℂ) * (if ψ.completedLFunction z = 0 then
      ((analyticOrderAt ψ.completedLFunction z).toNat : ℂ) * mellin W z *
        Complex.exp (((1 * γ * Real.log n : ℝ) : ℂ) * Complex.I) else 0) =
    F reCLM z + Complex.I * F imCLM z
  simp only [F, dirichletCriticalZeroTerm, ite_eq_left hz, completed_order ψ hz, Int.cast_natCast]
  by_cases h0 : ψ.completedLFunction z = 0
  · rw [ite_eq_left h0]
    have htr := log_laplace hw hs z
    rw [show Complex.exp (z * (Real.log n : ℂ)) = _ from exp_line (n := n) γ] at htr
    linear_combination - ((analyticOrderAt ψ.completedLFunction z).toNat : ℂ) * htr
  · rw [ite_eq_right h0, analyticOrderAt_eq_zero.mpr (.inr h0)]
    simp


/-- The only uniform error in the spectral formula comes from the trivial zeros. -/
theorem spectral_of_explicit_formula
    (hbound : ∀ {h : ℝ → ℝ}, Integrable h → ∀ {a : ℝ}, Function.support h ⊆ Ici a →
       ∀ {z : ℂ}, z.re ≤ 0 →
       ‖laplaceTransform h z‖ ≤ (∫ s : ℝ, ‖h s‖) * Real.exp (z.re * a))
    (hsum : ∀ {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {h : ℝ → ℝ},
      ContDiff ℝ ∞ h → ∀ {a b : ℝ}, tsupport h ⊆ Icc a b →
      Summable (fun z : ℂ => ‖dirichletCriticalZeroTerm ψ (laplaceTransform h) z‖))
    (hfull : ∀ {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}, ψ.IsPrimitive →
      ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → ∀ {a b : ℝ}, tsupport h ⊆ Icc a b → 0 < a →
        mangoldtSum ψ h = (if N = 1 then laplaceTransform h 1 else 0) -
          (∑' k, laplaceTransform h (dirichletTrivialZero ψ k)) -
          ∑' z, dirichletCriticalZeroTerm ψ (laplaceTransform h) z)
    (hg : grh) (W : ℝ → ℂ) (hw : small W) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M ≤ n →
      ∀ χ : DirichletCharacter ℂ n, χ (-1 : ZMod n) = -1 →
      ‖(Real.sqrt n : ℂ) * zeros W n χ + prow W n χ‖ ≤ C := by
  obtain ⟨M, hM⟩ := lweight_support hw
  refine ⟨logBound W reCLM + logBound W imCLM + 1, add_pos_of_nonneg_of_pos (add_nonneg (logBound_nonneg _ _) (logBound_nonneg _ _))
      zero_lt_one, M, ?_⟩
  intro n hn hmn χ ho
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs := hM n hmn
  let T (L : ℂ →L[ℝ] ℝ) := ∑' k, laplaceTransform (lweight W n L)
    (dirichletTrivialZero χ.primitiveCharacter k)
  have hT (L : ℂ →L[ℝ] ℝ) : ‖T L‖ ≤ logBound W L :=
    trivial_bound hbound hw L (hs L) χ.primitiveCharacter
  have hf (L : ℂ →L[ℝ] ℝ) :=
    hfull χ.primitiveCharacter_isPrimitive (lweight_smooth hw n L) (hs L) zero_lt_one
  have he : (Real.sqrt n : ℂ) * zeros W n χ + prow W n χ =
      -(T reCLM + Complex.I * T imCLM) := by
    rw [critical_sum hg hw χ hs hsum, prow_coord hw χ, hf reCLM, hf imCLM,
      ite_eq_right (conductor_ne_one ho), ite_eq_right (conductor_ne_one ho)]
    unfold T
    ring
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  exact (add_le_add (hT reCLM) (hT imCLM)).trans (le_add_of_nonneg_right zero_le_one)

theorem spectral (hg : grh) (W : ℝ → ℂ) (hw : small W) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M ≤ n →
      ∀ χ : DirichletCharacter ℂ n, χ (-1 : ZMod n) = -1 →
      ‖(Real.sqrt n : ℂ) * zeros W n χ + prow W n χ‖ ≤ C :=
  spectral_of_explicit_formula
    @GoldbachR581.norm_laplaceTransform_le_of_re_nonpos
    @GoldbachR581.summable_norm_laplace_dirichletCriticalZero
    @GoldbachR581.mangoldtSum_eq_full_zero_sums hg W hw

end LiuBridge
end

open scoped Classical Topology
open Finset MeasureTheory Filter
noncomputable section
namespace LiuBridge

private def diagSch : Prop :=
  (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x|
        ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

private def dP : ℝ := 1000 + 1 / (8 * Real.pi)

private theorem dP_pos : 0 < dP := by unfold dP; positivity

private theorem diagPsi (hSch : diagSch) (hg : grh) {n : ℝ} (hn : 1 ≤ n)
    (hl : 1 ≤ Real.log n) {x : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n) :
    |Chebyshev.psi x - x| ≤ dP * (Real.sqrt n * Real.log n ^ 2) := by
  have hr : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs _ hz
    have h : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
    have hc : (1 : DirichletCharacter ℂ 1).IsPrimitive := DirichletCharacter.conductor_one
    have he := hg 1 1 hc s (by linarith) h (by rwa [DirichletCharacter.LFunction_modOne_eq])
    linarith
  by_cases hx' : 73.2 ≤ x
  · have h := hSch hr x hx'
    have hi : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by ext; simp [Nat.succ_le_iff]
    rw [hi] at h
    refine h.trans ?_
    rw [div_eq_mul_one_div, mul_comm (_ * _)]
    have hlx := Real.log_nonneg (show 1 ≤ x by linarith)
    have he : 1 / (8 * Real.pi) ≤ dP := by unfold dP; linarith
    have hlog := Real.log_le_log (by linarith : 0 < x) hxn
    gcongr
    exact dP_pos.le
  · have hp := Chebyshev.psi_le_const_mul_self hx
    have he : Chebyshev.psi x ≤ 7 * x := by
      apply hp.trans
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) hx
    have ha : |Chebyshev.psi x - x| ≤ 1000 := by
      rw [abs_le]
      constructor <;> linarith [Chebyshev.psi_nonneg x]
    have hn' : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn
    have hd : 1000 ≤ dP := by unfold dP; exact le_add_of_nonneg_right (by positivity)
    exact ha.trans (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 1000)
      (one_le_mul_of_one_le_of_one_le hn' (one_le_pow₀ hl)) |>.trans
        (mul_le_mul_of_nonneg_right hd (by positivity)))

private theorem diag_pnt (hSch : diagSch) (hg : grh) {g : ℝ → ℝ}
    (hd : ContDiff ℝ 1 g) (hs : ∀ x ∉ Set.Ioo (0:ℝ) 1, g x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → 1 ≤ Real.log n →
      |(∑ m ∈ seg n, g ((m:ℝ) / n) * V m) -
        (n:ℝ) * (∫ u in Set.Ioi (0:ℝ), g u)| ≤ C * (Real.sqrt n * Real.log n ^ 2) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hd.continuous_deriv le_rfl).continuousOn (s := Set.Icc (0:ℝ) 1))
  have hp := dP_pos
  refine ⟨(|D|+1)*dP, by positivity, ?_⟩
  intro n hn hl
  have hn' : (0:ℝ) < n := by linarith
  let f : ℝ → ℝ := fun x => g (x / n)
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hfd := hf.differentiable (by norm_num)
  have hfc := hf.continuous_deriv le_rfl
  have hfi : IntegrableOn (deriv f) (Set.Icc 0 (n:ℝ)) := hfc.integrableOn_Icc
  have hfn : f n = 0 := by simp [f,div_self hn'.ne',hs 1 (by simp)]
  have hf0 : f 0 = 0 := by simp [f,hs 0 (by simp)]
  have heq : (∑ m ∈ seg n, g ((m:ℝ) / n) * V m) =
      ∑ m ∈ Icc 0 n, f m * ArithmeticFunction.vonMangoldt m := by
    apply Finset.sum_subset
    · intro m hm
      simp only [seg, Finset.mem_Icc] at hm ⊢
      omega
    · intro m hm he
      simp only [seg, Finset.mem_Icc] at hm he
      change f m * V m = 0
      rcases show m = 0 ∨ m = n by omega with rfl | rfl
      · simp [hf0]
      · simp [hfn]
  have h1 := sum_mul_eq_sub_integral_mul' ArithmeticFunction.vonMangoldt n (f := f)
    (fun t _ => hfd t) hfi
  rw [hfn, zero_mul, zero_sub] at h1
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := deriv f) (v := fun x : ℝ => x) (v' := fun _ => 1)
    (a := (0:ℝ)) (b := (n:ℝ))
    (fun x _ => (hfd x).hasDerivAt) (fun x _ => hasDerivAt_id' x)
    (hfc.intervalIntegrable _ _) intervalIntegrable_const
  simp only [mul_one, hfn, zero_mul, mul_zero, sub_zero, zero_sub] at h2
  have heint : (∫ x in (0:ℝ)..(n:ℝ), f x) = n * ∫ x in Set.Ioi (0:ℝ), g x := by
    unfold f
    rw [intervalIntegral.integral_comp_div g hn'.ne', zero_div, div_self hn'.ne', smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (0:ℝ) 1)
        (fun x hx => hs x (fun h => hx ⟨h.1,h.2.le⟩)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0:ℝ))
        (fun x hx => hs x (fun h => hx h.1))]
  rw [heint, intervalIntegral.integral_of_le hn'.le] at h2
  have hi1 : IntegrableOn (fun t => deriv f t * t) (Set.Ioc 0 (n:ℝ)) :=
    (hfc.mul continuous_id').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi2 := (integrableOn_mul_sum_Icc ArithmeticFunction.vonMangoldt (m := 0)
    (le_refl (0:ℝ)) hfi).mono_set Set.Ioc_subset_Icc_self
  rw [heq, h1, h2, neg_sub_neg, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  let B := (|D|+1)/(n:ℝ) * (dP * (Real.sqrt n * Real.log n ^ 2))
  have hb : ∀ x ∈ Set.Ioc 0 (n:ℝ),
      ‖deriv f x * x - deriv f x * ∑ k ∈ Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k‖ ≤ B := by
    intro x hx
    rw [← mul_sub, norm_mul, ← Chebyshev.psi_eq_sum_Icc, Real.norm_eq_abs (x - _), abs_sub_comm]
    refine mul_le_mul ?_ (diagPsi hSch hg hn hl hx.1.le hx.2) (abs_nonneg _) (by positivity)
    have hdf : deriv f x = deriv g (x/n) * (1/(n:ℝ)) :=
      ((hd.differentiable (by norm_num) (x/n)).hasDerivAt.comp x
        ((hasDerivAt_id' x).div_const (n:ℝ))).deriv
    rw [hdf, norm_mul, Real.norm_eq_abs (1 / _), abs_of_pos (by positivity : 0 < 1 / (n:ℝ)),
      ← mul_div_assoc, mul_one]
    have hk := hD (x/n) ⟨div_nonneg hx.1.le hn'.le, (div_le_one hn').mpr hx.2⟩
    exact div_le_div_of_nonneg_right (hk.trans ((le_abs_self D).trans
      (le_add_of_nonneg_right zero_le_one))) hn'.le
  refine (norm_setIntegral_le_of_norm_le_const (by simp) hb).trans ?_
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left hn'.le]
  unfold B
  exact le_of_eq (by field_simp)

private def dSum (g : ℝ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ seg n, g ((m:ℝ) / n) * V m
private def dw (W : ℝ → ℂ) (x : ℝ) := ‖W x‖ ^ 2
private def dwl (W : ℝ → ℂ) (x : ℝ) := dw W x * Real.log x

private theorem diag_tail {W : ℝ → ℂ} (hw : small W) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      |diag W n - (Real.log n * dSum (dw W) n + dSum (dwl W) n)|
        ≤ D * (Real.sqrt n * Real.log n ^ 2) := by
  have hc : Continuous (dw W) := hw.1.1.continuous.norm.pow 2
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (0:ℝ) 1))
  refine ⟨2*(|D|+1), by positivity, ?_⟩
  intro n hn
  have hn' : (0:ℝ) < n := by linarith
  have hl := Real.log_nonneg hn
  let F : ℕ → ℝ := fun m => if ¬m.Prime then V m else 0
  have hF : ∑ m ∈ seg n, F m ≤ 2 * Real.sqrt n * Real.log n := by
    apply le_trans _ (Chebyshev.psi_sub_theta_le hn)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [seg, Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢
      omega
    · intro i _ _
      unfold F
      split
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
  unfold diag dSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ m ∈ seg n, ((|D|+1) * Real.log n) * F m := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [seg, Finset.mem_Icc] at hm
      have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      have hv : 0 ≤ V m := ArithmeticFunction.vonMangoldt_nonneg
      have hvl : V m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
      have hdw : 0 ≤ dw W (m/n) := sq_nonneg _
      have hdn : dw W (m/n) ≤ |D|+1 := by
        have hb := hD (m/n) ⟨div_nonneg hm0.le hn'.le, (div_le_one hn').mpr hmn⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hdw] at hb
        exact hb.trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
      have heq : ‖seq W n m‖ ^ 2 -
          (Real.log n * (dw W ((m:ℝ)/n) * V m) + dwl W ((m:ℝ)/n) * V m) =
          -(dw W (m/n) * (Real.log m - V m) * V m) := by
        rw [seq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv,
            dwl, Real.log_div hm0.ne' hn'.ne']
        unfold dw
        ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hdw (sub_nonneg.mpr hvl)) hv)]
      by_cases hmp : m.Prime
      · simp [F,hmp,V,ArithmeticFunction.vonMangoldt_apply_prime]
      · rw [show F m = V m by simp [F,hmp]]
        refine mul_le_mul_of_nonneg_right (mul_le_mul hdn ?_ (sub_nonneg.mpr hvl) (by positivity)) hv
        exact (sub_le_self _ hv).trans (Real.log_le_log hm0 hmn)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hF (show 0 ≤ (|D|+1)*Real.log n by positivity)).trans_eq ?_
      ring

private theorem diag_smooth {W : ℝ → ℂ} (hw : small W) :
    ContDiff ℝ 1 (dw W) ∧ ContDiff ℝ 1 (dwl W) ∧
    (∀ x ∉ Set.Ioo (0:ℝ) 1, dw W x = 0) ∧ (∀ x ∉ Set.Ioo (0:ℝ) 1, dwl W x = 0) := by
  have h : ContDiff ℝ 1 (dw W) := (hw.1.1.norm_sq ℂ).of_le (by simp)
  have h₀ : ∀ x ∉ Set.Ioo (0:ℝ) 1, dw W x = 0 := by
    intro x hx
    have he : W x = 0 := by
      by_contra hn
      exact hx (hw.2 (subset_tsupport W hn))
    simp [dw, he]
  refine ⟨h, ?_, h₀, fun x hx => by simp [dwl,h₀ x hx]⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hev : W =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h0 => (show (0:ℝ) < 0 from (hw.2 h0).1).false)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    simp [dwl,dw,hy]
  · exact h.contDiffAt.mul (contDiffAt_id.log hx)

private theorem diag_absorb {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.sqrt x * Real.log x ^ 3 ≤ (1 / (ε/3))^3 * x ^ ((1:ℝ)/2+ε) := by
  have hx' : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have hε' : 0 < ε/3 := by positivity
  calc
    _ ≤ Real.sqrt x * (x^(ε/3)/(ε/3))^3 := by
      have he := Real.log_le_rpow_div hx'.le hε'
      gcongr
    _ = _ := by
      rw [div_pow, ← Real.rpow_mul_natCast hx'.le, Real.sqrt_eq_rpow,
        Real.rpow_add hx', show ε/3*(↑(3:ℕ):ℝ) = ε by push_cast; ring]
      ring

theorem diagonal_aux (hSch : diagSch) (hg : grh) (W : ℝ → ℂ) (hw : small W)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      |diag W n - (n:ℝ) * mt W n| ≤ C * (n:ℝ)^((1:ℝ)/2+ε) := by
  obtain ⟨hs, ht, hu, hv⟩ := diag_smooth hw
  obtain ⟨A,hA,ha⟩ := diag_pnt hSch hg hs hu
  obtain ⟨B,hB,hb⟩ := diag_pnt hSch hg ht hv
  obtain ⟨D,hD,hd⟩ := diag_tail hw
  refine ⟨(D+A+B)*(1/(ε/3))^3, by positivity, ⌈Real.exp 1⌉₊, ?_⟩
  intro n hn
  have he := Nat.ceil_le.mp hn
  have hn' : 1 ≤ (n:ℝ) := (Real.one_le_exp_iff.mpr zero_le_one).trans he
  have hl : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < n)).mpr he
  have hl' : 0 ≤ Real.log n := by linarith
  let L := Real.log n
  let T := Real.sqrt n * Real.log n ^ 2
  have hT : 0 ≤ T := by unfold T; positivity
  let a := dSum (dw W) n - (n:ℝ) * ∫ x in Set.Ioi (0:ℝ), dw W x
  let b := dSum (dwl W) n - (n:ℝ) * ∫ x in Set.Ioi (0:ℝ), dwl W x
  let d := diag W n - (L * dSum (dw W) n + dSum (dwl W) n)
  have h₁ : |a| ≤ A*T := ha n hn' hl
  have h₂ : |b| ≤ B*T := hb n hn' hl
  have h₃ : |d| ≤ D*T := hd n hn'
  have heq : diag W n - (n:ℝ) * mt W n = d + L * a + b := by
    unfold d b a mt L dwl dw
    ring
  rw [heq, mul_assoc (D+A+B)]
  calc
    _ ≤ (|d| + |L*a|) + |b| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ D*T + L*(A*T) + B*T := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ L from hl')]
      exact add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_left h₁ hl')) h₂
    _ ≤ D*T*L + L*(A*T) + B*T*L := add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) hl) le_rfl)
        (le_mul_of_one_le_right (by positivity) hl)
    _ = (D+A+B)*(Real.sqrt n * Real.log n ^ 3) := by unfold T L; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (diag_absorb hn' hε) (by positivity)

end LiuBridge
end

namespace LiuBridge
open Filter

theorem bad_sum {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ seg n, if Nat.Coprime m n then (0:ℝ) else V m) * Real.log 2 ≤
      (Real.log (n:ℝ))^2 := by
  let k := Nat.log 2 n
  let d := n^k
  have hpos : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hnR : 0 < (n:ℝ) := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsubset :
      ((seg n).filter fun m => ¬ Nat.Coprime m n ∧ V m ≠ 0) ⊆ d.divisors := by
    intro m hm
    obtain ⟨hm, hbad, hv⟩ := Finset.mem_filter.mp hm
    have hmn := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le _ _)
    obtain ⟨p, j, hp, _, rfl⟩ := (isPrimePow_nat_iff m).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv)
    have hd : p ∣ n := by
      by_contra H
      exact hbad (hp.coprime_pow_of_not_dvd H).symm
    have hj : j ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hp.two_le j).trans hmn)
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hd j).trans (pow_dvd_pow n hj), pow_ne_zero _ hn.ne'⟩
  have hk : (k:ℝ)*Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  have hlog : (∑ m ∈ seg n, if Nat.Coprime m n then (0:ℝ) else V m) ≤ (k:ℝ)*Real.log n := by
    calc
      _ = ∑ m ∈ (seg n).filter (fun m => ¬ Nat.Coprime m n ∧ V m ≠ 0), V m := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro m _
        by_cases hc : Nat.Coprime m n
        · simp [hc]
        by_cases hz : V m = 0 <;> simp [hc, hz]
      _ ≤ ∑ m ∈ d.divisors, V m := Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = (k:ℝ)*Real.log n := by
        unfold V d
        rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ (k:ℝ) * Real.log n * Real.log 2 := mul_le_mul_of_nonneg_right hlog h2.le
    _ = (k:ℝ) * Real.log 2 * Real.log n := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hk (Real.log_nonneg hpos)

theorem eventually_bounds {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    1 ≤ (n:ℝ)^δ ∧ Real.log n ≤ (n:ℝ)^δ ∧
    (∑ m ∈ seg n, if Nat.Coprime m n then (0:ℝ) else V m) ≤ (n:ℝ)^δ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0:ℝ) < 1)
  have hsq := (isLittleO_log_rpow_rpow_atTop 2 hδ).bound h2
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h1,
    tendsto_natCast_atTop_atTop.eventually hsq] with n hn ha hb
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnδ := Real.one_le_rpow hnR hδ.le
  have hp : 0 ≤ (n:ℝ)^δ := zero_le_one.trans hnδ
  simp only [Real.norm_eq_abs, abs_of_nonneg hp, one_mul, Real.rpow_two] at ha hb
  refine ⟨hnδ, (le_abs_self _).trans ha, ?_⟩
  apply le_of_mul_le_mul_right _ h2
  rw [mul_comm ((n:ℝ)^δ) (Real.log 2)]
  exact (bad_sum hn).trans ((le_abs_self _).trans hb)

theorem norm_seq_le {W : ℝ → ℂ} {n m : ℕ} {B : ℝ} (hb : ∀ u, ‖W u‖ ≤ B) :
    ‖seq W n m‖ ≤ B * V m := by
  have h : 0 ≤ V m := ArithmeticFunction.vonMangoldt_nonneg
  rw [seq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb _) h

theorem row_diff {W : ℝ → ℂ} {n : ℕ} [NeZero n] {B D : ℝ} (hb : ∀ u, ‖W u‖ ≤ B)
    (hbad : (∑ m ∈ seg n, if Nat.Coprime m n then (0:ℝ) else V m) ≤ D)
    (χ : DirichletCharacter ℂ n) : ‖row W n χ - prow W n χ‖ ≤ B * D := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  unfold row prow
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbad hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro m _
  by_cases hc : Nat.Coprime m n
  · have hh := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
    simp only [Int.cast_natCast] at hh
    rw [ite_eq_left hc, hh, sub_self, norm_zero, mul_zero]
  · have hu : ¬ IsUnit (m : ZMod n) := fun h => hc ((ZMod.isUnit_iff_coprime m n).mp h)
    rw [ite_eq_right hc, MulChar.map_nonunit χ hu, mul_zero, zero_sub, norm_neg, norm_mul]
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans
      (norm_seq_le hb)

theorem norm_seq_on {W : ℝ → ℂ} {n m : ℕ} {B D : ℝ} (hb : ∀ u, ‖W u‖ ≤ B)
    (hl : Real.log n ≤ D) (hm : m ∈ seg n) : ‖seq W n m‖ ≤ B*D := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm
  have hmn : m ≤ n := hm2.trans (Nat.sub_le _ _)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm1)
  refine (norm_seq_le hb).trans (mul_le_mul_of_nonneg_left ?_ hB)
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    ((Real.log_le_log hm0 (by exact_mod_cast hmn)).trans hl)

noncomputable def atom (W : ℝ → ℂ) (n m : ℕ) : ℂ :=
  ((‖seq W n m‖^2 : ℝ):ℂ) - seq W n m * star (seq W n (n-m))

theorem norm_atom {W : ℝ → ℂ} {n m : ℕ} {B D : ℝ} (hb : ∀ u, ‖W u‖ ≤ B)
    (hl : Real.log n ≤ D) (hm : m ∈ seg n) :
    ‖atom W n m‖ ≤ 2*(B*D) * ‖seq W n m‖ := by
  have hnm : n-m ∈ seg n := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr (by omega)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_star, sq]
  have ha := norm_seq_on hb hl hm
  have ha' := norm_seq_on hb hl hnm
  nlinarith [mul_le_mul_of_nonneg_left ha (norm_nonneg (seq W n m)),
    mul_le_mul_of_nonneg_left ha' (norm_nonneg (seq W n m))]

theorem projection_bounds {W : ℝ → ℂ} {n : ℕ} [NeZero n] {B D : ℝ}
    (hproj : (oddAvg n (row W n) : ℂ) =
      ∑ m ∈ seg n, if Nat.Coprime m n then atom W n m else (0:ℂ))
    (hb : ∀ u, ‖W u‖ ≤ B) (hl : Real.log n ≤ D) (hd : 0 ≤ D)
    (hbad : (∑ m ∈ seg n, if Nat.Coprime m n then (0:ℝ) else V m) ≤ D) :
    oddAvg n (row W n) ≤ n * (2 * (B * D)^2) ∧
      ‖(oddAvg n (row W n) : ℂ) - ((diag W n:ℂ) - refl W n)‖ ≤ 2 * (B * D)^2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hbd := mul_nonneg hB hd
  constructor
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hproj]
    refine (norm_sum_le _ _).trans ?_
    have hc : (seg n).card ≤ n := by unfold seg; rw [Nat.card_Icc]; omega
    refine (Finset.sum_le_card_nsmul _ _ (2 * (B*D)^2) ?_).trans ?_
    · intro m hm
      by_cases h : Nat.Coprime m n
      · rw [ite_eq_left h]
        exact (norm_atom hb hl hm).trans (by
          rw [sq, ← mul_assoc (2:ℝ) (B*D) (B*D)]
          exact mul_le_mul_of_nonneg_left (norm_seq_on hb hl hm) (by positivity))
      · rw [ite_eq_right h, norm_zero]
        positivity
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · have hall : (diag W n:ℂ) - refl W n = ∑ m ∈ seg n, atom W n m := by
      unfold diag refl atom
      rw [Complex.ofReal_sum, Finset.sum_sub_distrib]
    rw [hall, hproj, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hc : 0 ≤ 2 * (B*D) * B := by positivity
    have hsum := mul_le_mul_of_nonneg_left hbad hc
    rw [Finset.mul_sum] at hsum
    refine le_trans ?_ (hsum.trans (le_of_eq (by ring)))
    refine Finset.sum_le_sum ?_
    intro m hm
    by_cases h : Nat.Coprime m n
    · rw [ite_eq_left h, ite_eq_left h, sub_self, norm_zero, mul_zero]
    · rw [ite_eq_right h, ite_eq_right h, zero_sub, norm_neg, mul_assoc]
      exact (norm_atom hb hl hm).trans
        (mul_le_mul_of_nonneg_left (norm_seq_le hb) (by positivity))

theorem energy_point {x y : ℂ} {s E : ℝ} (hs : 1 ≤ s) (h : ‖x+y‖ ≤ E) :
    s * |‖x‖^2 - ‖y‖^2| ≤ ‖y‖^2 + 2 * s^2 * E^2 := by
  have hs0 := zero_le_one.trans hs
  have he : 0 ≤ E := (norm_nonneg _).trans h
  have hd : |‖x‖ - ‖y‖| ≤ E := by
    simpa only [norm_neg, sub_neg_eq_add] using
      (abs_norm_sub_norm_le x (-y)).trans (show ‖x - -y‖ ≤ E by rwa [sub_neg_eq_add])
  have hp : ‖x‖ + ‖y‖ ≤ 2 * ‖y‖ + E := by linarith [(abs_le.mp hd).2]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hp hd (abs_nonneg _) (by positivity)) hs0).trans ?_
  have hse : s * E^2 ≤ s^2 * E^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg E)
  nlinarith [sq_nonneg (‖y‖ - s*E)]

theorem average_compare {n : ℕ} [NeZero n]
    (g f : DirichletCharacter ℂ n → ℂ) {E : ℝ} (hg : ∀ χ : DirichletCharacter ℂ n,
      χ (-1 : ZMod n) = -1 → ‖(Real.sqrt n:ℂ) * g χ + f χ‖ ≤ E) :
    Real.sqrt n * |(n:ℝ) * oddAvg n g - oddAvg n f| ≤
      oddAvg n f + 4 * n * E^2 := by
  have hn0 := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn0)
  have hnR : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hs : 1 ≤ Real.sqrt (n:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hc : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn0
  have hcnt : Fintype.card (DirichletCharacter ℂ n) = n.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  let a := 2 / (n.totient:ℝ)
  let T := fun (u : DirichletCharacter ℂ n → ℂ) (χ : DirichletCharacter ℂ n) =>
    if χ (-1 : ZMod n) = -1 then ‖u χ‖^2 else (0:ℝ)
  have h : ∀ χ : DirichletCharacter ℂ n, Real.sqrt n * |n * T g χ - T f χ| ≤
      T f χ + 2*n*E^2 := by
    intro χ
    by_cases ho : χ (-1 : ZMod n) = -1
    · have hpt := energy_point hs (hg χ ho)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hnR] at hpt
      simpa only [T, ite_eq_left ho] using hpt
    · simp only [T, ite_eq_right ho, mul_zero, sub_zero, abs_zero, zero_add]
      positivity
  have ha : 0 ≤ a := by unfold a; positivity
  change Real.sqrt n * |(n:ℝ) * (a * ∑ χ, T g χ) - a * ∑ χ, T f χ| ≤
    a * ∑ χ, T f χ + 4 * n * E^2
  rw [mul_left_comm (n:ℝ) a, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg ha, mul_left_comm _ a]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun χ _ => h χ)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    hcnt, nsmul_eq_mul] at hsum
  have he := (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs (fun χ => (n:ℝ) * T g χ - T f χ) Finset.univ)
    (Real.sqrt_nonneg _)).trans hsum
  refine (mul_le_mul_of_nonneg_left he ha).trans ?_
  rw [mul_add]
  refine le_of_eq (congrArg (fun x => (a * ∑ χ, T f χ) + x) ?_)
  unfold a
  field_simp
  <;> ring

theorem compare {W : ℝ → ℂ} {n : ℕ} [NeZero n] {B C D : ℝ}
    (hp : (oddAvg n (row W n):ℂ) =
        ∑ m ∈ seg n, if Nat.Coprime m n then atom W n m else (0:ℂ))
    (hb : ∀ u, ‖W u‖ ≤ B) (hc : 0 < C) (hD : 1 ≤ D) (hl : Real.log n ≤ D)
    (hbad : (∑ m ∈ seg n, if Nat.Coprime m n then (0:ℝ) else V m) ≤ D)
    (hz : ∀ χ : DirichletCharacter ℂ n, χ (-1 : ZMod n) = -1 →
        ‖(Real.sqrt n:ℂ) * zeros W n χ + prow W n χ‖ ≤ C) :
    ‖(n:ℂ) * oddAvg n (zeros W n) - ((diag W n:ℂ) - refl W n)‖ ≤
      (4*B^2 + 4*(C+B)^2) * (Real.sqrt n * D^2) := by
  have hn0 := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn0)
  have hs : 1 ≤ Real.sqrt (n:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hs0 := zero_lt_one.trans_le hs
  obtain ⟨hrow, hpr⟩ := projection_bounds hp hb hl (zero_le_one.trans hD) hbad
  have hg : ∀ χ : DirichletCharacter ℂ n, χ (-1 : ZMod n) = -1 →
      ‖(Real.sqrt n:ℂ) * zeros W n χ + row W n χ‖ ≤ (C+B)*D := by
    intro χ ho
    have h := (norm_add_le ((Real.sqrt n:ℂ) * zeros W n χ + prow W n χ)
      (row W n χ - prow W n χ)).trans (add_le_add (hz χ ho) (row_diff hb hbad χ))
    rw [add_assoc, add_sub_cancel] at h
    exact h.trans (by nlinarith)
  have ha := average_compare _ _ hg
  have hh : |(n:ℝ)*oddAvg n (zeros W n)-oddAvg n (row W n)| ≤
      (2 * (B*D)^2 + 4 * ((C+B)*D)^2) * Real.sqrt n := by
    apply le_of_mul_le_mul_left _ hs0
    refine ha.trans ((add_le_add_left hrow _).trans ?_)
    rw [mul_left_comm (Real.sqrt (n:ℝ)), ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact le_of_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (oddAvg n (row W n):ℂ) _).trans ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine (add_le_add hh hpr).trans ?_
  have haux := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*(B*D)^2 by positivity)
  nlinarith

theorem complete_bound {W : ℝ → ℂ} {n : ℕ} [NeZero n] {J C ε : ℝ}
    (hn : 0 < n)
    (hcmp : ‖(n:ℂ) * oddAvg n (zeros W n) - ((diag W n:ℂ) - refl W n)‖ ≤
      J * (Real.sqrt n * ((n:ℝ)^(ε/2))^2))
    (hd : |diag W n - (n:ℝ) * mt W n| ≤ C*(n:ℝ)^((1:ℝ)/2+ε)) :
    ‖(oddAvg n (zeros W n):ℂ) - mt W n + refl W n / (n:ℂ)‖ ≤
      (J+C)*(n:ℝ)^(-(1:ℝ)/2+ε) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : Real.sqrt n * ((n:ℝ)^(ε/2))^2 = (n:ℝ)^((1:ℝ)/2+ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hnR.le, ← Real.rpow_add hnR]
    congr 1
    push_cast
    ring
  rw [hpow] at hcmp
  have hl : (n:ℂ) * ((oddAvg n (zeros W n):ℂ) - mt W n + refl W n / (n:ℂ)) =
      ((n:ℂ) * oddAvg n (zeros W n) - ((diag W n:ℂ) - refl W n)) +
      ((diag W n - (n:ℝ) * mt W n : ℝ):ℂ) := by
    rw [mul_add, mul_div_cancel₀ _ hnC, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  have hr : (n:ℝ)*((J+C)*(n:ℝ)^(-(1:ℝ)/2+ε)) = (J+C)*(n:ℝ)^((1:ℝ)/2+ε) := by
    rw [mul_left_comm, show (1:ℝ)/2+ε = 1 + (-1/2+ε) by ring,
      Real.rpow_add hnR 1 (-1/2+ε), Real.rpow_one]
  apply le_of_mul_le_mul_left _ hnR
  rw [hr, add_mul]
  have hh : ‖(n:ℂ)‖ = (n:ℝ) := by simp
  conv_lhs => lhs; rw [← hh]
  rw [← norm_mul, hl]
  refine (norm_add_le _ _).trans (add_le_add hcmp ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hd

theorem assemble (W : ℝ → ℂ) (hw : small W) (ε : ℝ) (hε : 0 < ε)
    (hspec : ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M ≤ n →
        ∀ χ : DirichletCharacter ℂ n, χ (-1 : ZMod n) = -1 →
        ‖(Real.sqrt n : ℂ) * zeros W n χ + prow W n χ‖ ≤ C)
    (hdiag : ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      |diag W n - (n:ℝ) * mt W n| ≤ C*(n:ℝ)^((1:ℝ)/2+ε)) :
    ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M ≤ n →
      ‖(oddAvg n (zeros W n):ℂ) - mt W n + refl W n / (n:ℂ)‖ ≤
        C*(n:ℝ)^(-(1:ℝ)/2+ε) := by
  obtain ⟨C,hC,M,hM⟩ := hspec
  obtain ⟨F,hF,N,hN⟩ := hdiag
  obtain ⟨P,hP⟩ := eventually_bounds (show 0 < ε/2 by linarith)
  obtain ⟨B,hB⟩ := hw.1.2.1.exists_bound_of_continuous hw.1.1.continuous
  refine ⟨(4*B^2+4*(C+B)^2)+F, by positivity, max (max M N) (max P 3), ?_⟩
  intro n inst hn
  obtain ⟨hmn,hpn⟩ := max_le_iff.mp hn
  obtain ⟨hm,hn'⟩ := max_le_iff.mp hmn
  obtain ⟨hp,h3⟩ := max_le_iff.mp hpn
  obtain ⟨hD,hl,hbad⟩ := hP n hp
  exact complete_bound (by omega)
    (compare (odd_projection W n h3) hB hC hD hl hbad (hM n hm)) (hN n hn')

end LiuBridge

theorem LiuBridge.bridgeAtOne : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let Bridge := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n →
      ‖(K W 1 n:ℂ)-main W 1 n+R W n n/(n:ℂ)‖ ≤ C*(n:ℝ)^(-(1:ℝ)/2+ε)
    GRH → Bridge) := by
  intro GRH Good Small D J fV R f term K main Bridge hg W hw ε hε
  obtain ⟨C,hC,M,hM⟩ := LiuBridge.assemble W hw ε hε
    (LiuBridge.spectral hg W hw)
    (LiuBridge.diagonal_aux Conjectures.Goldbach.RhSchoenfeldPsi hg W hw ε hε)
  refine ⟨C,hC,M,?_⟩
  intro n inst hn
  have hr : R W n n = LiuBridge.refl W n := by
    unfold R LiuBridge.refl LiuBridge.seg
    refine Finset.sum_congr rfl ?_
    intro m _
    simp only [LiuBridge.seq, LiuBridge.V, fV, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    ring
  rw [hr]
  exact hM n hn


theorem Conjectures.Goldbach.LiuSmoothBforward : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let FF := ∀ W, Good W → ∀ b ε : ℝ, 1≤b → b<2 → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ a : ℝ, 1≤a → a≤b →
      let X := (n:ℝ)^a
      ‖(K W a n:ℂ)-main W a n-H W X n‖ ≤ C*(n:ℝ)^(a/2-1+ε)
    let Plus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      ‖R W X h - (X:ℂ)*S h*D W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    GRH → FF → Plus) := by
  intro GRH twin S V R Good Small D J H f term K main FF Plus hg hff
  exact Conjectures.Goldbach.LiuSmoothArecover
    (Conjectures.Goldbach.LiuSmoothBtodiag (LiuBridge.bridgeAtOne hg)
      (Conjectures.Goldbach.LiuSmoothBrestrict hff))
