import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part008
import Mathlib

/- MellinDiscretePrefix.  -/
section
open scoped BigOperators Interval
open MeasureTheory
namespace HalfGapWeightedMellin

private noncomputable def rotate (a : ℝ) : ℂ := Complex.exp (Complex.I*(a:ℂ))

private theorem chord (a b : ℝ) : ‖rotate a - rotate b‖ ≤ |a-b| := by
  have hnorm : ‖rotate b‖ = 1 := by
    simpa only [rotate, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I b
  have hadd (r s : ℝ) : rotate (r+s) = rotate r * rotate s := by
    simp [rotate, mul_add, Complex.exp_add]
  rw [show rotate a - rotate b = (rotate (a-b) - 1) * rotate b by
        rw [sub_mul, ← hadd, sub_add_cancel, one_mul], norm_mul, hnorm, mul_one]
  simpa only [rotate, Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b))

private theorem phase_continuous_positive (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (phase t) (Set.uIcc a b) := by
  have hlog : ContinuousOn Real.log (Set.uIcc a b) := Real.continuousOn_log.mono (by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact (ha.trans_le hy.1).ne')
  exact Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)).mul continuousOn_const)

private theorem phase_unit_error (t l a : ℝ) (hl : 0 < l) (ha : l ≤ a) :
    ‖(∫ y : ℝ in a..(a+1), phase t y) - phase t (a+1)‖ ≤ |t|/l := by
  have hap : 0 < a := hl.trans_le ha
  have hab : a ≤ a+1 := by linarith
  have hi := (phase_continuous_positive t hap hab).intervalIntegrable (μ := volume)
  have hc : (∫ _ : ℝ in a..(a+1), phase t (a+1)) = phase t (a+1) := by simp
  rw [← hc, ← intervalIntegral.integral_sub hi intervalIntegrable_const]
  calc
    _ ≤ (|t|/l)*|(a+1)-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le hab] at hy
      have hyp : 0 < y := hap.trans hy.1
      have hbp : 0 < a+1 := by linarith
      have hlogs : Real.log y ≤ Real.log (a+1) := Real.log_le_log hyp hy.2
      have hdiff : Real.log (a+1) - Real.log y ≤ 1/l := calc
        _ = Real.log ((a+1)/y) := (Real.log_div hbp.ne' hyp.ne').symm
        _ ≤ (a+1)/y - 1 := Real.log_le_sub_one_of_pos (div_pos hbp hyp)
        _ = ((a+1)-y)/y := by field_simp
        _ ≤ _ := div_le_div₀ (by norm_num) (by linarith [hy.1]) hl (ha.trans hy.1.le)
      calc
        _ ≤ |(-t)*Real.log y - (-t)*Real.log (a+1)| := by
          simpa only [phase, rotate, mul_comm Complex.I] using chord ((-t)*Real.log y) ((-t)*Real.log (a+1))
        _ = |t| * (Real.log (a+1) - Real.log y) := by
          rw [← mul_sub, abs_mul, abs_neg, abs_of_nonpos (sub_nonpos.mpr hlogs)]
          ring
        _ ≤ |t| * (1/l) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by simp

theorem mellin_riemann_prefix (t : ℝ) (l u : ℕ) (hl : 1 ≤ l) (hlu : l ≤ u) :
    ‖(∫ y in Set.Ioc (l:ℝ) (u:ℝ), phase t y) - (∑ n ∈ Finset.Ioc l u, phase t n)‖ ≤
      ((u:ℝ)-l) * |t|/l := by
  have hlp : (0:ℝ) < l := by exact_mod_cast (show 0<l by omega)
  rw [← intervalIntegral.integral_of_le (by exact_mod_cast hlu)]
  induction u, hlu using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ u hlu ih =>
    have hlu' : (l:ℝ) ≤ u := by exact_mod_cast hlu
    have hup : (0:ℝ) < u := hlp.trans_le hlu'
    have hi := (phase_continuous_positive t hlp hlu').intervalIntegrable (μ := volume)
    have hj := (phase_continuous_positive t hup (show (u:ℝ) ≤ u+1 by linarith)).intervalIntegrable (μ := volume)
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals hi hj,
      Finset.sum_Ioc_succ_top hlu]
    push_cast
    rw [show (∫ y in (l:ℝ)..(u:ℝ), phase t y) + (∫ y in (u:ℝ)..(u+1), phase t y) -
        ((∑ n ∈ Finset.Ioc l u, phase t n) + phase t (u+1)) =
      ((∫ y in (l:ℝ)..(u:ℝ), phase t y) - (∑ n ∈ Finset.Ioc l u, phase t n)) +
      ((∫ y in (u:ℝ)..(u+1), phase t y) - phase t (u+1)) by abel]
    apply (norm_add_le ..).trans
    exact (add_le_add ih (phase_unit_error t l u hlp hlu')).trans_eq (by ring)

theorem prime_log_discrete_mellin_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ (X l u q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      2 ≤ X → 1 ≤ l → l ≤ u → u ≤ 4*X → q ≤ X → |t| ≤ 8*(X:ℝ)^3 →
      ‖(∑ n ∈ (Finset.Ioc l u).filter Nat.Prime,
          χ (n : ZMod q) * (Real.log n : ℂ) * phase t n) -
        (if χ = 1 then (∑ n ∈ Finset.Ioc l u, phase t n) else 0)‖ ≤
      C * Real.sqrt X * (1 + Real.log (2*(X:ℝ)))^2 +
        (if χ = 1 then ((u:ℝ)-l) * |t|/l else 0) := by
  classical
  obtain ⟨C,hC,h⟩ := prime_log_mellin_prefix
  refine ⟨C,hC,?_⟩
  intro X l u q _ χ t hX hl hlu hu hq ht
  have h₁ := h X l u q χ t hX hl hlu hu hq ht
  by_cases hc : χ = 1
  · simp only [ite_eq_left hc] at h₁ ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ y in Set.Ioc (l:ℝ) (u:ℝ), phase t y) _).trans
      (add_le_add h₁ (mellin_riemann_prefix t l u hl hlu))
  · simpa only [ite_eq_right hc,add_zero] using h₁

end HalfGapWeightedMellin
end

/- UnitMellinWindow.  -/
section
open Finset GoldbachDensity

namespace HalfGapWeightedMellin

theorem unit_discrete_mellin_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ (X l u q : ℕ) [NeZero q] (g : ZMod q → ℂ) (A t : ℝ),
      2 ≤ X → 1 ≤ l → l ≤ u → u ≤ 4*X → q ≤ X → q ≤ l → |t| ≤ 8*(X:ℝ)^3 →
      (∑ χ : DirichletCharacter ℂ q,
        ‖charCoefficient (fun v : (ZMod q)ˣ => g v) χ‖) ≤ A →
      ‖(∑ n ∈ (Ioc l u).filter Nat.Prime, g (n : ZMod q) * (Real.log n : ℂ) * phase t n) -
        charCoefficient (fun v : (ZMod q)ˣ => g v) 1 * (∑ n ∈ Ioc l u, phase t n)‖ ≤
        A * (C * Real.sqrt X * (1+Real.log (2*(X:ℝ)))^2) +
          ‖charCoefficient (fun v : (ZMod q)ˣ => g v) 1‖ * (((u:ℝ)-l)*|t|/l) := by
  classical
  obtain ⟨C,hC,hprefix⟩ := prime_log_discrete_mellin_prefix
  refine ⟨C,hC,?_⟩
  intro X l u q _ g A t hX hl hlu hu hq hql ht hA
  let c := charCoefficient (fun v : (ZMod q)ˣ => g v)
  let P := (Ioc l u).filter Nat.Prime
  let w (n : ℕ) := (Real.log n : ℂ) * phase t n
  let W (χ : DirichletCharacter ℂ q) := ∑ n ∈ P, χ (n : ZMod q) * w n
  let M := ∑ n ∈ Ioc l u, phase t n
  let E := C * Real.sqrt X * (1+Real.log (2*(X:ℝ)))^2
  let R := ((u:ℝ)-l)*|t|/l
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hp (n : ℕ) (hn : n ∈ P) : n.Coprime q := by
    obtain ⟨hn,hnp⟩ := mem_filter.mp hn
    exact hnp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q)
      (hql.trans_lt (mem_Ioc.mp hn).1))
  have hsum : (∑ n ∈ P, g (n : ZMod q) * w n) = ∑ χ, c χ * W χ := calc
    _ = ∑ n ∈ P, (∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q)) * w n := by
      apply sum_congr rfl
      intro n hn
      have hi := charCoefficient_inversion (fun v : (ZMod q)ˣ => g v)
        (ZMod.unitOfCoprime n (hp n hn))
      simpa only [ZMod.coe_unitOfCoprime, c] using congrArg (fun z : ℂ => z * w n) hi.symm
    _ = _ := by
      dsimp only [W]
      simp_rw [sum_mul, mul_sum, ← mul_assoc]
      rw [sum_comm]
  have hmain : c 1 * M = ∑ χ, c χ * (if χ = 1 then M else 0) := by
    simp [mul_ite]
  have hχ (χ : DirichletCharacter ℂ q) :
      ‖W χ - (if χ = 1 then M else 0)‖ ≤ E + (if χ = 1 then R else 0) := by
    simpa only [W,P,M,w,mul_assoc,E,R] using hprefix X l u q χ t hX hl hlu hu hq ht
  simp_rw [mul_assoc (g _) _ _]
  change ‖(∑ n ∈ P, g (n : ZMod q) * w n) - c 1 * M‖ ≤ A * E + ‖c 1‖ * R
  rw [hsum, hmain, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ χ, ‖c χ * (W χ - (if χ = 1 then M else 0))‖ := norm_sum_le _ _
    _ ≤ ∑ χ, ‖c χ‖ * (E + (if χ = 1 then R else 0)) := by
      apply sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hχ χ) (norm_nonneg _)
    _ = (∑ χ, ‖c χ‖) * E + ‖c 1‖ * R := by
      simp [mul_add, sum_add_distrib, sum_mul, mul_ite]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hA hE) le_rfl

theorem coefficient_norm_le_support_density {q K : ℕ} [NeZero q]
    (g : (ZMod q)ˣ → ℂ) (S : Finset (ZMod q)ˣ) (hK : S.card ≤ K)
    (hg : ∀ v ∈ S, ‖g v‖ ≤ 1) (hoff : ∀ v ∉ S, g v = 0)
    (χ : DirichletCharacter ℂ q) :
    ‖charCoefficient g χ‖ ≤ (K:ℝ) / q.totient := by
  classical
  unfold charCoefficient
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ v : (ZMod q)ˣ, ‖g v‖ := by
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro v _
      simp only [norm_mul, Complex.norm_conj, χ.unit_norm_eq_one, mul_one, le_refl]
    _ = ∑ v ∈ S, ‖g v‖ := (sum_subset (subset_univ S) (fun v _ hv => by simp [hoff v hv])).symm
    _ ≤ ∑ _v ∈ S, (1:ℝ) := sum_le_sum hg
    _ ≤ _ := by simpa using (show (S.card:ℝ) ≤ K by exact_mod_cast hK)

end HalfGapWeightedMellin
end

/- MellinTransfer.  -/
section
open Finset Set

namespace PrimeHalfGap.PhaseTransfer

noncomputable def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by
  simpa only [cis, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I x

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, mul_add, Complex.exp_add]

theorem cis_lipschitz (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  have he : cis x - cis y = (cis (x-y) - 1) * cis y := by
    rw [sub_mul, ← cis_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_cis, mul_one]
  simpa only [cis, Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y))

noncomputable def residual (X x : ℝ) := x - X * Real.log x

theorem residual_change {X H a b : ℝ} (hX : 0 < X) (ha : X ≤ a) (hab : a ≤ b)
    (hb : b ≤ X + H) :
    |residual X b - residual X a| ≤ H/X * (b - a) := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc a b) :
      HasDerivWithinAt (residual X) (1 - X * u⁻¹) (Set.Icc a b) u := by
    have hu' : 0 < u := hX.trans_le (ha.trans hu.1)
    exact ((hasDerivAt_id u).sub ((Real.hasDerivAt_log hu'.ne').const_mul X)).hasDerivWithinAt
  have hbound (u : ℝ) (hu : u ∈ Set.Ico a b) : ‖1 - X * u⁻¹‖ ≤ H/X := by
    have hXu : X ≤ u := ha.trans hu.1
    have hu' : 0 < u := hX.trans_le hXu
    rw [show 1-X*u⁻¹ = (u-X)/u by field_simp, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hXu) hu'.le)]
    exact div_le_div₀ (by linarith) (by linarith [hu.2]) hX hXu
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd hbound b ⟨hab, le_rfl⟩

theorem transfer_prefix {X β B : ℝ} (K : ℕ) (hX : 0 < X) (hB : 0 ≤ B) (f : ℕ → ℂ)
    (hp : ∀ k ≤ K, ‖∑ i ∈ range k, f i * cis (β * X * Real.log (X+i))‖ ≤ B) :
    ‖∑ i ∈ range K, f i * cis (β * (X+i))‖ ≤ B * (1 + |β| * K^2/X) := by
  let u (i : ℕ) := cis (β * residual X (X+i))
  let g (i : ℕ) := f i * cis (β * X * Real.log (X+i))
  have hprod (i : ℕ) : f i * cis (β * (X+i)) = u i * g i := by
    dsimp [u, g, residual]
    rw [mul_left_comm, ← cis_add]
    congr 2
    ring
  have hu (i : ℕ) (hi : i < K) : ‖u (i+1) - u i‖ ≤ |β| * (K / X) := by
    have h := residual_change (H := (K : ℝ)) (a := X+i) (b := X+(i+1 : ℕ))
      hX (le_add_of_nonneg_right (Nat.cast_nonneg i)) (by push_cast; linarith)
      (by gcongr; exact_mod_cast hi)
    push_cast at h
    have ht : X + (i+1) - (X+i) = (1 : ℝ) := by ring
    rw [ht, mul_one] at h
    calc
      _ ≤ |β * residual X (X+(i+1 : ℕ)) - β * residual X (X+i)| := cis_lipschitz _ _
      _ = |β| * |residual X (X+(i+1 : ℕ)) - residual X (X+i)| := by rw [← mul_sub, abs_mul]
      _ ≤ _ := by push_cast; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hs : ∑ i ∈ range K, u i * g i =
      u (K-1) * (∑ i ∈ range K, g i) -
      ∑ j ∈ range (K-1), (u (j+1) - u j) * ∑ i ∈ range (j+1), g i :=
    Finset.sum_range_by_parts u g K
  simp_rw [hprod]
  rw [hs]
  have hsum : ‖∑ j ∈ range (K-1), (u (j+1) - u j) * ∑ i ∈ range (j+1), g i‖ ≤
      K * ((|β| * (K/X)) * B) := by
    calc
      _ ≤ ∑ j ∈ range (K-1), ‖(u (j+1) - u j) * ∑ i ∈ range (j+1), g i‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range (K-1), (|β| * (K/X)) * B := by
        apply sum_le_sum
        intro j hj
        have h : j < K := (mem_range.mp hj).trans_le (Nat.sub_le ..)
        rw [norm_mul]
        exact mul_le_mul (hu j h) (hp (j+1) h) (norm_nonneg _) (by positivity)
      _ ≤ _ := by simp; gcongr; exact_mod_cast Nat.sub_le K 1
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ B + K * ((|β| * (K/X)) * B) := by
      rw [norm_mul, show ‖u (K-1)‖ = 1 from norm_cis _, one_mul]
      exact add_le_add (hp K le_rfl) hsum
    _ = _ := by ring

end PrimeHalfGap.PhaseTransfer
end

/- WindowMellinTransfer.  -/
section
open Finset GoldbachDensity HalfGapWeightedMellin
open PrimeHalfGap.PhaseTransfer

namespace PrimeHalfGap.TruePrimeWindow
open scoped Classical

private theorem shift (l k : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc l (l+k), f n) = ∑ i ∈ range k, f (l+1+i) := by
  induction k with
  | zero => simp [Finset.Ioc_self]
  | succ k ih =>
    rw [Nat.add_succ, sum_Ioc_succ_top (by omega : l ≤ l+k), sum_range_succ, ih]
    congr 2
    omega

theorem transfer_on_Ioc (l H : ℕ) (β B : ℝ) (f : ℕ → ℂ) (hB : 0 ≤ B)
    (h : ∀ k ≤ H, ‖∑ n ∈ Ioc l (l+k), f n *
      phase (-β*((l:ℝ)+1)) n‖ ≤ B) :
    ‖∑ n ∈ Ioc l (l+H), f n*cis (β*n)‖ ≤
      B * (1 + |β| *(H:ℝ)^2/((l:ℝ)+1)) := by
  let x : ℝ := (l:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have he (i : ℕ) : phase (-β*x) ((l+1+i:ℕ):ℝ) = cis (β*x*Real.log (x+i)) := by
    dsimp [phase,cis,x]
    push_cast
    congr 1
    ring
  have hp (k : ℕ) (hk : k ≤ H) :
      ‖∑ i ∈ range k, f (l+1+i)*cis (β*x*Real.log (x+i))‖ ≤ B := by
    have h' := h k hk
    rw [shift] at h'
    simpa only [he, x] using h'
  rw [shift]
  simpa only [Nat.cast_add, Nat.cast_one, x] using
    transfer_prefix H hx hB (fun i => f (l+1+i)) hp

private noncomputable def coefficientWeight {q : ℕ} (g : ZMod q → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g (n : ZMod q) * (Real.log n : ℂ) else 0

private theorem weight_sum (l u : ℕ) {q : ℕ} (g : ZMod q → ℂ) (c : ℂ) (w : ℕ → ℂ) :
    (∑ n ∈ Ioc l u, (coefficientWeight g n - c) * w n) =
      (∑ p ∈ (Ioc l u).filter Nat.Prime, g (p : ZMod q) * (Real.log p : ℂ) * w p) -
        c * (∑ n ∈ Ioc l u, w n) := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> simp [coefficientWeight,hp,sub_mul]

theorem additive_of_mellin_prefix {q : ℕ} [NeZero q] (l H : ℕ) (g : ZMod q → ℂ)
    (β B : ℝ) (hB : 0 ≤ B) (c : ℂ)
    (h : ∀ k ≤ H,
      ‖(∑ p ∈ (Ioc l (l+k)).filter Nat.Prime,
        g (p : ZMod q) * (Real.log p : ℂ) * phase (-β*((l:ℝ)+1)) p) -
        c*(∑ n ∈ Ioc l (l+k), phase (-β*((l:ℝ)+1)) n)‖ ≤ B) :
    ‖(∑ p ∈ (Ioc l (l+H)).filter Nat.Prime,
        g (p : ZMod q)*(Real.log p : ℂ)*cis (β*p)) -
        c*(∑ n ∈ Ioc l (l+H), cis (β*n))‖ ≤
    B * (1 + |β| *(H:ℝ)^2/((l:ℝ)+1)) := by
  rw [← weight_sum]
  apply transfer_on_Ioc l H β B _ hB
  intro k hk
  rw [weight_sum]
  exact h k hk

end PrimeHalfGap.TruePrimeWindow
end
