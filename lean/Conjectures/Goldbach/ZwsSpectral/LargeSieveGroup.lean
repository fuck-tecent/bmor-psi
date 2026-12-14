import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.ZwsSpectral.LargeSieveCharactersGroup
import Conjectures.Goldbach.ZwsSpectral.FixedMeshGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- LargeSieve.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace ComplexConjugate BigOperators

def phase (n : ℕ) (x : ℝ) : ℂ := Complex.exp ((n : ℂ) * (2 * π * Complex.I) * x)
def poly (s : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) := ∑ n ∈ s, b n * phase n x
def dCoeff (b : ℕ → ℂ) (n : ℕ) := b n * (n * (2 * (π : ℂ) * Complex.I))

theorem continuous_phase (n : ℕ) : Continuous (phase n) := by
  unfold phase
  fun_prop

theorem continuous_poly (s : Finset ℕ) (b : ℕ → ℂ) : Continuous (poly s b) := by
  unfold poly phase
  fun_prop

theorem phase_orthogonality (n m : ℕ) :
    (∫ x in (0:ℝ)..1, phase n x * conj (phase m x)) = if n = m then 1 else 0 := by
  have he (x : ℝ) : phase n x * conj (phase m x) =
      Complex.exp (((n:ℂ)-m) * (2 * π * Complex.I) * x) := by
    unfold phase
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring
  simp_rw [he]
  by_cases h : n = m
  · simp [h, intervalIntegral.integral_const]
  have hn : (n:ℂ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hne : ((n:ℂ)-m) * (2 * π * Complex.I) ≠ 0 :=
    mul_ne_zero hn (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have hh := Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-m)
  push_cast at hh
  rw [integral_exp_mul_complex hne]
  simp [hh, h]

theorem weighted_orthogonality (b : ℕ → ℂ) (n m : ℕ) :
    (∫ x in (0:ℝ)..1, (b n * phase n x) * conj (b m * phase m x)) =
      if n = m then ((‖b n‖ ^ 2 : ℝ) : ℂ) else (0:ℂ) := by
  have he (x : ℝ) : b n * phase n x * conj (b m * phase m x) =
      (b n * conj (b m)) * (phase n x * conj (phase m x)) := by
    rw [map_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, phase_orthogonality]
  split
  · next h => simp [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp

theorem parseval (s : Finset ℕ) (b : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖poly s b x‖ ^ 2) = ∑ n ∈ s, ‖b n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, poly, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by unfold phase; fun_prop) _ _)]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by unfold phase; fun_prop) _ _)]
  simp only [weighted_orthogonality]
  simp [hn, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem deriv_poly (s : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (poly s b) (poly s (dCoeff b) x) x := by
  apply HasDerivAt.fun_sum (A := fun n y => b n * phase n y)
  intro n _
  let k : ℂ := n * (2 * (π:ℂ) * Complex.I)
  have h : HasDerivAt (fun y : ℝ => k * (y:ℂ)) k x := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id (x : ℂ)).const_mul k).comp_ofReal
  have hd := ((Complex.hasDerivAt_exp _).comp x h).const_mul (b n)
  change HasDerivAt (fun y : ℝ => b n * Complex.exp (k * y))
    (b n * k * Complex.exp (k*x)) x
  convert hd using 1
  simp only [Function.comp_def]
  ring

theorem derivative_energy (s : Finset ℕ) (b : ℕ → ℂ) {M : ℕ} (hm : ∀ n ∈ s, n ≤ M) :
    (∫ x in (0:ℝ)..1, ‖poly s (dCoeff b) x‖ ^ 2) ≤ (2 * π * M)^2 * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  rw [parseval, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [dCoeff, norm_mul, Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have h : (n:ℝ) ≤ M := by exact_mod_cast hm n hn
  rw [mul_pow, mul_comm (‖b n‖ ^ 2), mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity)) 2) (sq_nonneg _)

theorem local_sample {f d g : ℝ → ℝ} (hf : Continuous f) (hd : Continuous d)
    (hg : Continuous g) (hder : ∀ x, HasDerivAt f (d x) x)
    (hg0 : ∀ x, 0 ≤ g x) (hdom : ∀ x, d x ≤ g x)
    (a : ℝ) {h : ℝ} (hh : 0 < h) :
    f a ≤ ∫ x in Ioc (a-h) a, h⁻¹ * f x + g x := by
  have ha : a-h ≤ a := by linarith
  have hstep (t : ℝ) (ht : t ∈ Icc (a-h) a) :
      f a - (∫ x in (a-h)..a, g x) ≤ f t := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := t) (b := a) (fun x _ => hder x) (hd.intervalIntegrable _ _)
    have hup := intervalIntegral.integral_mono_on ht.2
      (hd.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _) (fun x _ => hdom x)
    have hm := intervalIntegral.integral_mono_interval ht.1 ht.2 (le_refl a)
      (Eventually.of_forall hg0) (hg.intervalIntegrable (μ := volume) _ _)
    linarith only [he, hup, hm]
  have hmean := intervalIntegral.integral_mono_on ha intervalIntegrable_const
    (hf.intervalIntegrable (μ := volume) _ _) hstep
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hmean
  rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_add
    ((hf.const_mul h⁻¹).intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ← sub_le_iff_le_add, ← div_eq_inv_mul]
  exact (le_div_iff₀ hh).mpr (by rw [mul_comm]; exact hmean)

theorem separated_integrals {ι : Type*} (samples : Finset ι) (α : ι → ℝ)
    {h : ℝ} (hb : ∀ i ∈ samples, h ≤ α i ∧ α i ≤ 1)
    (hsep : ∀ i ∈ samples, ∀ j ∈ samples, i ≠ j → h ≤ |α i - α j|)
    {W : ℝ → ℝ} (hc : Continuous W) (hp : ∀ x, 0 ≤ W x) :
    (∑ i ∈ samples, ∫ x in Ioc (α i-h) (α i), W x) ≤ ∫ x in (0:ℝ)..1, W x := by
  let arcs := fun i => Ioc (α i-h) (α i)
  have hdis : Set.Pairwise (↑samples) (Function.onFun Disjoint arcs) := by
    intro i hi j hj hij
    rcases le_abs.mp (hsep i hi j hj hij) with h₁ | h₂
    · exact (Ioc_disjoint_Ioc_of_le (show α j ≤ α i - h by linarith)).symm
    · exact Ioc_disjoint_Ioc_of_le (show α i ≤ α j - h by linarith)
  have hsub : (⋃ i ∈ samples, arcs i) ⊆ Ioc (0:ℝ) 1 := by
    refine iUnion₂_subset fun i hi => ?_
    exact Ioc_subset_Ioc (sub_nonneg.mpr (hb i hi).1) (hb i hi).2
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hsum := integral_biUnion_finset samples (s := arcs)
    (fun _ _ => measurableSet_Ioc) hdis (fun _ _ => hc.integrableOn_Ioc (μ := volume))
  exact hsum.ge.trans (setIntegral_mono_set hc.integrableOn_Ioc
    (Eventually.of_forall hp) hsub.eventuallySubset)

theorem sampled_norm_sq {ι : Type*} (samples : Finset ι) (α : ι → ℝ)
    {h : ℝ} (hh : 0 < h) (hb : ∀ i ∈ samples, h ≤ α i ∧ α i ≤ 1)
    (hsep : ∀ i ∈ samples, ∀ j ∈ samples, i ≠ j → h ≤ |α i - α j|)
    {D D' : ℝ → ℂ} (hc : Continuous D) (hc' : Continuous D')
    (hd : ∀ x, HasDerivAt D (D' x) x) {u : ℝ} (hu : 0 < u) :
    (∑ i ∈ samples, ‖D (α i)‖^2) ≤
      (h⁻¹ + u) * (∫ x in (0:ℝ)..1, ‖D x‖^2) +
      u⁻¹ * (∫ x in (0:ℝ)..1, ‖D' x‖^2) := by
  let f := fun x => ‖D x‖^2
  let d := fun x => 2 * ⟪D x, D' x⟫
  let g := fun x => u * ‖D x‖^2 + u⁻¹ * ‖D' x‖^2
  have hcf : Continuous f := hc.norm.pow 2
  have hcd : Continuous d := continuous_const.mul (hc.inner hc')
  have hcg : Continuous g := by unfold g; fun_prop
  have hg : ∀ x, 0 ≤ g x := by intro x; unfold g; positivity
  have hdom (x : ℝ) : d x ≤ g x := by
    have hl := (le_abs_self _).trans (abs_real_inner_le_norm (D x) (D' x))
    unfold d g
    calc
      _ ≤ 2 * (‖D x‖ * ‖D' x‖) := by linarith
      _ ≤ _ := by
        rw [← div_eq_inv_mul, add_comm, ← sub_le_iff_le_add, le_div_iff₀ hu]
        linarith only [sq_nonneg (u * ‖D x‖ - ‖D' x‖)]
  have hw : Continuous (fun x => h⁻¹ * f x + g x) := (continuous_const.mul hcf).add hcg
  have hw0 : ∀ x, 0 ≤ h⁻¹ * f x + g x := fun x => add_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (sq_nonneg _)) (hg x)
  refine (Finset.sum_le_sum (fun i (_ : i ∈ samples) =>
    local_sample hcf hcd hcg (fun x => (hd x).norm_sq) hg hdom (α i) hh)).trans ?_
  apply (separated_integrals samples α hb hsep hw hw0).trans
  rw [intervalIntegral.integral_add ((hcf.const_mul h⁻¹).intervalIntegrable _ _)
    (hcg.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  unfold g f
  erw [intervalIntegral.integral_add
    (((hc.norm.pow 2).const_mul u).intervalIntegrable _ _)
    (((hc'.norm.pow 2).const_mul u⁻¹).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [Pi.pow_apply]
  exact le_of_eq (by ring)

theorem additive {ι : Type*} (samples : Finset ι) (α : ι → ℝ)
    {h : ℝ} (hh : 0 < h) (hb : ∀ i ∈ samples, h ≤ α i ∧ α i ≤ 1)
    (hsep : ∀ i ∈ samples, ∀ j ∈ samples, i ≠ j → h ≤ |α i - α j|)
    (s : Finset ℕ) (b : ℕ → ℂ) {M : ℕ} (hM : 0 < M) (hm : ∀ n ∈ s, n ≤ M) :
    (∑ i ∈ samples, ‖poly s b (α i)‖^2) ≤ (h⁻¹ + 4*π*M) * ∑ n ∈ s, ‖b n‖^2 := by
  have hu : 0 < 2 * π * (M:ℝ) := by positivity
  have hs := sampled_norm_sq samples α hh hb hsep (continuous_poly s b)
    (continuous_poly s (dCoeff b)) (deriv_poly s b) hu
  rw [parseval s b] at hs
  apply hs.trans
  apply le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (derivative_energy s b hm) (inv_nonneg.mpr hu.le)) _)
  exact le_of_eq (by field_simp; ring)

theorem norm_phase (n : ℕ) (x : ℝ) : ‖phase n x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem shift (k : ℕ) (s : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) :
    ‖∑ n ∈ s, b n * phase (n+k) x‖ = ‖poly s b x‖ := by
  have hh (n : ℕ) : phase (n+k) x = phase n x * phase k x := by
    unfold phase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [hh, ← mul_assoc, ← Finset.sum_mul, norm_mul, norm_phase, mul_one]
  rfl

end SpectralChen.LargeSieve
end
end

-- LargeSieveMultiplicative.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Real

variable {r : ℕ} [NeZero r]

def numerator (a : ZMod r) := if a.val = 0 then r else a.val

theorem numerator_cast (a : ZMod r) : (numerator a : ZMod r) = a := by
  unfold numerator
  split
  · next h => rw [(ZMod.val_eq_zero a).mp h, ZMod.natCast_self]
  · exact ZMod.natCast_zmod_val _

theorem numerator_range (a : ZMod r) : 0 < numerator a ∧ numerator a ≤ r := by
  unfold numerator
  split
  · exact ⟨NeZero.pos _, le_rfl⟩
  · next h => exact ⟨Nat.pos_of_ne_zero h, a.val_lt.le⟩

theorem numerator_coprime {a : ZMod r} (h : a ∈ residues r) :
    (numerator a).Coprime r := by
  rw [← ZMod.isUnit_iff_coprime, numerator_cast]
  exact (Finset.mem_filter.mp h).2

theorem fraction_phase (a : ZMod r) (n : ℕ) :
    ZMod.stdAddChar ((n : ZMod r) * a) = phase n ((numerator a : ℝ) / r) := by
  have he := ZMod.stdAddChar_coe (N := r) ((n:ℤ) * numerator a)
  push_cast at he
  rw [numerator_cast] at he
  rw [he, phase]
  push_cast
  congr 1
  ring

theorem sample_bound (s : Finset ℕ) (b : ℕ → ℂ) :
    (r:ℝ) / r.totient * (∑ χ ∈ primitiveChars r, ‖twisted s b χ‖^2) ≤
      ∑ a ∈ residues r, ‖poly s b ((numerator a : ℝ) / r)‖^2 := by
  simpa only [additiveImage, fraction_phase, poly] using primitive_bound (r := r) s b

abbrev FractionIndex := Σ d : ℕ+, ZMod (d:ℕ)
def indices (T : Finset ℕ+) : Finset FractionIndex :=
  T.sigma (fun d => residues (d:ℕ))
def point (i : FractionIndex) : ℝ := (numerator i.2 : ℝ) / (i.1 : ℕ)

theorem cross_ne {d e : ℕ+} {a : ZMod (d:ℕ)} {b : ZMod (e:ℕ)}
    (ha : a ∈ residues (d:ℕ)) (hb : b ∈ residues (e:ℕ))
    (hne : (⟨d, a⟩ : FractionIndex) ≠ ⟨e, b⟩) :
    numerator a * (e:ℕ) ≠ numerator b * (d:ℕ) := by
  intro h
  have hde : (d:ℕ) ∣ (e:ℕ) :=
    (numerator_coprime ha).symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _)
  have hed : (e:ℕ) ∣ (d:ℕ) :=
    (numerator_coprime hb).symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  have he := PNat.coe_injective (Nat.dvd_antisymm hde hed)
  subst e
  have hab := Nat.eq_of_mul_eq_mul_right d.pos h
  have hx := congrArg (fun n : ℕ => (n : ZMod (d:ℕ))) hab
  simp only [numerator_cast] at hx
  subst b
  exact hne rfl

theorem rational_gap {a b d e Q : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdQ : d ≤ Q) (heQ : e ≤ Q) (hne : a*e ≠ b*d) :
    ((Q:ℝ)^2)⁻¹ ≤ |(a:ℝ)/d - (b:ℝ)/e| := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have h₁ : (1:ℝ) ≤ |(a:ℝ)*e - b*d| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have ht : (a:ℝ)*e + 1 ≤ b*d := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.mpr (.inr (by linarith))
    · have ht : (b:ℝ)*d + 1 ≤ a*e := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.mpr (.inl (by linarith))
  have h₂ : (d:ℝ)*e ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hdQ heQ
  rw [div_sub_div _ _ hd'.ne' he'.ne', abs_div, abs_of_pos (mul_pos hd' he'), ← one_div]
  rw [mul_comm (d:ℝ) b]
  exact div_le_div₀ (abs_nonneg _) h₁ (mul_pos hd' he') h₂

variable {T : Finset ℕ+} {Q : ℕ}

theorem points_separated (hT : ∀ d ∈ T, (d:ℕ) ≤ Q) :
    ∀ i ∈ indices T, ∀ j ∈ indices T, i ≠ j → ((Q:ℝ)^2)⁻¹ ≤ |point i - point j| := by
  rintro ⟨d, a⟩ hi ⟨e, b⟩ hj hne
  obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hi
  obtain ⟨he, hb⟩ := Finset.mem_sigma.mp hj
  exact rational_gap d.pos e.pos (hT d hd) (hT e he) (cross_ne ha hb hne)

theorem points_range (hT : ∀ d ∈ T, (d:ℕ) ≤ Q) :
    ∀ i ∈ indices T, ((Q:ℝ)^2)⁻¹ ≤ point i ∧ point i ≤ 1 := by
  rintro ⟨d, a⟩ hi
  have hd : (d:ℕ) ≤ Q := hT d (Finset.mem_sigma.mp hi).1
  have hd' : 0 < ((d:ℕ):ℝ) := by exact_mod_cast d.pos
  have hdQ : (d:ℕ) ≤ Q^2 := hd.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨ha, hb⟩ := numerator_range a
  change _ ≤ (numerator a : ℝ) / (d:ℕ) ∧ (numerator a : ℝ) / (d:ℕ) ≤ _
  rw [← one_div]
  exact ⟨div_le_div₀ (by positivity) (by exact_mod_cast ha) hd' (by exact_mod_cast hdQ),
    (div_le_one hd').mpr (by exact_mod_cast hb)⟩

theorem multiplicative (hQ : 0 < Q) (hT : ∀ d ∈ T, (d:ℕ) ≤ Q)
    (s : Finset ℕ) (b : ℕ → ℂ) {M : ℕ} (hM : 0 < M) (hm : ∀ n ∈ s, n ≤ M) :
    (∑ d ∈ T, ((d:ℕ):ℝ) / (d:ℕ).totient *
      ∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s b χ‖^2) ≤
      ((Q:ℝ)^2 + 4*π*M) * ∑ n ∈ s, ‖b n‖^2 := by
  have h := additive (indices T) point (by positivity : 0 < ((Q:ℝ)^2)⁻¹)
    (points_range hT) (points_separated hT) s b hM hm
  rw [inv_inv, indices, Finset.sum_sigma] at h
  exact (Finset.sum_le_sum (fun d (_ : d ∈ T) => sample_bound (r := (d:ℕ)) s b)).trans h

end SpectralChen.LargeSieve
end
end

-- LargeSieveBilinear.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Real

def weightedEnergy (s : Finset ℕ) (b : ℕ → ℂ) (d : ℕ+) : ℝ :=
  ((d:ℕ):ℝ) / (d:ℕ).totient * ∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s b χ‖^2

theorem weightedEnergy_nonneg (s : Finset ℕ) (b : ℕ → ℂ) (d : ℕ+) :
    0 ≤ weightedEnergy s b d := by
  unfold weightedEnergy
  positivity

theorem conductor_weight {R l : ℕ} (hl : 0 < l) (d : ℕ+) (hd : R ≤ (d:ℕ)) :
    (R:ℝ) * l.totient / (l*(d:ℕ)).totient ≤ ((d:ℕ):ℝ) / (d:ℕ).totient := by
  have hp : 0 < ((d:ℕ).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr d.pos
  have hq : 0 < ((l*(d:ℕ)).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hl d.pos)
  rw [div_le_div_iff₀ hq hp, mul_assoc]
  exact_mod_cast Nat.mul_le_mul hd (Nat.totient_super_multiplicative l (d:ℕ))

theorem paired_energy {R l : ℕ} (hl : 0 < l) (d : ℕ+) (hd : R ≤ (d:ℕ))
    (s t : Finset ℕ) (a b : ℕ → ℂ) :
    ((R:ℝ) * l.totient) *
      ((∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s a χ * twisted t b χ‖) /
        (l*(d:ℕ)).totient) ≤
    √(weightedEnergy s a d) * √(weightedEnergy t b d) := by
  let w := ((d:ℕ):ℝ) / (d:ℕ).totient
  have hw : 0 ≤ w := by unfold w; positivity
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (primitiveChars (d:ℕ))
    (fun χ => ‖twisted s a χ‖) (fun χ => ‖twisted t b χ‖)
  simp only [norm_mul]
  rw [← mul_div_assoc, mul_comm ((R:ℝ) * l.totient), mul_div_assoc, mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (conductor_weight hl d hd)
    (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  apply (mul_le_mul_of_nonneg_left hc hw).trans_eq
  unfold weightedEnergy
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hw]

theorem bilinear {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) :
    (∑ d ∈ T, (∑ χ ∈ primitiveChars (d:ℕ), ‖twisted s a χ * twisted t b χ‖) /
        (l*(d:ℕ)).totient) ≤
    (√(((2*(R:ℝ))^2 + 4*π*M) * ∑ n ∈ s, ‖a n‖^2) *
     √(((2*(R:ℝ))^2 + 4*π*K) * ∑ n ∈ t, ‖b n‖^2)) /
      ((R:ℝ) * l.totient) := by
  have hp : 0 < (R:ℝ) * l.totient := by
    exact_mod_cast Nat.mul_pos hR (Nat.totient_pos.mpr hl)
  have ha := multiplicative (by omega : 0 < 2 * R) (fun d hd => (hT d hd).2) s a hM hs
  have hb := multiplicative (by omega : 0 < 2 * R) (fun d hd => (hT d hd).2) t b hK ht
  push_cast at ha hb
  rw [le_div_iff₀ hp, mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun d hd => paired_energy hl d (hT d hd).1 s t a b)).trans ?_
  refine (Real.sum_sqrt_mul_sqrt_le T (weightedEnergy_nonneg s a)
    (weightedEnergy_nonneg t b)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end SpectralChen.LargeSieve
end
end

-- DispersionPrefix.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

abbrev Spectrum := (r : ℕ) → DirichletCharacter ℂ r → ℂ

def blockCost (T : Finset ℕ+) (l : ℕ) (G : Spectrum) : ℝ :=
  ∑ d ∈ T, (∑ χ ∈ primitiveChars (d:ℕ), ‖G d χ‖) / (l*(d:ℕ)).totient

theorem blockCost_add (T : Finset ℕ+) (l : ℕ) (G H : Spectrum) :
    blockCost T l (G+H) ≤ blockCost T l G + blockCost T l H := by
  unfold blockCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => norm_add_le _ _)) (by positivity)

theorem blockCost_sub (T : Finset ℕ+) (l : ℕ) (G H : Spectrum) :
    blockCost T l (G-H) ≤ blockCost T l G + blockCost T l H := by
  unfold blockCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => norm_sub_le _ _)) (by positivity)

def rectangular (s t : Finset ℕ) (a b : ℕ → ℂ) : Spectrum :=
  fun _ χ => twisted s a χ * twisted t b χ

def prefixSum (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ) : Spectrum :=
  fun _ χ => ∑ d ∈ s, a d * χ d * twisted (t.filter (fun j => j ≤ y d)) b χ

def before (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) := s.filter (fun d => y d < p)
def after (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) := s.filter (fun d => ¬ y d < p)

theorem split_card (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) :
    ((before s y p).card:ℝ) + (after s y p).card = s.card := by
  exact_mod_cast card_filter_add_card_filter_not (s:=s) (fun d => y d < p)

theorem prefix_single (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ)
    {x : ℕ} (ht : ∀ j ∈ t, j = x) :
    prefixSum s t a b y = rectangular (after s y x) t a b := by
  funext r χ
  unfold prefixSum rectangular after
  rw [twisted, sum_mul, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hy : y d < x
  · have he : t.filter (fun j => j ≤ y d) = ∅ :=
      filter_eq_empty_iff.mpr fun j hj => by rw [ht j hj]; omega
    simp [he,hy,twisted]
  · have he : t.filter (fun j => j ≤ y d) = t :=
      filter_true_of_mem fun j hj => by rw [ht j hj]; omega
    simp only [hy, not_false_eq_true, ↓reduceIte, he]

theorem prefix_split (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ) (p : ℕ) :
    prefixSum s t a b y =
      prefixSum (before s y p) (before t id p) a b y +
      prefixSum (after s y p) (after t id p) a b y +
      rectangular (after s y p) (before t id p) a b := by
  funext r χ
  simp only [Pi.add_apply, prefixSum, rectangular]
  rw [← sum_filter_add_sum_filter_not s (fun d => y d < p), add_assoc,
    show twisted (after s y p) a χ = ∑ d ∈ after s y p, a d * χ d from rfl,
    sum_mul, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have h := (mem_filter.mp hd).2
    have he : t.filter (fun j => j ≤ y d) =
        (before t id p).filter (fun j => j ≤ y d) := by
      ext j; by_cases hj : j ∈ t <;> simp [before, hj]; omega
    rw [he]
  · refine sum_congr rfl fun d hd => ?_
    have h := (mem_filter.mp hd).2
    rw [← mul_add]
    congr 1
    have ha : (t.filter (fun j => j ≤ y d)).filter (fun j => j < p) = before t id p := by
      ext j; by_cases hj : j ∈ t <;> simp [before, hj]; omega
    have hb : (t.filter (fun j => j ≤ y d)).filter (fun j => ¬j < p) =
        (after t id p).filter (fun j => j ≤ y d) := by
      ext j; simp only [mem_filter, after, id_eq]; tauto
    unfold twisted
    rw [← sum_filter_add_sum_filter_not _ (fun j => j < p), ha, hb, add_comm]

theorem sqrt_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a*√c + √b*√d ≤ √(a+b)*√(c+d) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have ht := sq_nonneg (√a*√d-√b*√c)
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd] at ht
  rw [add_sq, mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd]
  linarith

theorem prefix_bound (T : Finset ℕ+) (l : ℕ) (S U : Finset ℕ) (a b : ℕ → ℂ)
    (y : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ s ⊆ S, ∀ t ⊆ U, blockCost T l (rectangular s t a b) ≤
      C * (√(s.card:ℝ)*√(t.card:ℝ))) (k : ℕ)
    {s t : Finset ℕ} (hs : s ⊆ S) (ht : t ⊆ U)
    {x : ℕ} (hx : ∀ i ∈ t, x ≤ i ∧ i < x+2^k) :
    blockCost T l (prefixSum s t a b y) ≤ ((k:ℝ)+1)*C*(√(s.card:ℝ)*√(t.card:ℝ)) := by
  induction k generalizing s t x with
  | zero =>
    rw [prefix_single s t a b y (x:=x) (by intro i hi; have h := hx i hi; simp at h; omega)]
    refine (hr _ ((filter_subset _ _).trans hs) _ ht).trans ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    gcongr
    exact filter_subset _ _
  | succ k ih =>
    let p := x+2^k
    let s₁ := before s y p
    let s₂ := after s y p
    let t₁ := before t id p
    let t₂ := after t id p
    have hs₁ : s₁ ⊆ s := filter_subset _ _
    have hs₂ : s₂ ⊆ s := filter_subset _ _
    have ht₁ : t₁ ⊆ t := filter_subset _ _
    have ht₂ : t₂ ⊆ t := filter_subset _ _
    have h₁ := ih (hs₁.trans hs) (ht₁.trans ht) (x:=x) (fun i hi =>
      ⟨(hx i (ht₁ hi)).1,(mem_filter.mp hi).2⟩)
    have h₂ := ih (hs₂.trans hs) (ht₂.trans ht) (x:=p) (by
      intro i hi
      have h := (hx i (ht₂ hi)).2
      rw [pow_succ] at h
      have hh : ¬i < p := (mem_filter.mp hi).2
      unfold p at *
      omega)
    have h₃ := hr s₂ (hs₂.trans hs) t₁ (ht₁.trans ht)
    have hc : √(s₁.card:ℝ)*√(t₁.card:ℝ) + √(s₂.card:ℝ)*√(t₂.card:ℝ) ≤
        √(s.card:ℝ)*√(t.card:ℝ) := by
      rw [← split_card s y p, ← split_card t id p]
      exact sqrt_pair (by positivity) (by positivity) (by positivity) (by positivity)
    have hd : √(s₂.card:ℝ)*√(t₁.card:ℝ) ≤ √(s.card:ℝ)*√(t.card:ℝ) := by
      have := card_le_card hs₂
      have := card_le_card ht₁
      gcongr
    rw [prefix_split s t a b y p]
    refine (blockCost_add _ _ _ _).trans (add_le_add
      ((blockCost_add _ _ _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans ?_)
    rw [← mul_add, Nat.cast_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hd hC)).trans_eq (by ring)

end SpectralChen.LargeSieve
end
end

-- DispersionProduct.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

def sieveConstant (M K R l : ℕ) (A : ℝ) :=
  16*A*(√(M:ℝ)+R)*(√(K:ℝ)+R) / ((R:ℝ)*l.totient)

theorem sieve_root (M R : ℕ) {A : ℝ} (hA : 0 ≤ A) (s : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    √(((2*(R:ℝ))^2 + 4*π*M) * ∑ i ∈ s, ‖a i‖^2) ≤
      4*(√(M:ℝ)+R)*A*√(s.card:ℝ) := by
  have h₁ : √((2*(R:ℝ))^2 + 4*π*M) ≤ 4*(√(M:ℝ)+R) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg M),
      mul_nonneg (sqrt_nonneg (M:ℝ)) (Nat.cast_nonneg R)]
  have h₂ : √(∑ i ∈ s, ‖a i‖^2) ≤ A*√(s.card:ℝ) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity), mul_comm]
    exact (sum_le_sum (fun i (hi : i ∈ s) =>
      pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2)).trans_eq (by simp)
  rw [sqrt_mul (by positivity), mul_assoc _ A]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem rectangle_sieve {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) :
    blockCost T l (rectangular s t a b) ≤
      sieveConstant M K R l A * (√(s.card:ℝ)*√(t.card:ℝ)) := by
  refine (bilinear hR hl hT s t a b hM hK hs ht).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (sieve_root M R hA s a ha) (sieve_root K R one_pos.le t b hb)
      (by positivity) (by positivity)) (by positivity :
        0 ≤ (R:ℝ)*l.totient)).trans_eq ?_
  unfold sieveConstant
  ring

def productWindow (s : Finset ℕ) (a b : ℕ → ℂ) (x y : ℕ → ℕ) : Spectrum :=
  fun _ χ => ∑ d ∈ s, a d * χ d * twisted (Ioc (x d) (y d)) b χ

theorem productWindow_eq (s : Finset ℕ) (a b : ℕ → ℂ) (x y : ℕ → ℕ)
    {K : ℕ} (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    productWindow s a b x y =
      prefixSum s (Icc 1 K) a b y - prefixSum s (Icc 1 K) a b x := by
  funext r χ
  simp only [Pi.sub_apply, productWindow, prefixSum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h := hxy d hd
  rw [← mul_sub]
  congr 1
  have he (u : ℕ) (hu : u ≤ K) : (Icc 1 K).filter (fun j => j ≤ u) = Ioc 0 u := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  unfold twisted
  rw [he (y d) h.2, he (x d) (h.1.trans h.2)]
  exact eq_sub_of_add_eq (by rw [add_comm, sum_Ioc_consecutive _ (Nat.zero_le _) h.1])

theorem product_sieve {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : s ⊆ Icc 1 M) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ j, ‖b j‖ ≤ 1)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    blockCost T l (productWindow s a b x y) ≤
    2*((Nat.log 2 K:ℕ)+2:ℝ)*sieveConstant M K R l A * (√(M:ℝ)*√(K:ℝ)) := by
  let C := sieveConstant M K R l A
  have hC : 0 ≤ C := by unfold C sieveConstant; positivity
  have h (z : ℕ → ℕ) : blockCost T l (prefixSum s (Icc 1 K) a b z) ≤
      (((Nat.log 2 K:ℕ):ℝ)+2)*C*(√(M:ℝ)*√(K:ℝ)) := by
    have hx : ∀ i ∈ Icc 1 K, 1 ≤ i ∧ i < 1+2^(Nat.log 2 K+1) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      omega
    refine (prefix_bound T l s (Icc 1 K) a b z hC ?_ (Nat.log 2 K+1)
      (Subset.refl _) (Subset.refl _) hx).trans ?_
    · exact fun t ht u hu => rectangle_sieve hR hl hT t u a b hM hK
        (fun i hi => (mem_Icc.mp (hs (ht hi))).2) (fun i hi => (mem_Icc.mp (hu hi)).2)
        hA (fun i hi => ha i (ht hi)) (fun j _ => hb j)
    · have hcard : s.card ≤ M := (card_le_card hs).trans_eq (by simp)
      simp only [Nat.cast_add, Nat.cast_one, show ∀ i : ℝ, i+1+1=i+2 by intro; ring,
        Nat.card_Icc, Nat.add_sub_cancel]
      gcongr
  rw [productWindow_eq s a b x y hxy]
  exact (blockCost_sub _ _ _ _).trans ((add_le_add (h y) (h x)).trans_eq (by unfold C; ring))

end SpectralChen.LargeSieve
end
end

-- DispersionSaving.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real

theorem cross_root {M K N Z : ℝ}
    (hm : 0 ≤ M) (hk : 0 ≤ K) (hn : 0 ≤ N)
    (hp : M*K ≤ 2*N) (hM : Z^80*M ≤ 2*N) :
    Z^40*√M*(√M*√K) ≤ 2*N := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hm, sq_sqrt hk,
    ← pow_mul, show 40*2=80 by rfl, sq (2*N)]
  exact mul_le_mul hM hp (by positivity) (by positivity)

theorem saving_numeric {M K N R Z : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hn : 0 ≤ N) (hr : 0 < R) (hp : M*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*R^2 ≤ N) (hl : Z^40 ≤ 2*R) :
    Z^40*(√M+R)*(√K+R)*(√M*√K) ≤ 10*N*R := by
  have h₁ := cross_root hm hk hn hp hM
  have h₂ := cross_root hk hm hn ((mul_comm K M).le.trans hp) hK
  have h₃ : Z^40*R*(√M*√K) ≤ 2*N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hm, sq_sqrt hk,
      ← pow_mul, show 40*2=80 by rfl, sq (2*N)]
    exact mul_le_mul (hR.trans (by linarith)) hp (by positivity) (by positivity)
  have h₄ := mul_le_mul hl hp (by positivity) (by positivity)
  calc
    _ = Z^40*(M*K) + R*(Z^40*√M*(√M*√K) + Z^40*√K*(√K*√M) +
        Z^40*R*(√M*√K)) := by
      conv_rhs => lhs; rhs; rw [← sq_sqrt hm, ← sq_sqrt hk]
      ring
    _ ≤ 2*R*(2*N) + R*(2*N+2*N+2*N) := by gcongr
    _ = _ := by ring

theorem product_power {T : Finset ℕ+} {R l : ℕ} (hr : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ Z) (hb : ∀ j, ‖b j‖ ≤ 1)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K)
    {N : ℝ} (hn : 0 ≤ N) (hp : (M:ℝ)*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    (hlog : ((Nat.log 2 K:ℕ):ℝ)+2 ≤ Z) :
    blockCost T l (productWindow s a b x y) ≤
      (1/(l.totient:ℝ)) * (320*Z^2*N/Z^40) := by
  have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have h := saving_numeric (by positivity : 0 ≤ (M:ℝ)) (by positivity : 0 ≤ (K:ℝ))
    hn hr' hp hM hK hR hL
  refine (product_sieve hr hl hT s a b hm hk hs hz.le ha hb x y hxy).trans ?_
  unfold sieveConstant
  calc
    _ = 32*Z*(((Nat.log 2 K:ℕ):ℝ)+2) *
        (Z^40*(√(M:ℝ)+R)*(√(K:ℝ)+R)*(√(M:ℝ)*√(K:ℝ))) /
        (Z^40*R*l.totient) := by field_simp; ring
    _ ≤ 32*Z*Z*(10*N*R)/(Z^40*R*l.totient) := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hlog (by positivity)) h (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end SpectralChen.LargeSieve
end
end

-- FixedLow.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real Filter
open scoped Classical

theorem mesh_control {δ η : ℝ} (hδ : 0 < δ) (hd : δ < 1) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ K : ℕ, 4 ≤ K ∧
      ((edges N K).card:ℝ) ≤ 10*(N:ℝ)^(1-δ/6) ∧
      ∀ S ⊆ Icc 1 N, ((cells S K).card:ℝ) ≤ 4*(N:ℝ)^(δ/6+η) := by
  have hl := (tendsto_rpow_atTop (show 0 < δ/6 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 4),
    log_loss_eventually 1 logScale_pos he, eventually_ge_atTop 1] with N hN hL h₁
  change 4 ≤ (N:ℝ)^(δ/6) at hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast h₁
  let K := ⌈(N:ℝ)^(δ/6)⌉₊
  have hk : (N:ℝ)^(δ/6) ≤ K := Nat.le_ceil _
  have hk' : (K:ℝ) ≤ 2*(N:ℝ)^(δ/6) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(δ/6))).le.trans (by linarith)
  have hk₄ : 4 ≤ K := by exact_mod_cast hN.trans hk
  refine ⟨K,hk₄,?_,?_⟩
  · have ht : ((3*N/K : ℕ):ℝ) ≤ 3*(N:ℝ)^(1-δ/6) := by
      apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^(δ/6) by positivity)
      calc
        _ ≤ ((3*N/K : ℕ):ℝ)*K := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ 3*(N:ℝ) := by exact_mod_cast Nat.div_mul_le_self (3*N) K
        _ = _ := by rw [mul_assoc, ← rpow_add hp, sub_add_cancel, rpow_one]
    have hq := one_le_rpow (show 1 ≤ (N:ℝ) by exact_mod_cast h₁)
      (show 0 ≤ 1-δ/6 by linarith)
    refine (Nat.cast_le.mpr (edges_card N K)).trans ?_
    push_cast
    linarith
  · intro S hS
    have ht := Real.natLog_le_logb N 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at ht
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    have h₃ := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast h₁)
    have h₄ : 0 < (log 2)⁻¹ := by positivity
    rw [pow_one,logScale] at hL
    have hb : ((Nat.log 2 N:ℕ):ℝ)+1 ≤ (N:ℝ)^η := by nlinarith
    refine (Nat.cast_le.mpr (cells_card (by omega : 0 < K) hS)).trans ?_
    push_cast
    rw [rpow_add hp]
    exact (mul_le_mul hb (mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)).trans_eq (by ring)

theorem lowD_scales {N δ η : ℝ} (hp : 0 < N) :
    2*(N*(10*N^(1-δ/6)*(N^η*N^η)^2)) +
    2*((4*N^(δ/6+η))^2*(N^η*(64*N^(2-δ/2+η)))) =
    2068*N^(2-δ/6+4*η) := by
  have h₁ : N*N^(1-δ/6)*(N^η*N^η)^2 = N^(2-δ/6+4*η) := by
    rw [← rpow_add hp, ← rpow_natCast _ 2, ← rpow_mul hp.le]
    nth_rw 1 [← rpow_one N]
    rw [← rpow_add hp, ← rpow_add hp]
    congr 1
    push_cast
    ring
  have h₂ : (N^(δ/6+η))^2*N^η*N^(2-δ/2+η) = N^(2-δ/6+4*η) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hp.le, ← rpow_add hp, ← rpow_add hp]
    congr 1
    push_cast
    ring
  linear_combination 20*h₁ + 2048*h₂

theorem two_squares (a b : ℂ) : ‖a‖^2 ≤ 2*‖a-b‖^2 + 2*‖b‖^2 := by
  have h : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
    simpa using norm_add_le (a-b) b
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖a-b‖-‖b‖)])

theorem lowD (b : Band) (hb : b.size ≤ 1/2) {δ ε : ℝ}
    (hδ : 0 < δ) (hd : δ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (∑ χ ∈ middleChars N δ, ‖unitTransform (center N) (b.weight N) χ‖^2) ≤
        (N:ℝ)^(2-δ/6+ε) := by
  let η := ε/8
  have he : 0 < η := by unfold η; positivity
  have hl := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 2068), eventually_ge_atTop 1,
    mesh_control hδ hd he, cf_subpower b he, tau_subpower he, moved_middle_bound b hb he]
    with N hL hN hm ha ht hu
  intro _
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨K,hk,h₁,h₂⟩ := hm
  have hv := moved_error b (by positivity) ha ht hk δ
  let A := unitTransform (center N) (b.weight N) (N:=N)
  let B := unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) (N:=N)
  calc
    _ ≤ ∑ χ ∈ middleChars N δ, (2*‖A χ-B χ‖^2 + 2*‖B χ‖^2) :=
      sum_le_sum fun χ _ => two_squares (A χ) (B χ)
    _ ≤ 2*((N:ℝ)*((edges N K).card*((N:ℝ)^η*(N:ℝ)^η)^2)) +
        2*(((cells (b.mods N) K).card:ℝ)^2 * (tau N * (64*(N:ℝ)^(2-δ/2+η)))) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
        (mul_le_mul_of_nonneg_left (hu K hk δ) (by norm_num))
    _ ≤ 2068*(N:ℝ)^(2-δ/6+4*η) := by
      rw [← lowD_scales hp]
      have hc := h₂ (b.mods N) (filter_subset _ _)
      have hh := ht N hN le_rfl
      have hn := tau_nonneg N
      gcongr
    _ ≤ _ := by
      change 2068 ≤ (N:ℝ)^(ε/2) at hL
      refine (mul_le_mul_of_nonneg_right hL (by positivity :
        0 ≤ (N:ℝ)^(2-δ/6+4*η))).trans_eq ?_
      rw [← rpow_add hp]
      unfold η
      congr 1
      ring

end SpectralChen.LargeSieve
end
end
