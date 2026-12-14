import Conjectures.Goldbach.ZwsSharp.FixedPolynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: LargeSieve, LargeSieveMultiplicative, LargeSieveBilinear. Grouped and scoped for this proof. -/
/- LargeSieve.lean -/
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


/- LargeSieveMultiplicative.lean -/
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


/- LargeSieveBilinear.lean -/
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
