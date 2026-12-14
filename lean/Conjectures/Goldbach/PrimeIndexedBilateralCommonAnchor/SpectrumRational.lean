import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumMap
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSeries
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumReference
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumPeriod
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumGate
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumWindow

open Filter

namespace BilateralAnchor

variable (d : ℕ → specFrame) (hd : specSeq d) (Q : ℕ) [NeZero Q]

include hd in
theorem specClass_rat_eq_iff (a b : ℕ) :
    specClass d (specRat a Q) = specClass d (specRat b Q) ↔ (a : ZMod Q) = b := by
  simpa only [zero_smul, zero_add, true_and, eq_self, ZMod.natCast_eq_natCast_iff,
    Nat.ModEq.mul_right_cancel_iff' (NeZero.ne Q)] using
    spec_base_eq hd 0 0 a Q b Q (NeZero.pos Q) (NeZero.pos Q)

/-- Rational frequencies of a fixed denominator as a cyclic subgroup. -/
def specHarmonic : ZMod Q →+ specGroup d :=
  AddMonoidHom.mk' (fun a => specClass d (specRat a.val Q)) (by
    intro a b
    refine ((specClass_rat_eq_iff d hd Q (a+b).val (a.val+b.val)).mpr (by simp)).trans ?_
    rw [← map_add, specClass_eq]
    exact Eventually.of_forall fun k => by simp [add_mul])

theorem specHarmonic_apply (a : ZMod Q) :
    specHarmonic d hd Q a = specClass d (specRat a.val Q) := rfl

theorem specHarmonic_injective : Function.Injective (specHarmonic d hd Q) := by
  intro a b hab
  simpa using (specClass_rat_eq_iff d hd Q a.val b.val).mp hab

@[simp] theorem specHarmonic_natCast (a : ℕ) :
    specHarmonic d hd Q (a : ZMod Q) = specClass d (specRat a Q) :=
  (specClass_rat_eq_iff d hd Q (a : ZMod Q).val a).mpr (ZMod.natCast_zmod_val _)

theorem specHarmonic_of_dvd (a q : ℕ) (hq : q ∣ Q) :
    specClass d (specRat a q) = specHarmonic d hd Q ((a * (Q / q) : ℕ) : ZMod Q) := by
  rw [specHarmonic_natCast]
  have hq' := Nat.pos_of_dvd_of_pos hq (NeZero.pos Q)
  have he := (spec_base_eq hd 0 0 a q (a * (Q / q)) Q hq' (NeZero.pos Q)).mpr
    ⟨rfl, by rw [mul_assoc, Nat.div_mul_cancel hq]⟩
  simpa only [zero_smul, zero_add] using he

theorem specHarmonic_mem_range (a q : ℕ) (hq : q ∣ Q) :
    specClass d (specRat a q) ∈ Set.range (specHarmonic d hd Q) :=
  ⟨_, (specHarmonic_of_dvd d hd Q a q hq).symm⟩

end BilateralAnchor

open Finset Filter Topology

namespace BilateralAnchor

def specRational (d : ℕ → specFrame) (x : specGroup d) : Prop :=
  ∃ a q : ℕ, 0 < q ∧ x = specClass d (specRat a q)

variable {d : ℕ → specFrame} (hd : specSeq d) (Q : ℕ → ℕ) [∀ n, NeZero (Q n)]
  (hQ : ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop, q ∣ Q n)

include hQ in
theorem specRational.eventually_mem {x : specGroup d} (hx : specRational d x) :
    ∀ᶠ n in atTop, x ∈ Set.range (specHarmonic d hd (Q n)) := by
  obtain ⟨a, q, hq, rfl⟩ := hx
  exact (hQ q hq).mono fun n hn => specHarmonic_mem_range d hd (Q n) a q hn

include hQ in
theorem spec_harmonic_sum (a b : specGroup d) (F : specGroup d × specGroup d → ℂ)
    (hf : Summable F) (hs : ∀ w, F w ≠ 0 →
      specRational d (w.1 + a) ∧ specRational d (w.2 + b)) :
    Tendsto (fun n => ∑ i : ZMod (Q n), ∑ j : ZMod (Q n),
      F (specHarmonic d hd (Q n) i - a, specHarmonic d hd (Q n) j - b))
      atTop (𝓝 (∑' w, F w)) := by
  classical
  let p (n : ℕ) (u : ZMod (Q n) × ZMod (Q n)) :=
    (specHarmonic d hd (Q n) u.1 - a, specHarmonic d hd (Q n) u.2 - b)
  have hi (n : ℕ) : Function.Injective (p n) := by
    intro x y he
    exact Prod.ext
      (specHarmonic_injective d hd _ (sub_left_inj.mp (congrArg Prod.fst he)))
      (specHarmonic_injective d hd _ (sub_left_inj.mp (congrArg Prod.snd he)))
  let S (n : ℕ) := univ.image (p n)
  have ht : Tendsto (fun n => ∑' w, Set.indicator (↑(S n)) F w)
      atTop (𝓝 (∑' w, F w)) := by
    refine tendsto_tsum_of_dominated_convergence hf.norm (fun w => ?_)
      (Eventually.of_forall fun n w => norm_indicator_le_norm_self F w)
    refine tendsto_const_nhds.congr' ?_
    by_cases hw : F w = 0
    · exact Eventually.of_forall fun n => by simp [Set.indicator, hw]
    obtain ⟨hu, hv⟩ := hs w hw
    filter_upwards [hu.eventually_mem hd Q hQ, hv.eventually_mem hd Q hQ] with n hn hm
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := hm
    refine (Set.indicator_of_mem (show w ∈ (↑(S n) : Set _) from ?_) F).symm
    exact mem_image.mpr ⟨(i,j), mem_univ _, by simp [p, hi, hj]⟩
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [← sum_eq_tsum_indicator F (S n)]
  unfold S
  rw [sum_image (hi n).injOn, Fintype.sum_prod_type]

end BilateralAnchor

namespace BilateralAnchor

variable {d : ℕ → specFrame} {x y : specGroup d} (hd : specSeq d)

theorem specHarmonic_rational {Q : ℕ} [NeZero Q] (u : ZMod Q) :
    specRational d (specHarmonic d hd Q u) :=
  ⟨u.val, Q, NeZero.pos Q, rfl⟩

namespace specRational

include hd

theorem zero : specRational d 0 := by
  simpa only [map_zero] using specHarmonic_rational hd (0 : ZMod 1)

theorem add (hx : specRational d x) (hy : specRational d y) :
    specRational d (x + y) := by
  obtain ⟨a, q, hq, rfl⟩ := hx
  obtain ⟨b, r, hr, rfl⟩ := hy
  let : NeZero (q*r) := ⟨(Nat.mul_pos hq hr).ne'⟩
  obtain ⟨u, hu⟩ := specHarmonic_mem_range d hd (q*r) a q (dvd_mul_right q r)
  obtain ⟨v, hv⟩ := specHarmonic_mem_range d hd (q*r) b r (dvd_mul_left r q)
  rw [← hu, ← hv, ← map_add]
  exact specHarmonic_rational hd _

theorem neg (hx : specRational d x) : specRational d (-x) := by
  obtain ⟨a, q, hq, rfl⟩ := hx
  let : NeZero q := ⟨hq.ne'⟩
  rw [← specHarmonic_natCast d hd q a, ← map_neg]
  exact specHarmonic_rational hd _

theorem sub (hx : specRational d x) (hy : specRational d y) :
    specRational d (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hd (hy.neg hd)

theorem nsmul (hx : specRational d x) (n : ℕ) : specRational d (n • x) := by
  obtain ⟨a, q, hq, rfl⟩ := hx
  let : NeZero q := ⟨hq.ne'⟩
  rw [← specHarmonic_natCast d hd q a, ← map_nsmul]
  exact specHarmonic_rational hd _

theorem zsmul (hx : specRational d x) (m : ℤ) : specRational d (m • x) := by
  obtain ⟨a, q, hq, rfl⟩ := hx
  let : NeZero q := ⟨hq.ne'⟩
  rw [← specHarmonic_natCast d hd q a, ← map_zsmul]
  exact specHarmonic_rational hd _

theorem mem_base (hx : specRational d x) : x ∈ specBase d hd := by
  obtain ⟨a, q, hq, rfl⟩ := hx
  exact mem_specBase.mpr ⟨0, a, q, hq, by simp⟩

end specRational

theorem specBase_iff_rational :
    x ∈ specBase d hd ↔ ∃ m : ℤ, specRational d (x - specClass d (m • specOne)) := by
  constructor
  · intro hx
    obtain ⟨m, a, q, hq, rfl⟩ := mem_specBase.mp hx
    exact ⟨m, a, q, hq, by rw [map_add, add_sub_cancel_left]⟩
  · rintro ⟨m, a, q, hq, he⟩
    refine mem_specBase.mpr ⟨m, a, q, hq, ?_⟩
    rw [map_add, ← he, add_sub_cancel]

end BilateralAnchor

namespace BilateralAnchor

/-- The integers, acting on rational arguments modulo one by multiplication. -/
noncomputable def specInteger : ℤ →+ specResidueGroup :=
  AddMonoidHom.mk' (fun n : ℤ => n • (⟨specRatTone, map_add specRatTone⟩ : specResidueGroup))
    (fun m n => add_zsmul _ m n)

theorem specInteger_apply (n : ℤ) (a : AddCircle (1 : ℚ)) :
    specResidueHom (specInteger n) a = n • specRatTone a := rfl

variable {Q : ℕ} [NeZero Q]

theorem specInteger_char_nat (x : ℤ) (a : ℕ) :
    (AddCircle.toCircle (specResidueHom (specInteger x)
      (((a : ℚ)/Q : ℚ) : AddCircle (1 : ℚ))) : ℂ) =
      ZMod.stdAddChar ((x : ZMod Q) * (a : ZMod Q)) := by
  have he : (x : ZMod Q) * (a : ZMod Q) = ((x * a : ℤ) : ZMod Q) := by
    rw [Int.cast_mul, Int.cast_natCast]
  rw [specInteger_apply, specRatTone_coe, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ← mul_div_assoc,
    spec_toCircle_wave, specWave, he, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem specInteger_char_int (x : ℤ) (a : ZMod Q) :
    (AddCircle.toCircle (specResidueHom (specInteger x)
      (((a.val : ℚ)/Q : ℚ) : AddCircle (1 : ℚ))) : ℂ) =
      ZMod.stdAddChar ((x : ZMod Q) * a) := by
  rw [specInteger_char_nat, ZMod.natCast_zmod_val]

theorem specInteger_char (r a : ZMod Q) :
    (AddCircle.toCircle (specResidueHom (specInteger r.val)
      (((a.val : ℚ)/Q : ℚ) : AddCircle (1 : ℚ))) : ℂ) =
      ZMod.stdAddChar (r * a) := by
  rw [specInteger_char_int, Int.cast_natCast, ZMod.natCast_zmod_val]

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

noncomputable def specTri (v : ℝ) : ℝ := max 0 (9/20000 - |v - 3/2000|)

theorem specTri_continuous : Continuous specTri := by
  unfold specTri
  fun_prop

theorem specTri_nonneg (v : ℝ) : 0 ≤ specTri v := le_max_left _ _

private theorem spec_wave_unit (m : ℤ) :
    (∫ t : ℝ in (1/4 : ℝ)..5/4, specWave (t * m)) = if m = 0 then 1 else 0 := by
  let f (t : ℝ) := specWave (t * m)
  have hf : Continuous f := specWave_continuous.comp (continuous_id.mul continuous_const)
  have he (t : ℝ) : f (t + 1/2) = specWave (1/2 * m) * f t := by
    unfold f
    rw [add_mul, specWave_add, mul_comm]
  have h₁ := intervalIntegral.integral_comp_add_right
    (a := 1/4) (b := 3/4) f (1/2)
  simp_rw [he] at h₁
  rw [intervalIntegral.integral_const_mul, show (1/4 : ℝ) + 1/2 = 3/4 by norm_num,
    show (3/4 : ℝ) + 1/2 = 5/4 by norm_num] at h₁
  have h₂ := specArchLaw_wave m
  rw [specArchLaw_integral f hf, add_mul, one_mul, h₁,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)] at h₂
  exact h₂

namespace specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (α : Measure (ℕ → Solo)) (r : specResidueGroup) (c : specCode)

noncomputable def centerInt : ℂ :=
  ∫ t : ℝ in (1/4 : ℝ)..5/4, ∫ x, specCoord c (e.point t r x) ∂α

noncomputable def stepInt : ℂ :=
  ∫ v : ℝ in (0 : ℝ)..1, (specTri v : ℂ) * (∫ y, specCoord c (e.point v r y) ∂α)

theorem centerInt_base [IsProbabilityMeasure α] (m : ℤ) (a q : ℕ) (hq : 0 < q)
    (hc : specClass d c = specClass d (m • specOne + specRat a q)) :
    e.centerInt α r c = (if m = 0 then 1 else 0 : ℂ) *
      (AddCircle.toCircle (specResidueHom r (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) := by
  unfold centerInt
  simp_rw [e.integral_coord_base_of_eq α _ r c m a q hq hc, AddCircle.toCircle_add,
    Circle.coe_mul, spec_toCircle_wave]
  rw [intervalIntegral.integral_mul_const, spec_wave_unit]

theorem centerInt_rat [IsProbabilityMeasure α] (a q : ℕ) (hq : 0 < q)
    (hc : specClass d c = specClass d (specRat a q)) :
    e.centerInt α r c =
      (AddCircle.toCircle (specResidueHom r (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) := by
  rw [e.centerInt_base α r c 0 a q hq (by simpa only [zero_smul, zero_add] using hc)]
  simp

theorem centerInt_off [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (hc : ¬specRational d (specClass d c)) : e.centerInt α r c = 0 := by
  by_cases hb : specClass d c ∈ specBase d hd
  · obtain ⟨m, a, q, hq, he⟩ := mem_specBase.mp hb
    have hm : m ≠ 0 := by
      intro h
      exact hc ⟨a, q, hq, by simpa only [h, zero_smul, zero_add] using he⟩
    rw [e.centerInt_base α r c m a q hq he, ite_eq_right hm, zero_mul]
  · simp only [centerInt, e.integral_coord_off α _ r c hb, intervalIntegral.integral_zero]

theorem stepInt_off [α.IsAddHaarMeasure] (hc : specClass d c ∉ specBase d hd) :
    e.stepInt α r c = 0 := by
  simp only [stepInt, e.integral_coord_off α _ r c hc, mul_zero, intervalIntegral.integral_zero]

theorem stepInt_base [IsProbabilityMeasure α] (m : ℤ) (a q : ℕ) (hq : 0 < q)
    (hc : specClass d c = specClass d (m • specOne + specRat a q)) :
    e.stepInt α r c = (∫ v : ℝ in (0 : ℝ)..1, specArch m v) *
      (AddCircle.toCircle (specResidueHom r (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) := by
  unfold stepInt
  simp_rw [e.integral_coord_base_of_eq α _ r c m a q hq hc, AddCircle.toCircle_add,
    Circle.coe_mul, spec_toCircle_wave, ← mul_assoc]
  rw [intervalIntegral.integral_mul_const]
  rfl

end specEmbedding
end BilateralAnchor

open Finset
namespace BilateralAnchor

/-- The shifted convolution identity on a finite cyclic group. As in
`spec_count`, inversion of the two wing functions works for every modulus. -/
theorem spec_twisted_dft {Q : ℕ} [NeZero Q] (f g h k : ZMod Q → ℝ) (T D : ZMod Q) :
    (∑ i : ZMod Q, ∑ j : ZMod Q, specHat f i * specHat g j * specHat h (T-i-j) *
      specHat k (D+6*(i-j))) =
    (∑ r : ZMod Q, ∑ s : ZMod Q,
      ((f (r-6*s) : ℂ) * (g (r+6*s) : ℂ) * (h r : ℂ) * (k s : ℂ)) *
        ZMod.stdAddChar (r*T+s*D)) / (Q : ℂ)^2 := by
  let F (r s i j : ZMod Q) :=
    (specHat f i * ZMod.stdAddChar (-((r-6*s)*i))) *
    (specHat g j * ZMod.stdAddChar (-((r+6*s)*j))) * (h r : ℂ) * (k s : ℂ) *
      ZMod.stdAddChar (r*T+s*D)
  have he (r s : ZMod Q) :
      (f (r-6*s) : ℂ) * (g (r+6*s) : ℂ) * (h r : ℂ) * (k s : ℂ) *
        ZMod.stdAddChar (r*T+s*D) = ∑ i, ∑ j, F r s i j := by
    rw [specHat_inversion f, specHat_inversion g]
    simp only [F, sum_mul, mul_sum]
    rw [sum_comm]
  have swap : (∑ r, ∑ s, ∑ i, ∑ j, F r s i j) = ∑ i, ∑ j, ∑ r, ∑ s, F r s i j := by
    let G (u v : ZMod Q × ZMod Q) := F u.1 u.2 v.1 v.2
    simpa only [Fintype.sum_prod_type, G] using (sum_comm (s := univ) (t := univ) (f := G))
  have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  symm
  simp only [he]
  rw [div_eq_iff (pow_ne_zero _ hQ), swap, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = specHat f i * specHat g j *
        (∑ r : ZMod Q, (h r : ℂ) * ZMod.stdAddChar (r*(T-i-j))) *
        (∑ s : ZMod Q, (k s : ℂ) * ZMod.stdAddChar (s*(D+6*(i-j)))) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      have hχ : ZMod.stdAddChar (-((r-6*s)*i)) * ZMod.stdAddChar (-((r+6*s)*j)) *
          ZMod.stdAddChar (r*T+s*D) =
          ZMod.stdAddChar (r*(T-i-j)) * ZMod.stdAddChar (s*(D+6*(i-j))) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      unfold F
      linear_combination (specHat f i * specHat g j * (h r : ℂ) * (k s : ℂ)) * hχ
    _ = _ := by rw [specHat_sum, specHat_sum]; ring

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specStepPhase_cast (P Q : ℕ) [NeZero Q] (hP : specPeriod P ∣ Q)
    (r : ZMod Q) (n : ℕ) :
    specStepPhase P r.val Q n = (specRough P (n : ZMod Q) : ℂ) *
      ZMod.stdAddChar ((n : ZMod Q) * r) := by
  have hw := specRough_intCast P hP (n : ℤ)
  rw [Int.cast_natCast, atomStepWeight_eq_rough, Nat.floor_natCast, Int.natAbs_natCast] at hw
  have he : (n : ZMod Q) * r = (((n : ℤ) * r.val : ℤ) : ZMod Q) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [specStepPhase, hw, he, ZMod.stdAddChar_coe, specWave, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast, ← mul_div_assoc]

private theorem spec_sum_full_periods (Q : ℕ) [NeZero Q] (f : ZMod Q → ℂ) (L : ℕ) :
    (∑ n ∈ range (L * Q), f n) = (L : ℂ) * ∑ r : ZMod Q, f r := by
  have h₀ := spec_val_sum Q (fun n => f n)
  simp only [ZMod.natCast_zmod_val] at h₀
  induction L with
  | zero => simp
  | succ L ih =>
    have he (n : ℕ) : f ((L * Q + n : ℕ) : ZMod Q) = f n := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp_rw [he, ← h₀]

/-- With any common period, the full arithmetic average is the normalized
positive-sign Fourier coefficient of the rough weight. -/
theorem specStepMean_hat (P Q : ℕ) [NeZero Q] (hP : specPeriod P ∣ Q) (r : ZMod Q) :
    specStepMean P r.val Q = specHat (specRough (M := Q) P) r := by
  let f (x : ZMod Q) := (specRough P x : ℂ) * ZMod.stdAddChar (x * r)
  have he : specStepPhase P r.val Q = (fun n : ℕ => f n) :=
    funext (specStepPhase_cast P Q hP r)
  have hp : (specPeriod P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specPeriod_pos P).ne'
  rw [specStepMean, he, spec_sum_full_periods, Nat.cast_mul, mul_div_mul_left _ _ hp]
  rfl

theorem specRepresents.gate_rational {d : ℕ → specFrame} {hd : specSeq d} {A : specData d}
    (ha : specRepresents d A) (P Q : ℕ) [NeZero Q] (hP : specPeriod P ∣ Q)
    (m : ℤ) (r : ZMod Q) :
    A (.inr P) (specClass d (m • specOne) + specHarmonic d hd Q r) =
      (∫ t : ℝ in (0 : ℝ)..1, specArch m t) * specHat (specRough (M := Q) P) r := by
  rw [specHarmonic_apply, ← map_add, ha.gate_base hd m P r.val Q (NeZero.pos Q),
    specStepMean_hat P Q hP]

end BilateralAnchor

open Filter Topology Finset MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d}

def specResidueMatch (ρ : Measure specResidueGroup) {Q : ℕ}
    [NeZero Q] (f : ZMod Q → ℝ) : Prop :=
  ∀ a : ZMod Q, (∫ r, (AddCircle.toCircle (specResidueHom r
      (((a.val : ℚ) / Q : ℚ) : AddCircle (1:ℚ))) : ℂ) ∂ρ) = specHat f a

namespace specEmbedding
variable (e : specEmbedding d hd) (ρ : Measure specResidueGroup) (α : Measure (ℕ → Solo))

noncomputable def tone (c : specCode) (x : specGroup d) : ℂ :=
  specMoment (e.full (specArchLaw.prod ρ) α) (c + specRep d x)

variable [IsFiniteMeasure ρ] [IsProbabilityMeasure α]

theorem tone_eval {Q : ℕ} [NeZero Q] {f : ZMod Q → ℝ}
    (hf : specResidueMatch ρ f) (c : specCode) (x : specGroup d)
    (r : ZMod Q) (hx : x + specClass d c = specHarmonic d hd Q r) :
    e.tone ρ α c x = specHat f r := by
  have he : specClass d (c + specRep d x) =
      specClass d ((0:ℤ) • specOne + specRat r.val Q) := by
    rw [map_add,specRep_eq,add_comm,hx,zero_smul,zero_add]
    rfl
  rw [tone,e.whole_moment ρ α _ 0 _ _ (NeZero.pos Q) he, ite_eq_left rfl,hf r]

theorem tone_rat [α.IsAddHaarMeasure] (c : specCode) (x : specGroup d)
    (hx : e.tone ρ α c x ≠ 0) : specRational d (x + specClass d c) := by
  have he := e.whole_moment_ne_zero ρ α (c + specRep d x) hx
  rw [map_add,specRep_eq,add_comm] at he
  exact he

omit [IsFiniteMeasure ρ] [IsProbabilityMeasure α] in
theorem tone_test (c : specCode) :
    e.tone ρ α c = specTest d (e.full (specArchLaw.prod ρ) α) (specCoord c) := by
  funext x
  apply integral_congr_ae
  filter_upwards [e.full_char (specArchLaw.prod ρ) α] with t ht
  exact ht.1 c (specRep d x)

theorem tone_cubic [α.IsAddHaarMeasure] (hs : specStable d) (j : Bool)
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (h : ∀ c, specClass d c ∈ specBase d hd →
      Tendsto (fun k => (d k).coeff (.inl j) c) atTop
        (𝓝 (specMoment (e.reference (specArchLaw.prod ρ) α) c))) (c : specCode) :
    Summable (fun x => ‖e.tone ρ α c x‖^3) := by
  rw [e.tone_test]
  exact spec_cube_of_restriction (summable_of_sum_le
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (e.full_power hs _ α μ hw h _ (specCoord_continuous c) 1 zero_lt_one
      (ae_of_all _ fun _ => (norm_specCoord _ _).le)))

end specEmbedding
end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d}

noncomputable def specTwisted {Q : ℕ} [NeZero Q] (f g h k : ZMod Q → ℝ)
    (T D : ZMod Q) :=
  (∑ r : ZMod Q, ∑ s : ZMod Q,
    ((f (r-6*s) : ℂ) * (g (r+6*s) : ℂ) * (h r : ℂ) * (k s : ℂ)) *
      ZMod.stdAddChar (r*T+s*D)) / (Q : ℂ)^2

noncomputable def specChannel (e : specEmbedding d hd)
    (ρ ξ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    (a b c : specCode) (K : specGroup d → ℂ) (w : specGroup d × specGroup d) : ℂ :=
  e.tone ρ α a w.1 * e.tone ρ α b w.2 * e.tone ξ α c (-(w.1+w.2)) *
    K ((6:ℕ) • (w.1-w.2))

namespace specEmbedding

variable (e : specEmbedding d hd) (ρ ξ : Measure specResidueGroup)
    (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]
    [IsProbabilityMeasure α] {A : specData d}

theorem finite_tone (ha : specRepresents d A) (P : ℕ) {Q : ℕ} [NeZero Q]
    (hP : specPeriod P ∣ Q) (a b c : specCode)
    (f h : ZMod Q → ℝ) (hf : specResidueMatch ρ f) (hh : specResidueMatch ξ h)
    (T D : ZMod Q) (m : ℤ)
    (hT : specClass d (a+b+c) = specHarmonic d hd Q T)
    (hD : specClass d ((6:ℕ) • (b-a)) =
      specClass d (m • specOne) + specHarmonic d hd Q D) :
    (∑ i : ZMod Q, ∑ j : ZMod Q, specChannel e ρ ξ α a b c (A (.inr P))
      (specHarmonic d hd Q i - specClass d a, specHarmonic d hd Q j - specClass d b)) =
      (∫ t : ℝ in (0:ℝ)..1, specArch m t) * specTwisted f f h (specRough P) T D := by
  rw [specTwisted,← spec_twisted_dft]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let p := specHarmonic d hd Q
  let x := p i - specClass d a
  let y := p j - specClass d b
  have h₃ : -(x+y) + specClass d c = p (T-i-j) := by
    rw [map_sub,map_sub,show p T = _ from hT.symm,map_add,map_add]
    unfold x y
    abel
  have h₄ : (6:ℕ) • (x-y) =
      specClass d (m • specOne) + p (D + 6 * (i-j)) := by
    rw [map_add,← add_assoc,show specClass d (m • specOne) + p D = _ from hD.symm,
      map_nsmul,map_sub,show 6 * (i-j) = (6:ℕ) • (i-j) by rw [nsmul_eq_mul,Nat.cast_ofNat],
      map_nsmul,map_sub]
    unfold x y
    abel
  change e.tone ρ α a x * e.tone ρ α b y * e.tone ξ α c (-(x+y)) *
    A (.inr P) ((6:ℕ) • (x-y)) = _
  rw [e.tone_eval ρ α hf a x i (sub_add_cancel _ _),
    e.tone_eval ρ α hf b y j (sub_add_cancel _ _),e.tone_eval ξ α hh c _ _ h₃,h₄]
  rw [ha.gate_rational (hd := hd) P Q hP m _]
  ring

end specEmbedding
end BilateralAnchor

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d}
variable (e : specEmbedding d hd) (ρ ξ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
  [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
  {A : specData d}

theorem specChannel_support (hs : specStable d) (ha : specRepresents d A)
    (P : ℕ) (a b c : specCode) (w : specGroup d × specGroup d)
    (h : specChannel e ρ ξ α a b c (A (.inr P)) w ≠ 0) :
    specRational d (w.1 + specClass d a) ∧ specRational d (w.2 + specClass d b) ∧
    specRational d (specClass d (a+b+c)) ∧ specClass d ((6:ℕ) • (b-a)) ∈ specBase d hd := by
  simp only [specChannel,mul_ne_zero_iff] at h
  have h₁ := e.tone_rat ρ α a w.1 h.1.1.1
  have h₂ := e.tone_rat ρ α b w.2 h.1.1.2
  have h₃ := e.tone_rat ξ α c _ h.1.2
  have h₄ : (6:ℕ) • (w.1-w.2) ∈ specBase d hd := by
    by_contra hc
    exact h.2 (ha.gate_zero hd hs P _ hc)
  refine ⟨h₁,h₂,?_,?_⟩
  · convert (h₁.add hd h₂).add hd h₃ using 1
    rw [map_add,map_add]
    abel
  · have hr := ((h₂.sub hd h₁).nsmul hd 6).mem_base hd
    convert (specBase d hd).add_mem hr h₄ using 1
    rw [map_nsmul,map_sub]
    abel

theorem specChannel_limit (hs : specStable d) (ha : specRepresents d A)
    (P : ℕ) (a b c : specCode)
    (h₁ : Summable fun i => ‖e.tone ρ α a i‖ ^ 3)
    (h₂ : Summable fun i => ‖e.tone ρ α b i‖ ^ 3)
    (h₃ : Summable fun i => ‖e.tone ξ α c i‖ ^ 3)
    (Q : ℕ → ℕ) [∀ n, NeZero (Q n)] (hQ : ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop, q ∣ Q n) :
    Tendsto (fun n => ∑ i : ZMod (Q n), ∑ j : ZMod (Q n),
      specChannel e ρ ξ α a b c (A (.inr P)) (specHarmonic d hd (Q n) i - specClass d a,
        specHarmonic d hd (Q n) j - specClass d b)) atTop
      (𝓝 (specSeries (e.tone ρ α a) (e.tone ρ α b) (e.tone ξ α c) (A (.inr P)))) := by
  refine spec_harmonic_sum hd Q hQ _ _ (specChannel e ρ ξ α a b c (A (.inr P)))
    (spec_summable hs h₁ h₂ h₃ (spec_gate_sum_limits hs hd P (A := A (.inr P))
      (ha (.inr P))).1) ?_
  intro w hw
  have hh := specChannel_support e ρ ξ α hs ha P a b c w hw
  exact ⟨hh.1,hh.2.1⟩

end BilateralAnchor

open Finset Filter Topology MeasureTheory

namespace BilateralAnchor
variable {d : ℕ → specFrame} {hd : specSeq d}

noncomputable def specSample {Q : ℕ} [NeZero Q] (f h : ZMod Q → ℝ) (P : ℕ)
    (B : specResidueGroup → specResidueGroup → ℂ) : ℂ :=
  (∑ r : ZMod Q, ∑ s : ZMod Q,
    ((f (r-6*s) : ℂ) * (f (r+6*s) : ℂ) * (h r : ℂ) * (specRough P s : ℂ)) *
      B (specInteger r.val) (specInteger s.val)) / (Q : ℂ)^2

namespace specEmbedding
variable (e : specEmbedding d hd) (α : Measure (ℕ → Solo)) [IsProbabilityMeasure α]

set_option maxHeartbeats 600000 in
theorem sample_tone {Q : ℕ} [NeZero Q] (P : ℕ) (a b c : specCode)
    (f h : ZMod Q → ℝ) (T D : ZMod Q) (m : ℤ)
    (hT : specClass d (a+b+c) = specHarmonic d hd Q T)
    (hD : specClass d ((6:ℕ) • (b-a)) =
      specClass d (m • specOne) + specHarmonic d hd Q D) :
    specSample f h P (fun r s =>
      e.centerInt α r (a+b+c) * e.stepInt α s ((6:ℕ) • (b-a))) =
      (∫ t : ℝ in (0:ℝ)..1, specArch m t) * specTwisted f f h (specRough P) T D := by
  have hD' : specClass d ((6:ℕ) • (b-a)) =
      specClass d (m • specOne + specRat D.val Q) := by rw [map_add]; exact hD
  rw [specSample,specTwisted,← mul_div_assoc]
  simp only [mul_sum]
  apply congrArg (fun z : ℂ => z / (Q:ℂ)^2)
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [e.centerInt_rat α _ _ T.val Q (NeZero.pos Q) hT,
    e.stepInt_base α _ _ m D.val Q (NeZero.pos Q) hD',
    specInteger_char,specInteger_char,AddChar.map_add_eq_mul]
  ring

variable [α.IsAddHaarMeasure] (ρ ξ : Measure specResidueGroup)
  [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] {A : specData d}

theorem sample_exact (hs : specStable d) (ha : specRepresents d A)
    (P : ℕ) (a b c : specCode) (Q : ℕ → ℕ) [∀ n, NeZero (Q n)]
    (hQ : ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop, q ∣ Q n)
    (f h : ∀ n, ZMod (Q n) → ℝ)
    (hf : ∀ᶠ n in atTop, specResidueMatch ρ (f n))
    (hh : ∀ᶠ n in atTop, specResidueMatch ξ (h n)) :
    ∀ᶠ n in atTop, specSample (f n) (h n) P (fun r s =>
        e.centerInt α r (a+b+c) * e.stepInt α s ((6:ℕ) • (b-a))) =
      ∑ i : ZMod (Q n), ∑ j : ZMod (Q n), specChannel e ρ ξ α a b c (A (.inr P))
        (specHarmonic d hd (Q n) i - specClass d a,
          specHarmonic d hd (Q n) j - specClass d b) := by
  by_cases hx : specRational d (specClass d (a+b+c)) ∧
      specClass d ((6:ℕ) • (b-a)) ∈ specBase d hd
  · obtain ⟨m,hm⟩ := (specBase_iff_rational hd).mp hx.2
    filter_upwards [hx.1.eventually_mem hd Q hQ,hm.eventually_mem hd Q hQ,
      hQ _ (specPeriod_pos P),hf,hh] with n ht hu hp hf' hh'
    obtain ⟨T,hT⟩ := ht
    obtain ⟨D,hD⟩ := hu
    have he := sub_eq_iff_eq_add'.mp hD.symm
    exact (e.sample_tone α P a b c (f n) (h n) T D m hT.symm he).trans
      (e.finite_tone ρ ξ α ha P hp a b c (f n) (h n) hf' hh' T D m hT.symm he).symm
  have hz (w) : specChannel e ρ ξ α a b c (A (.inr P)) w = 0 := by
    by_contra hw
    exact hx (specChannel_support e ρ ξ α hs ha P a b c w hw).2.2
  have he (r s) : e.centerInt α r (a+b+c) * e.stepInt α s ((6:ℕ) • (b-a)) = 0 := by
    by_cases hu : specRational d (specClass d (a+b+c))
    · rw [e.stepInt_off α _ _ (fun hh' => hx ⟨hu,hh'⟩),mul_zero]
    · rw [e.centerInt_off α _ _ hu,zero_mul]
  exact Eventually.of_forall fun n => by simp only [specSample,he,hz,mul_zero,sum_const_zero,zero_div]

end specEmbedding
end BilateralAnchor

open Finset MeasureTheory

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d}

/-- Expand three polynomial tests termwise using absolute summability of the tone series. -/
theorem series_poly (e : specEmbedding d hd) (hs : specStable d)
    (ρ ξ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsProbabilityMeasure α]
    (K : specGroup d → ℂ) (hK : Summable fun x => ‖K x‖)
    (hρ : ∀ a, Summable fun x => ‖e.tone ρ α a x‖ ^ 3)
    (hξ : ∀ a, Summable fun x => ‖e.tone ξ α a x‖ ^ 3)
    (S T U : Finset specCode) (b c f : specCode → ℂ) :
    specSeries (specTest d (e.full (specArchLaw.prod ρ) α) (specPolynomial S b))
      (specTest d (e.full (specArchLaw.prod ρ) α) (specPolynomial T c))
      (specTest d (e.full (specArchLaw.prod ξ) α) (specPolynomial U f)) K =
    ∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ U, (b i * c j * f k) *
      specSeries (e.tone ρ α i) (e.tone ρ α j) (e.tone ξ α k) K := by
  have h := hasSum_sum (s := S) fun i _ =>
    hasSum_sum (s := T) fun j _ =>
      hasSum_sum (s := U) fun k _ =>
        (spec_summable hs (hρ i) (hρ j) (hξ k) hK).hasSum.mul_left (b i * c j * f k)
  refine Eq.trans ?_ h.tsum_eq
  unfold specSeries
  refine tsum_congr fun w => ?_
  rw [spec_poly_expand d _ (e.full_char _ _) S b,
    spec_poly_expand d _ (e.full_char _ _) T c,
    spec_poly_expand d _ (e.full_char _ _) U f]
  simp only [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum T, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  unfold tone
  ring

end BilateralAnchor.specEmbedding
