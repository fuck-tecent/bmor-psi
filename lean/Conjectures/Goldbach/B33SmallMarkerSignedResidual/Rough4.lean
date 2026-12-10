import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough3

section

open Filter ArithmeticFunction Finset
open scoped Classical Topology ArithmeticFunction Moebius
noncomputable section
variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

open B33CopiedB22Aux
namespace B33CopiedB22DoubleMass
theorem harmonic_multiples_le {n g : ℕ} (hg : 0 < g) :
    (∑ a ∈ (Ioc 0 n).filter (fun a => g ∣ a), (1 : ℝ)/(a : ℝ)) ≤ logScale n / (g : ℝ) := by
  rw [rescale_multiples n g hg (fun a => (1 : ℝ)/(a : ℝ))]
  have hgR : (g : ℝ) ≠ 0 := by positivity
  have he : (Ioc 0 (n/g)) = (Icc 1 (n/g)) := by
    ext j
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [he]
  have hsum :
      (∑ j ∈ Icc 1 (n/g), (1 : ℝ)/((g*j : ℕ) : ℝ)) = (g : ℝ)⁻¹ * (harmonic (n/g) : ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log _).trans ?_) (by positivity)
  unfold logScale
  by_cases h : n/g = 0
  · simp only [h,Nat.cast_zero,Real.log_zero,add_zero]
    exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  · exact add_le_add_right (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
      (by exact_mod_cast Nat.div_le_self n g)) _

end B33CopiedB22DoubleMass

namespace B33CopiedB22RoughShortPrefix

noncomputable section

open B33CopiedB22PrimeProduct B33CopiedB22SquarefreeCount B33CopiedB22TiltConvolution
open B33CopiedB22RoughTarget B33CopiedB22DoubleMass

theorem roughMoebius_abs_eq_squarefree {S : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p) {d : ℕ} (hd : 0 < d) :
    |roughMoebius (fun p => p ∉ S) w d| =
      squarefreeWeight (fun p => if p ∉ S then w p else 0) d := by
  rw [roughMoebius,pmul_apply,intCoe_apply,prodPrimeFactors_apply hd.ne',squarefreeWeight,abs_mul]
  have hprod : 0 ≤ ∏ p ∈ d.primeFactors, if p ∉ S then w p else 0 :=
    prod_nonneg (fun p _ => by split_ifs <;> first | exact hw p | exact le_rfl)
  rw [abs_of_nonneg hprod]
  by_cases h : Squarefree d
  · rw [ite_eq_left h,show |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 from
      by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h,one_mul]
  · simp [h,ArithmeticFunction.moebius_eq_zero_of_not_squarefree]

private theorem exp_floor_log {W : ℝ} (hW : 2 ≤ W) :
    2 ≤ ⌊Real.exp W⌋₊ ∧ W/2 ≤ Real.log (⌊Real.exp W⌋₊ : ℕ) := by
  let Z := ⌊Real.exp W⌋₊
  have hX : 3 ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hZ : 2 ≤ Z := Nat.le_floor (show (2 : ℝ) ≤ Real.exp W by linarith)
  have hL := Nat.lt_floor_add_one (Real.exp W)
  change Real.exp W < (Z : ℝ)+1 at hL
  have hhalf : Real.exp W/2 ≤ (Z : ℝ) := by linarith
  have hh := Real.log_le_log (show 0 < Real.exp W/2 by positivity) hhalf
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hh
  have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact ⟨hZ,by linarith⟩

theorem rough_prefix_absolute_bound :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c D : ℕ, ∀ w : ℕ → ℝ,
      (∀ p, 0 ≤ w p) → (∀ p, w p ≤ 1) →
      |∑ d ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) w d/(d : ℝ)| ≤
      C*(1+Real.log (D : ℝ)/W) := by
  obtain ⟨M,hM,hProd⟩ := prime_interval_tilt_product
  refine ⟨2*Real.exp M,by positivity,fun W hW c D w hw hw' => ?_⟩
  let f (p : ℕ) : ℝ := if p ∉ forbiddenPrimes W c then w p else 0
  let Z := ⌊Real.exp W⌋₊
  let Y := max Z D
  let P₀ := (Ioc 0 D).filter Nat.Prime
  let P := (Ioc 0 Y).filter Nat.Prime
  let I := intervalPrimes Z Y
  have hf (p : ℕ) : 0 ≤ f p := by dsimp [f]; split_ifs <;> first | exact hw p | exact le_rfl
  have hf' (p : ℕ) : f p ≤ 1 := by dsimp [f]; split_ifs <;> first | exact hw' p | norm_num
  obtain ⟨hZ,hlog⟩ := exp_floor_log hW
  have hW₀ : 0 < W := by linarith
  have hZlog : 0 < Real.log (Z : ℝ) := (show 0 < W/2 by positivity).trans_le hlog
  have hDlog := Real.log_natCast_nonneg D
  have hYlog := Real.log_natCast_nonneg Y
  have hY : Z ≤ Y := le_max_left _ _
  have hP₀ : P₀ ⊆ P := by
    intro p hp
    obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
    obtain ⟨hp₀,hpD⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp₀,hpD.trans (le_max_right _ _)⟩,hpP⟩
  have hI : I ⊆ P := by
    intro p hp
    change p ∈ (Ioc Z Y).filter Nat.Prime at hp
    obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
    obtain ⟨hp₀,hpY⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hp₀,hpY⟩,hpP⟩
  have hEq : (∏ p ∈ I, (1+f p/(p : ℝ))) = ∏ p ∈ P, (1+f p/(p : ℝ)) := by
    refine prod_subset hI fun p hp hpI => ?_
    obtain ⟨hpM,hpP⟩ := mem_filter.mp hp
    have hpZ : p ≤ Z := by
      by_contra! h
      exact hpI (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp hpM).2⟩,hpP⟩)
    have hforbid : p ∈ forbiddenPrimes W c :=
      mem_union.mpr (Or.inl (B33CopiedMertens.mem_primesUpTo.mpr ⟨hpP,hpZ⟩))
    simp [f,hforbid]
  have hratio : Real.log (Y : ℝ)/Real.log (Z : ℝ) ≤ 2*(1+Real.log (D : ℝ)/W) := by
    rcases le_total D Z with h | h
    · have he : Y=Z := max_eq_left h
      rw [he,div_self hZlog.ne']
      linarith [div_nonneg hDlog hW₀.le]
    · have he : Y=D := max_eq_right h
      rw [he]
      calc
        _ ≤ Real.log (D : ℝ)/(W/2) := div_le_div_of_nonneg_left hDlog (by positivity) hlog
        _ = 2*(Real.log (D : ℝ)/W) := by ring
        _ ≤ _ := by linarith
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, |roughMoebius (fun p => p ∉ forbiddenPrimes W c) w d/(d : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Ioc 0 D, squarefreeWeight f d/(d : ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg _),roughMoebius_abs_eq_squarefree hw (mem_Ioc.mp hd).1]
    _ ≤ ∏ p ∈ P₀, (1+f p/(p : ℝ)) := squarefree_harmonic_euler hf D
    _ ≤ ∏ p ∈ P, (1+f p/(p : ℝ)) := prod_le_prod_of_subset_of_one_le₀ hP₀
      (fun p _ => add_nonneg zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _)))
      (fun p _ _ => le_add_of_nonneg_right (div_nonneg (hf p) (Nat.cast_nonneg _)))
    _ = ∏ p ∈ I, (1+f p/(p : ℝ)) := hEq.symm
    _ ≤ ∏ p ∈ I, (1+1/(p : ℝ)) :=
      prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _)))
        (fun p _ => add_le_add le_rfl (div_le_div_of_nonneg_right (hf' p) (Nat.cast_nonneg _)))
    _ ≤ Real.exp M*(Real.log (Y : ℝ)/Real.log (Z : ℝ)) := by
      simpa only [mul_one,Real.rpow_one] using hProd Z Y hZ hY 1 zero_le_one
    _ ≤ Real.exp M*(2*(1+Real.log (D : ℝ)/W)) := mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
    _ = _ := by ring

end
end B33CopiedB22RoughShortPrefix

namespace B33CopiedB22TiltCorrectionBand

noncomputable section

open B33CopiedB22DoubleMass B33CopiedB22TiltConvolution B33CopiedB22RoughLogBands
open B33CopiedB22SquarefreeCount B33CopiedB22RoughTarget
open B33CopiedB22Aux

theorem correction_bounds {S : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) {d : ℕ} (hd : 0 < d) :
    0 ≤ tiltCorrection (fun p => p ∉ S) w d ∧ tiltCorrection (fun p => p ∉ S) w d ≤ 1 := by
  rw [tiltCorrection,prodPrimeFactors_apply hd.ne']
  have h (p : ℕ) : 0 ≤ (if p ∉ S then 1-w p else 0) ∧ (if p ∉ S then 1-w p else 0) ≤ 1 := by
    by_cases hp : p ∈ S
    · simp [hp]
    · exact ⟨by simp [hp,(hw p).2],by simp [hp,(hw p).1]⟩
  exact ⟨prod_nonneg (fun p _ => (h p).1),
    (prod_le_prod₀ (fun p _ => (h p).1) (fun p _ => (h p).2)).trans_eq prod_const_one⟩

theorem tiltCorrection_harmonic_le {S : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) (J : ℕ) :
    (∑ d ∈ Ioc 0 J, tiltCorrection (fun p => p ∉ S) w d/(d : ℝ)) ≤ logScale J := by
  refine le_trans ?_ (show (∑ d ∈ Ioc 0 J, (1 : ℝ)/(d : ℝ)) ≤ logScale J by
    simpa using harmonic_multiples_le (n := J) (g := 1) (by decide))
  exact sum_le_sum fun d hd => div_le_div_of_nonneg_right
    (correction_bounds hw (mem_Ioc.mp hd).1).2 (Nat.cast_nonneg _)

private theorem tiltCorrection_vanishes_of_forbidden {S : Finset ℕ} {w : ℕ → ℝ}
    {p d : ℕ} (hp : p.Prime) (hpS : p ∈ S) (hpD : p ∣ d) (hd : d ≠ 0) :
    tiltCorrection (fun p => p ∉ S) w d = 0 := by
  rw [tiltCorrection,prodPrimeFactors_apply hd]
  exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hpD,hd⟩) (ite_eq_right (not_not_intro hpS))

theorem tiltCorrection_nonsquarefree_bound (S : Finset ℕ) (Z J : ℕ) (hZ : 0 < Z)
    (hS : ∀ p ≤ Z, p.Prime → p ∈ S)
    {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) :
    (∑ d ∈ (Ioc 0 J).filter (fun d => ¬Squarefree d),
      tiltCorrection (fun p => p ∉ S) w d/(d : ℝ)) ≤ logScale J/(Z : ℝ) := by
  let A := Ioc 0 J
  let P := Ioc Z J
  let h := tiltCorrection (fun p => p ∉ S) w
  have hn (d : ℕ) (hd : d ∈ A) (hsq : ¬Squarefree d) :
      h d/(d : ℝ) ≤ ∑ p ∈ P, if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0 := by
    have hd₀ := (mem_Ioc.mp hd).1
    have hD := (mem_Ioc.mp hd).2
    obtain ⟨p,hp,hdiv⟩ : ∃ p, p.Prime ∧ p*p ∣ d := by
      simpa only [Nat.squarefree_iff_prime_squarefree,not_forall,not_imp,not_not,exists_prop] using hsq
    by_cases hpZ : p ≤ Z
    · have he : h d=0 := tiltCorrection_vanishes_of_forbidden hp (hS p hpZ hp)
        ((dvd_mul_right _ _).trans hdiv) hd₀.ne'
      rw [he,zero_div]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    · have hpD : p ≤ J := (Nat.le_of_dvd hd₀ ((dvd_mul_right _ _).trans hdiv)).trans hD
      have hpP : p ∈ P := mem_Ioc.mpr ⟨not_le.mp hpZ,hpD⟩
      refine (div_le_div_of_nonneg_right (correction_bounds hw hd₀).2 (Nat.cast_nonneg _)).trans ?_
      have hterm : (if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0) = 1/(d : ℝ) := ite_eq_left hdiv
      have hm := single_le_sum (f := fun p : ℕ => if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) hpP
      exact hterm.symm.le.trans hm
  have hE {p : ℕ} (hp : p ∈ P) :
      (∑ d ∈ A, if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0) ≤ logScale J*((p : ℝ)^2)⁻¹ := by
    rw [← sum_filter]
    have hp₀ : 0 < p := (Nat.zero_le _).trans_lt (mem_Ioc.mp hp).1
    simpa only [div_eq_mul_inv,Nat.cast_mul,pow_two] using
      harmonic_multiples_le (n := J) (g := p*p) (Nat.mul_pos hp₀ hp₀)
  have hsq : (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ (Z : ℝ)⁻¹ := by
    by_cases hZJ : Z ≤ J
    · exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hZ.ne' hZJ).trans (sub_le_self _ (by positivity))
    · dsimp [P]
      rw [Ioc_eq_empty_of_le (not_le.mp hZJ).le,sum_empty]
      positivity
  calc
    _ ≤ ∑ d ∈ A, ∑ p ∈ P, if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0 := by
      refine (sum_le_sum fun d hd => hn d (mem_filter.mp hd).1 (mem_filter.mp hd).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
    _ ≤ ∑ p ∈ P, logScale J*((p : ℝ)^2)⁻¹ := by
      rw [sum_comm]
      exact sum_le_sum fun p hp => hE hp
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsq (zero_le_one.trans (one_le_logScale J))

theorem tiltCorrection_log_band {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (Z J : ℕ), 2 ≤ Z → ∀ V : ℝ, Real.log (Z : ℝ) ≤ V →
      V ≤ Real.log (J : ℝ) → ∀ (S : Finset ℕ), (∀ p ≤ Z, p.Prime → p ∈ S) →
      ∀ w : ℕ → ℝ, (∀ p, u ≤ w p ∧ w p ≤ 1) →
      (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
        tiltCorrection (fun p => p ∉ S) w b/(b : ℝ)) ≤
        ((Real.log (J : ℝ)-V)/Real.log 2+2) *
          (C/Real.log (Z : ℝ)*(V/Real.log (Z : ℝ))^(-u)) + logScale J/(Z : ℝ) := by
  obtain ⟨C,hC,hBand⟩ := squarefree_log_band_decay hu hu'
  refine ⟨C,hC,fun Z J hZ V hV hVJ S hS w hw => ?_⟩
  let A := (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ))
  let f (p : ℕ) := if p ∉ S then 1-w p else 0
  let g := tiltCorrection (fun p => p ∉ S) w
  have hw₀ (p : ℕ) : 0 ≤ w p ∧ w p ≤ 1 := ⟨hu.trans (hw p).1,(hw p).2⟩
  have hf (p : ℕ) : 0 ≤ f p := by
    by_cases hp : p ∈ S <;> simp [f,hp,(hw p).2]
  have hf' (p : ℕ) : f p ≤ 1-u := by
    by_cases hp : p ∈ S
    · simpa [f,hp] using sub_nonneg.mpr hu'
    · simp only [f,ite_eq_left hp]
      linarith [(hw p).1]
  let f' (p : ℕ) := if p ≤ Z then 0 else f p
  have hp' (p : ℕ) (hp : p.Prime) : f' p=f p := by
    by_cases h : p ≤ Z
    · simp [f',f,h,hS p h hp]
    · simp [f',h]
  have hfEq (b : ℕ) : squarefreeWeight f' b=squarefreeWeight f b := by
    unfold squarefreeWeight
    split_ifs
    · exact prod_congr rfl fun p hp => hp' p (Nat.prime_of_mem_primeFactors hp)
    · rfl
  have hfac (d : ℕ) (hd : 0 < d) :
      g d = squarefreeWeight f' d + if Squarefree d then 0 else g d := by
    rw [hfEq,squarefreeWeight]
    by_cases hs : Squarefree d
    · rw [ite_eq_left hs,ite_eq_left hs,add_zero]
      exact prodPrimeFactors_apply hd.ne'
    · simp [hs]
  have hpart :
      (∑ b ∈ A, g b/(b : ℝ)) =
        (∑ b ∈ A, squarefreeWeight f' b/(b : ℝ)) +
        (∑ b ∈ A.filter (fun b => ¬Squarefree b), g b/(b : ℝ)) := by
    rw [show (∑ b ∈ A.filter (fun b => ¬Squarefree b), g b/(b : ℝ)) =
        ∑ b ∈ A, if ¬Squarefree b then g b/(b : ℝ) else 0 from sum_filter (fun b : ℕ => ¬Squarefree b) (fun b => g b/(b : ℝ))]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    by_cases h : Squarefree b
    · have heq := hfac b (mem_Ioc.mp (mem_filter.mp hb).1).1
      rw [ite_eq_left h,add_zero] at heq
      rw [ite_eq_right (not_not_intro h),add_zero,heq]
    · have hc : squarefreeWeight f' b = 0 := by simp [squarefreeWeight,h]
      simp [h,hc]
  rw [hpart]
  apply add_le_add
  · exact hBand Z J hZ V hV hVJ f'
      (fun p => by dsimp [f']; split_ifs; exact le_rfl; exact hf p)
      (fun p => by dsimp [f']; split_ifs; linarith; exact hf' p)
      (fun p hp => ite_eq_left hp)
  · refine (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (filter_subset _ _)) (fun d hd _ => ?_)).trans
      (tiltCorrection_nonsquarefree_bound S Z J (by omega) hS hw₀)
    exact div_nonneg (correction_bounds hw₀ (mem_Ioc.mp (mem_filter.mp hd).1).1).1 (Nat.cast_nonneg _)

end
end B33CopiedB22TiltCorrectionBand

namespace B33CopiedB22TiltedPrefix

noncomputable section

open B33CopiedB22RoughTarget B33CopiedB22LongRoughPrefix B33CopiedB22RoughShortPrefix
open B33CopiedB22TiltConvolution B33CopiedB22TiltCorrectionBand
open B33CopiedB22Aux

set_option maxHeartbeats 1800000 in
private theorem floor_quotient_long {J b : ℕ} (hJ : 0 < J) (hb : 0 < b) {X : ℝ}
    (hX : 1 ≤ X) (hl : Real.log (b : ℝ) < Real.log (J : ℝ)-2*X) :
    Real.exp X ≤ ((J/b : ℕ) : ℝ) := by
  have hbr : (0 : ℝ) < b := by positivity
  have hJr : (0 : ℝ) < J := by positivity
  have hlog : 2*X < Real.log ((J : ℝ)/(b : ℝ)) := by
    rw [Real.log_div hJr.ne' hbr.ne']
    linarith
  have hrat : (Real.exp X)^2 < (J : ℝ)/(b : ℝ) := by
    have h := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (div_pos hJr hbr),show 2*X=X+X by ring,Real.exp_add,← pow_two] at h
    exact h
  have hx : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hmod : (((Nat.mod J b) : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt J hb
  have he : (b : ℝ)*((J/b : ℕ) : ℝ)+(((Nat.mod J b) : ℕ) : ℝ) = J := by exact_mod_cast Nat.div_add_mod J b
  have hfloor : (J : ℝ)/(b : ℝ) < ((J/b : ℕ) : ℝ)+1 :=
    (div_lt_iff₀ hbr).mpr (by nlinarith)
  nlinarith [mul_nonneg (show 0 ≤ Real.exp X-2 by linarith) (Real.exp_nonneg X)]

set_option maxHeartbeats 1800000 in
private theorem log_quotient_short {J b : ℕ} (hb : 0 < b) (hbJ : b ≤ J) {L : ℝ}
    (hbL : Real.log (J : ℝ)-L ≤ Real.log (b : ℝ)) :
    Real.log ((J/b : ℕ) : ℝ) ≤ L := by
  have hbr : (0 : ℝ) < b := by positivity
  have hJ : (0 : ℝ) < J := by exact_mod_cast hb.trans_le hbJ
  have hQ : (0 : ℝ) < (J/b : ℕ) := by exact_mod_cast Nat.div_pos hbJ hb
  have hQ' : ((J/b : ℕ) : ℝ) ≤ (J : ℝ)/(b : ℝ) :=
    (le_div_iff₀ hbr).mpr (by exact_mod_cast Nat.div_mul_le_self J b)
  have he := Real.log_le_log hQ hQ'
  rw [Real.log_div hJ.ne' hbr.ne'] at he
  linarith

set_option maxHeartbeats 1800000 in
theorem exp_floor_bounds {W : ℝ} (hW : 2 ≤ W) :
    let Z := ⌊Real.exp W⌋₊
    2 ≤ Z ∧ Real.exp W/2 ≤ (Z : ℝ) ∧ W/2 ≤ Real.log (Z : ℝ) ∧ Real.log (Z : ℝ) ≤ W := by
  intro Z
  have hX : 3 ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hZ : 2 ≤ Z := Nat.le_floor (show (2 : ℝ) ≤ Real.exp W by linarith)
  have hL := Nat.lt_floor_add_one (Real.exp W)
  change Real.exp W < (Z : ℝ)+1 at hL
  have hhalf : Real.exp W/2 ≤ (Z : ℝ) := by linarith
  have hh := Real.log_le_log (show 0 < Real.exp W/2 by positivity) hhalf
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hh
  have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hZ₀ : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hhi := Real.log_le_log hZ₀ (show (Z : ℝ) ≤ Real.exp W from Nat.floor_le (Real.exp_nonneg _))
  rw [Real.log_exp] at hhi
  exact ⟨hZ,hhalf,by linarith,hhi⟩

set_option maxHeartbeats 1800000 in

private theorem floor_exp_dominates_log_power {α : ℝ} (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, L^α ≤ W → L^2 ≤ Real.exp W/2 := by
  have h := ((isLittleO_rpow_exp_atTop (2/α)).comp_tendsto (tendsto_rpow_atTop hα)).bound
    (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with L h hL W hW
  change ‖(L^α)^(2/α)‖ ≤ (1/2 : ℝ)*‖Real.exp (L^α)‖ at h
  rw [← Real.rpow_mul hL.le,show α*(2/α)=2 by field_simp,
    Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.exp_nonneg _)] at h
  exact (by linarith : L^2 ≤ Real.exp (L^α)/2).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hW) (by norm_num))

set_option maxHeartbeats 1800000 in

theorem tilted_rough_prefix_bound {α σ u : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, L^α ≤ W → W ≤ L →
      ∀ c J : ℕ, 0 < c → Real.log (c : ℝ) ≤ L → 0 < J → Real.log (J : ℝ) ≤ L →
      ∀ w : ℕ → ℝ, (∀ p, u ≤ w p ∧ w p ≤ 1) →
      |∑ j ∈ Ioc 0 J, roughMoebius (fun p => p ∉ forbiddenPrimes W c) w j/(j : ℝ)| ≤
        C * L^(2*σ) * (1+Real.log (J : ℝ)/W)^(-u) := by
  obtain ⟨C,hC,hAbs⟩ := rough_prefix_absolute_bound
  obtain ⟨D,hD,hBand⟩ := tiltCorrection_log_band hu hu'
  let T := 2/Real.log 2+2
  let A := 8*D*T
  let K := 25*C+4+3*C*(A+4)
  have hT : 0 < T := by dsimp [T]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hLong := ordinary_rough_long_prefix_log_saving hα hσ (show (0 : ℝ) < 10 by norm_num)
  have hW2 := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hLong,hW2,floor_exp_dominates_log_power hα,eventually_ge_atTop (1 : ℝ)] with
    L hLong hW2 hWlarge hL W hLW hWL c J hc hcL hJ hJL w hw
  let Z := ⌊Real.exp W⌋₊
  let S := forbiddenPrimes W c
  let R := 1+Real.log (J : ℝ)/W
  let G := L^(2*σ)*R^(-u)
  have hW : 2 ≤ W := hW2.trans hLW
  have hW₀ : 0 < W := by linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLσ : 1 ≤ L^σ := Real.one_le_rpow hL hσ.le
  have hLσ₀ : 0 < L^σ := zero_lt_one.trans_le hLσ
  have hG : 0 ≤ G := by dsimp [G,R]; positivity
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (Real.log_natCast_nonneg J) hW₀.le)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRupper : R ≤ 2*L := by
    have h := (div_le_one hW₀).mpr (show (1 : ℝ) ≤ W by linarith)
    have hrat : Real.log (J : ℝ)/W ≤ L :=
      ((div_le_div_of_nonneg_right hJL hW₀.le).trans (by rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right hL₀.le h))
    dsimp [R]; linarith
  have hJlog₀ := Real.log_natCast_nonneg J
  have hRinv : (1 : ℝ)/(2*L) ≤ R^(-u) := by
    calc
      _ ≤ 1/R := one_div_le_one_div_of_le hR₀ hRupper
      _ = R^(-1 : ℝ) := by rw [one_div,Real.rpow_neg_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hWgt : (1 : ℝ) ≤ W := by linarith
  obtain ⟨hZ,hZlarge,hZlog,hZup⟩ := exp_floor_bounds hW
  have hZ2 : L^2 ≤ (Z : ℝ) := (hWlarge W hLW).trans hZlarge
  have hZlog₀ : 0 < Real.log (Z : ℝ) := (show 0 < W/2 by positivity).trans_le hZlog
  have hZp (p : ℕ) (hpZ : p ≤ Z) (hp : p.Prime) : p ∈ S :=
    mem_union.mpr (Or.inl (B33CopiedMertens.mem_primesUpTo.mpr ⟨hp,hpZ⟩))
  have hw₀ (p : ℕ) : 0 ≤ w p := hu.trans (hw p).1
  have hw₁ (p : ℕ) : w p ≤ 1 := (hw p).2
  have hL2 : L^σ ≤ L^(2*σ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hG1 : R^(-u) ≤ G :=
    le_mul_of_one_le_left (Real.rpow_nonneg hR₀.le _) (Real.one_le_rpow hL (by positivity))
  by_cases hJsmall : Real.log (J : ℝ) ≤ 4*W*L^σ
  · have hRa : R ≤ 5*L^σ := by
      have h := (div_le_iff₀ hW₀).mpr (show Real.log (J : ℝ) ≤ (4*L^σ)*W by nlinarith)
      dsimp [R]
      linarith
    have hR2 : R^(1+u) ≤ (25 : ℝ)*L^(2*σ) := by
      calc
        _ ≤ R^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
        _ = R^2 := Real.rpow_two R
        _ ≤ (5*L^σ)^2 := pow_le_pow_left₀ hR₀.le hRa 2
        _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hL₀.le]; ring
    have hR' : R ≤ 25*G := by
      have hh := mul_le_mul_of_nonneg_right hR2 (Real.rpow_nonneg hR₀.le (-u))
      rw [← Real.rpow_add hR₀, show 1+u+-u=1 by ring,Real.rpow_one] at hh
      exact hh.trans_eq (by dsimp [G]; ring)
    refine (hAbs W hW c J w hw₀ hw₁).trans ?_
    change C*R ≤ K*L^(2*σ)*R^(-u)
    rw [mul_assoc K]
    calc
      _ ≤ C*(25*G) := mul_le_mul_of_nonneg_left hR' hC.le
      _ = (25*C)*G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (show 25*C ≤ K by
        have hp : 0 ≤ 3*C*(A+4) := by positivity
        dsimp only [K]
        linarith) hG
  · let V := Real.log (J : ℝ)-2*W*L^σ
    have hJ' := not_le.mp hJsmall
    have hV : Real.log (Z : ℝ) ≤ V := by
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_left hLσ (show (0 : ℝ) ≤ W by positivity)]
    have hVJ : V ≤ Real.log (J : ℝ) := sub_le_self _ (by positivity)
    let h := tiltCorrection (fun p => p ∉ S) w
    let U (b : ℕ) : ℝ := ∑ d ∈ Ioc 0 (J/b),
      roughMoebius (fun p => p ∉ S) (fun _ => 1) d/(d : ℝ)
    let B := (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ))
    have hpos (b : ℕ) (hb : b ∈ Ioc 0 J) : 0 ≤ h b/(b : ℝ) :=
      div_nonneg ((correction_bounds (fun p => ⟨hw₀ p, hw₁ p⟩) (mem_Ioc.mp hb).1).1) (Nat.cast_nonneg _)
    have hnear (b : ℕ) (hb : b ∈ Ioc 0 J) (hb' : V ≤ Real.log (b : ℝ)) : |U b| ≤ 3*C*L^σ := by
      have hu' := log_quotient_short (mem_Ioc.mp hb).1 (mem_Ioc.mp hb).2 hb'
      have H := hAbs W hW c (J/b) (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
      refine H.trans ?_
      have hRat : Real.log ((J/b : ℕ) : ℝ)/W ≤ 2*L^σ := by
        apply (div_le_iff₀ hW₀).mpr
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hRat hC.le]
    have hfar (b : ℕ) (hb : b ∈ Ioc 0 J) (hb' : ¬V ≤ Real.log (b : ℝ)) : |U b| ≤ L^(-10 : ℝ) := by
      have hb₀ := (mem_Ioc.mp hb).1
      have hX : 1 ≤ W*L^σ := one_le_mul_of_one_le_of_one_le hWgt hLσ
      have hbLog : Real.log (b : ℝ) < Real.log (J : ℝ)-2*(W*L^σ) := by
        have ht := not_le.mp hb'
        dsimp [V] at ht
        linarith
      have hQ := floor_quotient_long hJ hb₀ hX hbLog
      exact hLong W hLW hWL c hc hcL (J/b) hQ
    have hMass : (∑ b ∈ Ioc 0 J, h b/(b : ℝ)) ≤ 2*L :=
      (tiltCorrection_harmonic_le (S := S) (fun p => ⟨hw₀ p,hw₁ p⟩) J).trans
        (by unfold logScale; linarith)
    have hNearMass : (∑ b ∈ B, h b/(b : ℝ)) ≤ (A+4)*L^σ*R^(-u) := by
      have hB := hBand Z J hZ V hV hVJ S hZp w hw
      have hWidth : (Real.log (J : ℝ)-V)/Real.log 2 + 2 ≤ T*W*L^σ := by
        have hWσ : 1 ≤ W*L^σ := one_le_mul_of_one_le_of_one_le hWgt hLσ
        calc
          _ = (2/Real.log 2)*(W*L^σ)+2 := by dsimp [V]; ring
          _ ≤ _ := by dsimp [T]; linarith
      have hLogZ' : 1/Real.log (Z : ℝ) ≤ 2/W :=
        (one_div_le_one_div_of_le (by positivity : 0 < W/2) hZlog).trans_eq (by ring)
      have hComp : R/4 ≤ V/Real.log (Z : ℝ) := by
        have hv₀ : 0 ≤ V := hZlog₀.le.trans hV
        have hX : Real.log (J : ℝ)/2 ≤ V := by dsimp [V]; linarith
        have hLX : W ≤ Real.log (J : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hLσ (show (0 : ℝ) ≤ W by positivity)]
        calc
          _ ≤ (Real.log (J : ℝ)/2)/W := by
            change (1+Real.log (J : ℝ)/W)/4 ≤ _
            rw [show (Real.log (J : ℝ)/2)/W = (Real.log (J : ℝ)/W)/2 by ring]
            have hh : 1 ≤ Real.log (J : ℝ)/W := (le_div_iff₀ hW₀).mpr (by simpa using hLX)
            linarith
          _ ≤ V/W := div_le_div_of_nonneg_right hX hW₀.le
          _ ≤ _ := div_le_div_of_nonneg_left hv₀ hZlog₀ hZup
      have hPow : (V/Real.log (Z : ℝ))^(-u) ≤ 4*R^(-u) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < R/4) hComp (by linarith)).trans ?_
        rw [Real.div_rpow hR₀.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),div_inv_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) hu') (by positivity)
      have hTail : logScale J/(Z : ℝ) ≤ 4*L^σ*R^(-u) := by
        calc
          _ ≤ (2*L)/(L^2) := by
            have h0 : logScale J ≤ 2*L := by unfold logScale; linarith
            exact (div_le_div_of_nonneg_right h0 (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hZ2)
          _ = 4*(1/(2*L)) := by field_simp <;> norm_num
          _ ≤ 4*R^(-u) := mul_le_mul_of_nonneg_left hRinv (by norm_num)
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hLσ) (by norm_num)
      calc
        _ ≤ ((Real.log (J : ℝ)-V)/Real.log 2+2) *
            (D/Real.log (Z : ℝ)*(V/Real.log (Z : ℝ))^(-u)) + logScale J/(Z : ℝ) := hB
        _ ≤ (T*W*L^σ)*(D*(2/W)*(4*R^(-u))) + 4*L^σ*R^(-u) := by
          apply add_le_add _ hTail
          rw [div_eq_mul_one_div D]
          have hp : 0 ≤ (V/Real.log (Z : ℝ))^(-u) :=
            Real.rpow_nonneg (div_nonneg (hZlog₀.le.trans hV) hZlog₀.le) _
          exact mul_le_mul hWidth (mul_le_mul (mul_le_mul_of_nonneg_left hLogZ' hD.le)
            hPow hp (by positivity)) (by positivity) (by positivity)
        _ = _ := by dsimp [A]; field_simp; ring
    have hproduct : |∑ j ∈ Ioc 0 J, roughMoebius (fun p => p ∉ S) w j/(j : ℝ)| ≤
        L^(-10 : ℝ)*(∑ b ∈ Ioc 0 J, h b/(b : ℝ)) + (3*C*L^σ)*∑ b ∈ B, h b/(b : ℝ) := by
      rw [tilted_harmonic_sum (fun p => p ∉ S) w J]
      change |∑ b ∈ Ioc 0 J, h b/(b : ℝ)*U b| ≤ _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun b hb => ?_
      rw [abs_mul,abs_of_nonneg (hpos b hb)]
      by_cases h : V ≤ Real.log (b : ℝ)
      · rw [ite_eq_left h]
        have ht := mul_le_mul_of_nonneg_left (hnear b hb h) (hpos b hb)
        have hx := mul_nonneg (hpos b hb) (show 0 ≤ L^(-10 : ℝ) by positivity)
        linear_combination (norm := ring_nf <;> exact le_rfl) ht + hx
      · rw [ite_eq_right h,add_zero]
        convert mul_le_mul_of_nonneg_left (hfar b hb h) (hpos b hb) using 1
        ring
    have hpay : L^(-10 : ℝ)*(2*L) ≤ 4*G := by
      have hh : L^(-10 : ℝ)*L = L^(-9 : ℝ) := by
        calc
          _ = L^(-10 : ℝ)*L^(1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
      calc
        _ = 2*L^(-9 : ℝ) := by rw [show L^(-10 : ℝ)*(2*L) = 2*(L^(-10 : ℝ)*L) by ring,hh]
        _ ≤ 2*L^(-1 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
        _ = 4*(1/(2*L)) := by rw [Real.rpow_neg_one]; field_simp <;> norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (hRinv.trans hG1) (by norm_num)
    have hNu : L^σ*L^σ = L^(2*σ) := by rw [← Real.rpow_add hL₀]; congr 1; ring
    calc
      _ ≤ _ := hproduct
      _ ≤ L^(-10 : ℝ)*(2*L) + (3*C*L^σ)*((A+4)*L^σ*R^(-u)) :=
        (add_le_add) (mul_le_mul_of_nonneg_left hMass (by positivity)) (mul_le_mul_of_nonneg_left hNearMass (by positivity))
      _ ≤ 4*G + (3*C*(A+4))*G := by
        apply add_le_add hpay
        rw [show (3*C*L^σ)*((A+4)*L^σ*R^(-u)) = (3*C*(A+4))*((L^σ*L^σ)*R^(-u)) by ring,hNu]
      _ ≤ _ := by dsimp [K]; nlinarith [mul_nonneg hC.le hG]

end
end B33CopiedB22TiltedPrefix

namespace B33CopiedB22DiagonalSummation

noncomputable section

def logGapBand (D : ℕ) (W : ℝ) (c : ℕ) : ℕ :=
  ⌊(Real.log (D : ℝ)-Real.log (c : ℝ))/W⌋₊

private theorem log_gap_nonneg {c D : ℕ} (hc : 0 < c) (hD : c ≤ D) :
    0 ≤ Real.log (D : ℝ)-Real.log (c : ℝ) :=
  sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hD))

theorem logGapBand_bounds {c D i : ℕ} {W : ℝ} (hc : 0 < c) (hD : c ≤ D)
    (hW : 0 < W) (hi : logGapBand D W c = i) :
    Real.log (D : ℝ)-((i : ℝ)+1)*W < Real.log (c : ℝ) ∧
      Real.log (c : ℝ) ≤ Real.log (D : ℝ)-(i : ℝ)*W := by
  let T := (Real.log (D : ℝ)-Real.log (c : ℝ))/W
  have hT : 0 ≤ T := div_nonneg (log_gap_nonneg hc hD) hW.le
  change ⌊T⌋₊ = i at hi
  have h₀ : (i : ℝ) ≤ T := hi ▸ Nat.floor_le hT
  have h₁ : T < (i : ℝ)+1 := hi ▸ Nat.lt_floor_add_one T
  change _ ≤ (Real.log (D : ℝ)-Real.log (c : ℝ))/W at h₀
  change (Real.log (D : ℝ)-Real.log (c : ℝ))/W < _ at h₁
  have hlow := (div_lt_iff₀ hW).mp h₁
  have hhigh := (le_div_iff₀ hW).mp h₀
  exact ⟨by linarith,by linarith⟩

theorem log_diagonal_sum {u : ℝ} (hu : 1/2 < u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (D : ℕ), 0 < D → ∀ W P E : ℝ, 0 < W → 0 ≤ P → 0 ≤ E →
      ∀ F : ℕ → ℝ, (∀ c, 0 ≤ F c) →
      (∑ c ∈ Ioc 0 D, F c) ≤ P*(Real.log (D : ℝ)/W) →
      (∀ i : ℕ, (∑ c ∈ (Ioc 0 D).filter
          (fun c : ℕ => Real.log (D : ℝ)/2 < Real.log (c : ℝ) ∧ logGapBand D W c=i), F c) ≤ P*E) →
      (∑ c ∈ Ioc 0 D, F c*(1+(Real.log (D : ℝ)-Real.log (c : ℝ))/W)^(-2*u)) ≤ C*P*(1+E) := by
  let A (i : ℕ) := ((i : ℝ)+1)^(-2*u)
  have hA (i : ℕ) : 0 ≤ A i := by dsimp [A]; positivity
  have hAs : Summable A := by
    have h := Real.summable_nat_rpow.mpr (show -2*u < -1 by linarith)
    simpa only [A,Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h)
  let B := ∑' i, A i
  have hB : 0 ≤ B := tsum_nonneg hA
  refine ⟨4+B,by linarith,fun D hD W P E hW hP hE F hF hMass hBand => ?_⟩
  let S : Finset ℕ := Ioc 0 D
  let t := Real.log (D : ℝ)
  let g (c : ℕ) := 1+(t-Real.log (c : ℝ))/W
  let v (c : ℕ) := F c*(g c)^(-2*u)
  let Q := S.filter (fun c : ℕ => t/2 < Real.log (c : ℝ))
  let R := S.filter (fun c : ℕ => ¬t/2 < Real.log (c : ℝ))
  have ht : 0 ≤ t := Real.log_natCast_nonneg D
  have hT : 0 ≤ t/W := div_nonneg ht hW.le
  have hTp : 0 < 1+t/W := by linarith
  have hp (c : ℕ) (hc : c ∈ S) : 1 ≤ g c :=
    le_add_of_nonneg_right (div_nonneg (log_gap_nonneg (mem_Ioc.mp hc).1 (mem_Ioc.mp hc).2) hW.le)
  have hshort : (∑ c ∈ R, v c) ≤ 4*P := by
    have hpoint (c : ℕ) (hc : c ∈ R) : (g c)^(-2*u) ≤ 4/(1+t/W) := by
      have hl := le_of_not_gt (mem_filter.mp hc).2
      have he : (1+t/W)/2 ≤ g c := by
        have hh := div_le_div_of_nonneg_right (show t/2 ≤ t-Real.log (c : ℝ) by linarith) hW.le
        change _ ≤ 1 + (t-Real.log (c : ℝ))/W
        rw [show (t/2)/W = (t/W)/2 by ring] at hh
        linarith
      calc
        _ ≤ ((1+t/W)/2)^(-2*u) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) he (by linarith)
        _ = (2 : ℝ)^(2*u)*(1+t/W)^(-2*u) := by
          rw [Real.div_rpow hTp.le (by norm_num),show (-2*u : ℝ) = -(2*u) by ring,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
        _ ≤ 4*(1+t/W)^(-1 : ℝ) := by
          have hpow : (2 : ℝ)^(2*u) ≤ 4 := by
            refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (show 2*u ≤ 2 by linarith)).trans_eq ?_
            rw [Real.rpow_two]; norm_num
          exact mul_le_mul hpow (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (by positivity) (by norm_num)
        _ = _ := by simp only [Real.rpow_neg_one,div_eq_mul_inv]
    calc
      _ ≤ ∑ c ∈ R, F c*(4/(1+t/W)) := sum_le_sum fun c hc =>
        mul_le_mul_of_nonneg_left (hpoint c hc) (hF c)
      _ = (∑ c ∈ R, F c)*(4/(1+t/W)) := by rw [sum_mul]
      _ ≤ (P*(t/W))*(4/(1+t/W)) := mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => hF c)).trans hMass)
        (by positivity)
      _ ≤ _ := by
        have heq : P*(t/W)*(4/(1+t/W)) = (4*P)*((t/W)/(1+t/W)) := by ring
        rw [heq]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hTp).mpr (by linarith))
  have hlong : (∑ c ∈ Q, v c) ≤ (P*E)*B := by
    let I := Q.image (logGapBand D W)
    rw [← sum_fiberwise_of_maps_to (t := I) (fun c hc => mem_image_of_mem _ hc)]
    calc
      _ ≤ ∑ i ∈ I, (P*E)*A i := by
        refine sum_le_sum fun i _ => ?_
        have hpoint (c : ℕ) (hc : c ∈ Q.filter (fun c => logGapBand D W c=i)) :
            (g c)^(-2*u) ≤ A i := by
          have hi := (mem_filter.mp hc).2
          have hcS := (mem_filter.mp (mem_filter.mp hc).1).1
          have h := (logGapBand_bounds (mem_Ioc.mp hcS).1 (mem_Ioc.mp hcS).2 hW hi).2
          have h' : (i : ℝ) ≤ (t-Real.log (c : ℝ))/W :=
            (le_div_iff₀ hW).mpr (by dsimp only [t]; linarith)
          exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (i : ℝ)+1)
            (by dsimp only [g]; linarith) (by linarith)
        calc
          _ ≤ ∑ c ∈ Q.filter (fun c => logGapBand D W c=i), F c*A i :=
            sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hpoint c hc) (hF c)
          _ = (∑ c ∈ Q.filter (fun c => logGapBand D W c=i), F c)*A i := by rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by simpa only [Q,S,t,filter_filter] using hBand i) (hA i)
      _ = (P*E)*∑ i ∈ I, A i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hAs.sum_le_tsum I (fun i _ => hA i)) (mul_nonneg hP hE)
  change (∑ c ∈ S, v c) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun c : ℕ => t/2 < Real.log (c : ℝ)) v]
  refine (add_le_add hlong hshort).trans ?_
  have hp : 0 ≤ P*B := mul_nonneg hP hB
  have hq : 0 ≤ (4*P)*E := by positivity
  linarith [show (4+B)*P*(1+E)-((P*E)*B+4*P) = P*B+(4*P)*E by ring]

end
end B33CopiedB22DiagonalSummation

namespace B33CopiedB22PositiveDiagonal

noncomputable section

open B33CopiedB22SquarefreeCount B33CopiedB22PositiveTiltBands B33CopiedB22DiagonalSummation

theorem positive_diagonal_log_gap {u v : ℝ} (hu : 1/2 < u) (hu' : u ≤ 1) (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ Z K D : ℕ, 2 ≤ Z → Z ≤ K → K ≤ D →
      Real.log (K : ℝ) ≤ Real.log (D : ℝ)/2 →
      ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
        (∀ p ≤ Z, f p = 0) → (∀ p ≤ K, f p ≤ v) →
      (∑ c ∈ Ioc 0 D, squarefreeWeight f c/(c : ℝ)*
        (1+(Real.log (D : ℝ)-Real.log (c : ℝ))/Real.log (Z : ℝ))^(-2*u)) ≤
          C*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1) := by
  obtain ⟨S,hS,hBand⟩ := mixed_squarefree_bands hv
  obtain ⟨A,hA,hDiagonal⟩ := log_diagonal_sum hu hu'
  let E := 3/Real.log 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨A*S*(1+E),by positivity,?_⟩
  intro Z K D hZ hZK hKD hKl f hf hf₁ hz hvK
  let W := Real.log (Z : ℝ)
  let R := (Real.log (K : ℝ)/W)^(v-1)
  have hW : 0 < W := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hK : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlgK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hD : 0 < D := by omega
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hlgK.le hW.le) _
  refine (hDiagonal D hD W (S*R) E hW (by positivity) hE
    (fun c => squarefreeWeight f c/(c : ℝ)) (fun c => by positivity [weight_nonneg hf c]) ?_ ?_).trans_eq ?_
  · convert (hBand Z K hZ hZK f hf hf₁ hz hvK D hKD).1 using 1
    dsimp only [W,R]
    ring
  · intro i
    let T := (Ioc 0 D).filter (fun c : ℕ =>
      Real.log (D : ℝ)/2 < Real.log (c : ℝ) ∧ logGapBand D W c = i)
    change (∑ c ∈ T, squarefreeWeight f c/(c : ℝ)) ≤ S*R*E
    by_cases ht : T.Nonempty
    · let U := Real.log (D : ℝ)-(i : ℝ)*W
      let V := max (Real.log (K : ℝ)) (U-W)
      let J := ⌊Real.exp U⌋₊
      have hT (c : ℕ) (hc : c ∈ T) : c ≤ J ∧ V ≤ Real.log (c : ℝ) := by
        obtain ⟨hcI,hcH,hcG⟩ := mem_filter.mp hc
        have hcP : (0 : ℝ) < c := by exact_mod_cast (mem_Ioc.mp hcI).1
        obtain ⟨hlo,hhi⟩ := logGapBand_bounds (mem_Ioc.mp hcI).1 (mem_Ioc.mp hcI).2 hW hcG
        have hUp : Real.log (c : ℝ) ≤ U := hhi
        refine ⟨Nat.le_floor ?_, max_le (hKl.trans hcH.le) ?_⟩
        · rw [← Real.exp_log hcP]
          exact Real.exp_le_exp.mpr hUp
        · change Real.log (D : ℝ)-(i : ℝ)*W-W ≤ Real.log (c : ℝ)
          linarith
      obtain ⟨c,hc⟩ := ht
      have hc₀ : 0 < c := (mem_Ioc.mp (mem_filter.mp hc).1).1
      have hc₁ := hT c hc
      have hJ : 0 < J := hc₀.trans_le hc₁.1
      have hKc : K ≤ c := by
        have hl := Real.log_le_log_iff hK (by positivity : (0 : ℝ) < c)
        exact_mod_cast hl.mp ((le_max_left _ _).trans hc₁.2)
      have hVJ : V ≤ Real.log (J : ℝ) :=
        hc₁.2.trans (Real.log_le_log (by positivity) (by exact_mod_cast hc₁.1))
      have hsub : T ⊆ (Ioc 0 J).filter (fun c : ℕ => V ≤ Real.log (c : ℝ)) := by
        intro b hb
        have h := hT b hb
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hb).1).1,h.1⟩,h.2⟩
      have hJU : Real.log (J : ℝ) ≤ U := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < J)
          (show (J : ℝ) ≤ Real.exp U from Nat.floor_le (Real.exp_nonneg _))
        rwa [Real.log_exp] at h
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hW2 : Real.log 2 ≤ W := by
        exact Real.log_le_log (by norm_num) (by exact_mod_cast hZ)
      have hWidth : (Real.log (J : ℝ)-V)/Real.log 2+2 ≤ E*W := by
        have hV' : U-W ≤ V := le_max_right _ _
        have hdiff : Real.log (J : ℝ)-V ≤ W := by linarith
        have h1 : 1 ≤ W/Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hW2)
        have h := div_le_div_of_nonneg_right hdiff hlog2.le
        change _ ≤ 3/Real.log 2*W
        rw [div_mul_eq_mul_div,show (3 : ℝ)*W/Real.log 2 = 3*(W/Real.log 2) by ring]
        linarith
      calc
        _ ≤ ∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)), squarefreeWeight f b/(b : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity [weight_nonneg hf b]
        _ ≤ ((Real.log (J : ℝ)-V)/Real.log 2+2)*(S/W*R) :=
          (hBand Z K hZ hZK f hf hf₁ hz hvK J (hKc.trans hc₁.1)).2 V (le_max_left _ _) hVJ
        _ ≤ (E*W)*(S/W*R) := mul_le_mul_of_nonneg_right hWidth (by positivity)
        _ = _ := by field_simp <;> ring
    · rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
      positivity
  · dsimp only [R]
    ring

end
end B33CopiedB22PositiveDiagonal

namespace B33CopiedB22DiagonalMain

noncomputable section

open B33CopiedB22DiagonalInner B33CopiedB22RoughMoment B33CopiedB22RoughTarget
open B33CopiedB22TiltConvolution B33CopiedB22SquarefreeCount

def diagonalPrefix (Z D c : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ioc 0 (D/c), roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j/(j : ℝ)

private theorem supportWeight_inverse_square_le (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 < w p ∧ w p ≤ 1) :
    supportWeight (fun p => (w p)⁻¹-1) P * (supportWeight w P)^2 ≤ supportWeight w P := by
  unfold supportWeight
  rw [← prod_pow,← prod_mul_distrib]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · exact mul_nonneg (sub_nonneg.mpr ((one_le_inv₀ (hw p hp).1).mpr (hw p hp).2)) (sq_nonneg _)
  · have h := (hw p hp).1
    rw [sub_mul,show (w p)⁻¹*(w p)^2 = w p by field_simp]
    exact sub_le_self _ (by positivity)

theorem original_lcm_main_le_diagonal {Z D : ℕ} (hZ : 0 < Z)
    (f : ℕ → ℝ) (hf : ∀ p, Z < p → 0 < f p ∧ f p ≤ 1) :
    (∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
      (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
        supportWeight (fun p => f p/(p : ℝ)) (Nat.lcm d e).primeFactors) ≤
      ∑ c ∈ roughSquarefrees Z D, (squarefreeWeight f c/(c : ℝ))*(diagonalPrefix Z D c f)^2 := by
  let S := roughSquarefrees Z D
  let P := (Ioc Z D).filter Nat.Prime
  let w (p : ℕ) := f p/(p : ℝ)
  let C (U : Finset ℕ) := ∏ p ∈ U, p
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ Z < p := ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩
  have hw (p : ℕ) (h : p ∈ P) : 0 < w p ∧ w p ≤ 1 := by
    obtain ⟨hprime,hZp⟩ := hp p h
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    exact ⟨div_pos (hf p hZp).1 hp₀,(div_le_one hp₀).mpr ((hf p hZp).2.trans hp₁)⟩
  have hS (d : ℕ) (hd : d ∈ S) :
      (0 < d ∧ d ≤ D) ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, Z < p := by
    have h := mem_filter.mp hd
    exact ⟨mem_Ioc.mp h.1,h.2⟩
  have hdP (d : ℕ) (hd : d ∈ S) : d.primeFactors ⊆ P := by
    intro p hp'
    have h := hS d hd
    have hl := Nat.le_of_dvd h.1.1 (Nat.dvd_of_mem_primeFactors hp')
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.2.2 p hp',hl.trans h.1.2⟩,Nat.prime_of_mem_primeFactors hp'⟩
  have hfac (U : Finset ℕ) (hU : U ⊆ P) : (C U).primeFactors = U :=
    Nat.primeFactors_prod fun p h => (hp p (hU h)).1
  have hpos (U : Finset ℕ) (hU : U ⊆ P) : 0 < C U :=
    prod_pos fun p h => (hp p (hU h)).1.pos
  have hsq (U : Finset ℕ) (hU : U ⊆ P) : Squarefree (C U) := by
    simpa only [hfac U hU] using Nat.squarefree_prod_primeFactors (C U)
  let F (U : Finset ℕ) :=
    ∑ d ∈ S, if U ⊆ d.primeFactors then (ArithmeticFunction.moebius d : ℝ)*supportWeight w d.primeFactors else 0
  let G (U : Finset ℕ) := supportWeight (fun p => (w p)⁻¹-1) U * (F U)^2
  let V := P.powerset.filter (fun U => C U ≤ D)
  have hF (U : Finset ℕ) (hU : U ⊆ P) : F U = harmonicCoefficient Z f (C U)*diagonalPrefix Z D (C U) f := by
    have hiff (d : ℕ) (hd : 0 < d) : U ⊆ d.primeFactors ↔ C U ∣ d := by
      have hh := Nat.prod_primeFactors_dvd_iff hd.ne' (n := C U)
      rw [hfac U hU] at hh
      exact hh.symm
    have hcut : (∑ d ∈ S, if U ⊆ d.primeFactors then
        (ArithmeticFunction.moebius d : ℝ)*supportWeight w d.primeFactors else 0) =
        ∑ d ∈ S.filter (fun d => C U ∣ d), (ArithmeticFunction.moebius d : ℝ)*supportWeight w d.primeFactors := by
      rw [sum_filter]
      refine sum_congr rfl fun d hd => ?_
      simp only [hiff d (hS d hd).1.1]
    exact hcut.trans (diagonal_inner_eq_prefix hZ (hpos U hU) f)
  have hG0 (U : Finset ℕ) (hU : U ∈ P.powerset) (h : U ∉ V) : G U = 0 := by
    have hUD : D < C U := lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨hU,h'⟩))
    have hUp : U ⊆ P := mem_powerset.mp hU
    change supportWeight (fun p => (w p)⁻¹-1) U * (F U)^2 = 0
    rw [hF U hUp]
    have h0 : D/(C U)=0 := Nat.div_eq_of_lt hUD
    simp [diagonalPrefix,h0,Ioc_eq_empty_of_le (le_rfl (a := (0 : ℕ)))]
  have hCW (U : Finset ℕ) (hU : U ⊆ P) :
      supportWeight w U = squarefreeWeight f (C U)/(C U : ℝ) := by
    simp only [squarefreeWeight,hsq U hU,if_true,hfac U hU]
    unfold supportWeight w
    rw [prod_div_distrib,Nat.cast_prod]
  have hCoeff (U : Finset ℕ) (hU : U ⊆ P) :
      harmonicCoefficient Z f (C U) = (ArithmeticFunction.moebius (C U) : ℝ)*supportWeight w U := by
    have hfacU := hfac U hU
    unfold harmonicCoefficient roughMoebius
    rw [pmul_apply,intCoe_apply,prodPrimeFactors_apply (hpos U hU).ne',hfacU]
    have he : (∏ p ∈ U, if Z < p then f p else 0) = ∏ p ∈ U, f p :=
      prod_congr rfl fun p h => ite_eq_left ((hp p (hU h)).2)
    rw [he,supportWeight]
    dsimp only [w]
    rw [prod_div_distrib,Nat.cast_prod,mul_div_assoc]
  have hBound (U : Finset ℕ) (hU : U ∈ V) :
      G U ≤ squarefreeWeight f (C U)/(C U : ℝ)*(diagonalPrefix Z D (C U) f)^2 := by
    have hUp := mem_powerset.mp (mem_filter.mp hU).1
    have hm : |(ArithmeticFunction.moebius (C U) : ℝ)| = 1 := by
      exact_mod_cast abs_moebius_eq_one_of_squarefree (hsq U hUp)
    have hm' : (ArithmeticFunction.moebius (C U) : ℝ)^2=1 := by
      rw [← sq_abs,hm,one_pow]
    change supportWeight (fun p => (w p)⁻¹-1) U * (F U)^2 ≤ _
    rw [hF U hUp,hCoeff U hUp,mul_pow,mul_pow,hm',one_mul,← mul_assoc,← hCW U hUp]
    exact mul_le_mul_of_nonneg_right
      (supportWeight_inverse_square_le U w (fun p hp' => hw p (hUp hp'))) (sq_nonneg _)
  have hMap (U : Finset ℕ) (hU : U ∈ V) : C U ∈ S := by
    have hUp := mem_powerset.mp (mem_filter.mp hU).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos U hUp,(mem_filter.mp hU).2⟩,hsq U hUp,?_⟩
    rw [hfac U hUp]
    exact fun p hp' => (hp p (hUp hp')).2
  have hBack (d : ℕ) (hd : d ∈ S) : d.primeFactors ∈ V :=
    mem_filter.mpr ⟨mem_powerset.mpr (hdP d hd),by
      change C d.primeFactors ≤ D
      dsimp only [C]
      rw [Nat.prod_primeFactors_of_squarefree (hS d hd).2.1]
      exact (hS d hd).1.2⟩
  calc
    _ = ∑ U ∈ P.powerset, G U :=
      lcm_quadratic S P (fun d => (ArithmeticFunction.moebius d : ℝ)) w
        (fun d hd => (hS d hd).1.1) hdP (fun p hp => (hw p hp).1.ne')
    _ = ∑ U ∈ V, G U := (sum_subset (filter_subset _ _) hG0).symm
    _ ≤ ∑ U ∈ V, squarefreeWeight f (C U)/(C U : ℝ)*(diagonalPrefix Z D (C U) f)^2 := sum_le_sum hBound
    _ = _ := by
      refine sum_bij' (fun U _ => C U) (fun d _ => d.primeFactors) hMap hBack ?_ ?_ ?_
      · intro U hU
        exact hfac U (mem_powerset.mp (mem_filter.mp hU).1)
      · intro d hd
        exact Nat.prod_primeFactors_of_squarefree (hS d hd).2.1
      · simp

end
end B33CopiedB22DiagonalMain

namespace B33CopiedB22TiltedMainBound

noncomputable section

open B33CopiedB22DiagonalMain B33CopiedB22DiagonalInner B33CopiedB22PositiveDiagonal
open B33CopiedB22SquarefreeCount B33CopiedB22RoughMoment B33CopiedB22TiltedPrefix

theorem floor_gap_comparison {D c : ℕ} (hc : 0 < c) (hcD : c ≤ D) {W : ℝ}
    (hW : Real.log 2 ≤ W) :
    (1+(Real.log (D : ℝ)-Real.log (c : ℝ))/W)/2 ≤ 1+Real.log ((D/c : ℕ) : ℝ)/W := by
  have hJ : 0 < D/c := Nat.div_pos hcD hc
  have hcp : (0 : ℝ) < c := by exact_mod_cast hc
  have hDp : (0 : ℝ) < D := by exact_mod_cast hc.trans_le hcD
  have hJp : (0 : ℝ) < (D/c : ℕ) := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ (D/c : ℕ) := by exact_mod_cast hJ
  have hW₀ : 0 < W := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hW
  have hmod : (((Nat.mod D c) : ℕ) : ℝ) < c := by exact_mod_cast Nat.mod_lt D hc
  have he : (c : ℝ)*((D/c : ℕ) : ℝ)+(((Nat.mod D c) : ℕ) : ℝ) = D := by exact_mod_cast Nat.div_add_mod D c
  have hr : (D : ℝ)/(c : ℝ) ≤ 2*((D/c : ℕ) : ℝ) := by
    have hh : (D : ℝ)/(c : ℝ) ≤ ((D/c : ℕ) : ℝ)+1 :=
      (div_le_iff₀ hcp).mpr (by nlinarith)
    linarith
  have hLog := Real.log_le_log (div_pos hDp hcp) hr
  rw [Real.log_div hDp.ne' hcp.ne',Real.log_mul (by norm_num) hJp.ne'] at hLog
  have hr' := div_le_div_of_nonneg_right hLog hW₀.le
  rw [add_div] at hr'
  have hr'' : Real.log 2/W ≤ 1 := (div_le_one hW₀).mpr hW
  have hpos : 0 ≤ Real.log ((D/c : ℕ) : ℝ)/W := div_nonneg (Real.log_nonneg hJ1) hW₀.le
  linarith

set_option maxHeartbeats 1600000 in

theorem tilted_lcm_main_bound {α σ u v : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hu : 1/2 < u) (hu' : u ≤ 1) (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ Z K D : ℕ,
      2 ≤ Z → Z ≤ K → K ≤ D →
      L^α ≤ Real.log (Z : ℝ) → Real.log (Z : ℝ) ≤ L → Real.log (D : ℝ) ≤ L →
      Real.log (K : ℝ) ≤ Real.log (D : ℝ)/2 →
      ∀ f : ℕ → ℝ, (∀ p, u ≤ f p ∧ f p ≤ 1) →
      (∀ p, Z < p → p ≤ K → f p ≤ v) →
      (∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
        (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
          supportWeight (fun p => f p/(p : ℝ)) (Nat.lcm d e).primeFactors) ≤
        C*L^(4*σ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1) := by
  obtain ⟨A,hA,hPrefix⟩ := tilted_rough_prefix_bound hα hσ (by linarith : 0 ≤ u) hu'
  obtain ⟨B,hB,hDiag⟩ := positive_diagonal_log_gap hu hu' hv
  refine ⟨(4*A^2)*B,by positivity,?_⟩
  filter_upwards [hPrefix,eventually_gt_atTop (0 : ℝ)] with L hL hL₀ Z K D hZ hZK hKD hWL hLW hDL hKHalf f hf hvK
  let W := Real.log (Z : ℝ)
  let U := roughSquarefrees Z D
  let G (c : ℕ) := 1+(Real.log (D : ℝ)-Real.log (c : ℝ))/W
  let F (p : ℕ) := if Z < p then f p else 0
  let M := (4*A^2)*L^(4*σ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW : Real.log 2 ≤ W := Real.log_le_log (by norm_num) (by exact_mod_cast hZ)
  have hW₀ := hlog2.trans_le hW
  have hF₀ (p : ℕ) : 0 ≤ F p := by
    by_cases h : Z < p
    · change 0 ≤ if Z < p then f p else 0
      rw [ite_eq_left h]
      linarith [(hf p).1]
    · simp [F,h]
  have hF₁ (p : ℕ) : F p ≤ 1 := by
    by_cases h : Z < p <;> simp [F,h,(hf p).2]
  have hFz (p : ℕ) (hp : p ≤ Z) : F p=0 := if_neg (not_lt.mpr hp)
  have hFK (p : ℕ) (hp : p ≤ K) : F p ≤ v := by
    by_cases h : Z < p
    · exact (ite_eq_left h).trans_le (hvK p h hp)
    · exact (ite_eq_right h).trans_le hv
  have hPt (c : ℕ) (hc : c ∈ U) : (diagonalPrefix Z D c f)^2 ≤ M*(G c)^(-2*u) := by
    have hI := mem_Ioc.mp (mem_filter.mp hc).1
    have hc₀ : (0 : ℝ) < c := by exact_mod_cast hI.1
    have hlogc : Real.log (c : ℝ) ≤ L :=
      (Real.log_le_log hc₀ (by exact_mod_cast hI.2)).trans hDL
    have hJpos : 0 < D/c := Nat.div_pos hI.2 hI.1
    have hJp : (0 : ℝ) < (D/c : ℕ) := by exact_mod_cast hJpos
    have hJ := Real.log_le_log hJp
      (show ((D/c : ℕ) : ℝ) ≤ D by exact_mod_cast Nat.div_le_self D c)
    have hP := hL W hWL hLW c (D/c) hI.1 hlogc hJpos (hJ.trans hDL) f hf
    have hG : 0 < G c := by
      dsimp only [G]
      have hD : Real.log (c : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log hc₀ (by exact_mod_cast hI.2)
      exact zero_lt_one.trans_le (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hD) hW₀.le))
    have hR := floor_gap_comparison hI.1 hI.2 hW
    have hRa : (1+Real.log ((D/c : ℕ) : ℝ)/W)^(-u) ≤ 2*(G c)^(-u) := by
      refine (Real.rpow_le_rpow_of_nonpos (div_pos hG (by norm_num : (0 : ℝ) < 2))
        hR (by linarith)).trans ?_
      rw [Real.div_rpow hG.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) hu') (by positivity)
    have hP' : |diagonalPrefix Z D c f| ≤ (2*A)*L^(2*σ)*(G c)^(-u) := by
      exact hP.trans ((mul_le_mul_of_nonneg_left hRa (by positivity)).trans_eq (by ring))
    calc
      _ = |diagonalPrefix Z D c f|^2 := (sq_abs _).symm
      _ ≤ ((2*A)*L^(2*σ)*(G c)^(-u))^2 := pow_le_pow_left₀ (abs_nonneg _) hP' 2
      _ = _ := by
        rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast hL₀.le,← Real.rpow_mul_natCast hG.le]
        push_cast
        rw [show 2*σ*2 = 4*σ by ring,show -u*2 = -2*u by ring]
        dsimp only [M]; ring
  refine (original_lcm_main_le_diagonal (by omega) f (fun p _ => ⟨(by linarith [(hf p).1]),(hf p).2⟩)).trans ?_
  calc
    _ ≤ ∑ c ∈ U, squarefreeWeight F c/(c : ℝ)*(M*(G c)^(-2*u)) := by
      refine sum_le_sum fun c hc => ?_
      have hc' := (mem_filter.mp hc).2
      have hF : squarefreeWeight F c = squarefreeWeight f c := by
        simp only [squarefreeWeight,hc'.1,if_true]
        exact prod_congr rfl fun p hp => ite_eq_left (hc'.2 p hp)
      rw [hF]
      exact mul_le_mul_of_nonneg_left (hPt c hc)
        (div_nonneg (by rw [← hF]; exact weight_nonneg hF₀ c) (Nat.cast_nonneg _))
    _ ≤ M*(∑ c ∈ Ioc 0 D, squarefreeWeight F c/(c : ℝ)*(G c)^(-2*u)) := by
      rw [mul_sum]
      calc
        _ = ∑ c ∈ U, M*(squarefreeWeight F c/(c : ℝ)*(G c)^(-2*u)) :=
          sum_congr rfl fun c _ => by ring
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c hc _ => by
          have hc' := mem_Ioc.mp hc
          have hcp : (0 : ℝ) < c := by exact_mod_cast hc'.1
          have hlog := Real.log_le_log hcp (show (c : ℝ) ≤ D by exact_mod_cast hc'.2)
          have hG : 0 ≤ G c := by
            dsimp only [G]
            exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hlog) hW₀.le)
          exact mul_nonneg (by dsimp only [M]; positivity)
            (mul_nonneg (div_nonneg (weight_nonneg hF₀ c) (Nat.cast_nonneg _)) (Real.rpow_nonneg hG _))
    _ ≤ M*(B*(Real.log (K : ℝ)/W)^(v-1)) := mul_le_mul_of_nonneg_left
      (hDiag Z K D hZ hZK hKD hKHalf F hF₀ hF₁ hFz hFK) (by dsimp only [M]; positivity)
    _ = _ := by dsimp only [W,M]; ring

end
end B33CopiedB22TiltedMainBound

namespace B33CopiedB22TiltedSieveError

noncomputable section

open B33CopiedB22DoubleMass B33CopiedB22RoughMoment
open B33CopiedB22Aux

private def reciprocalMultiple (g d : ℕ) : ℝ := if g ∣ d then 1/(d : ℝ) else 0

private theorem reciprocal_lcm_term (D d e : ℕ) (hd : d ∈ Ioc 0 D) (he : e ∈ Ioc 0 D) :
    (1 : ℝ)/(d.lcm e : ℝ) ≤
      ∑ g ∈ Ioc 0 D, (g : ℝ)*reciprocalMultiple g d*reciprocalMultiple g e := by
  obtain ⟨hd₀,hdD⟩ := mem_Ioc.mp hd
  obtain ⟨he₀,heD⟩ := mem_Ioc.mp he
  have hl := Nat.lcm_pos hd₀ he₀
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hlR : (d.lcm e : ℝ) ≠ 0 := by positivity
  have hn : (d.gcd e : ℝ)*(d.lcm e : ℝ) = (d : ℝ)*(e : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hdiv : (d.gcd e).divisors ⊆ Ioc 0 D := fun g hg =>
    mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hg,
      (Nat.le_of_dvd hd₀ ((Nat.dvd_of_mem_divisors hg).trans (Nat.gcd_dvd_left d e))).trans hdD⟩
  calc
    _ = (d.gcd e : ℝ)/((d : ℝ)*(e : ℝ)) := by field_simp; linarith
    _ = ∑ g ∈ (d.gcd e).divisors, (g.totient : ℝ)/((d : ℝ)*(e : ℝ)) := by
      rw [← sum_div, ← Nat.cast_sum,Nat.sum_totient]
    _ ≤ ∑ g ∈ (d.gcd e).divisors, (g : ℝ)*reciprocalMultiple g d*reciprocalMultiple g e := by
      refine sum_le_sum fun g hg => ?_
      have hgd := (Nat.dvd_of_mem_divisors hg).trans (Nat.gcd_dvd_left d e)
      have hge := (Nat.dvd_of_mem_divisors hg).trans (Nat.gcd_dvd_right d e)
      simp only [reciprocalMultiple,ite_eq_left hgd,ite_eq_left hge]
      rw [show (g : ℝ)*(1/(d : ℝ))*(1/(e : ℝ)) = (g : ℝ)/((d : ℝ)*(e : ℝ)) by ring]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le g) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hdiv (fun g _ _ => by
      unfold reciprocalMultiple
      split_ifs <;> positivity)

theorem reciprocal_lcm_double_sum (D : ℕ) :
    (∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 D, (1 : ℝ)/(d.lcm e : ℝ)) ≤ (logScale D)^3 := by
  let A := Ioc 0 D
  let L := logScale D
  let F := reciprocalMultiple
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logScale D)
  have hF (g d : ℕ) : 0 ≤ F g d := by dsimp [F,reciprocalMultiple]; split_ifs <;> positivity
  have hcol (g : ℕ) (hg : g ∈ A) : (∑ d ∈ A, F g d) ≤ L/(g : ℝ) := by
    change (∑ d ∈ Ioc 0 D, if g ∣ d then 1/(d : ℝ) else 0) ≤ _
    rw [← sum_filter]
    exact harmonic_multiples_le (mem_Ioc.mp hg).1
  calc
    _ ≤ ∑ d ∈ A, ∑ e ∈ A, ∑ g ∈ A, (g : ℝ)*F g d*F g e :=
      sum_le_sum fun d hd => sum_le_sum fun e he => reciprocal_lcm_term D d e hd he
    _ = ∑ g ∈ A, (g : ℝ)*(∑ d ∈ A, F g d)^2 := by
      trans ∑ d ∈ A, ∑ g ∈ A, ∑ e ∈ A, (g : ℝ)*F g d*F g e
      · exact sum_congr rfl fun _ _ => sum_comm
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      calc
        _ = ∑ d ∈ A, ((g : ℝ)*F g d)*(∑ e ∈ A, F g e) := by
          exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
        _ = _ := by rw [← sum_mul,← mul_sum,mul_assoc,← pow_two]
    _ ≤ ∑ g ∈ A, L^2*((1 : ℝ)/(g : ℝ)) := by
      refine sum_le_sum fun g hg => ?_
      have hgR : (g : ℝ) ≠ 0 := by
        have := (mem_Ioc.mp hg).1
        positivity
      calc
        _ ≤ (g : ℝ)*(L/(g : ℝ))^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun d _ => hF g d) (hcol g hg) 2) (Nat.cast_nonneg _)
        _ = _ := by field_simp
    _ ≤ L^2*L := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h := harmonic_multiples_le (n := D) (g := 1) (by decide)
      simpa [A,L] using h
    _ = _ := by dsimp [L]; ring

end
end B33CopiedB22TiltedSieveError

end

end

section

namespace B33AffineNormalizedKernel
open Finset B33ActualAffineWeight B33CRTWeightedSieve B33AffineProgression B33AffineSquare
open scoped Classical
noncomputable section

def density (S : Finset ℕ) (N q : ℕ) : ℝ :=
  ∏ p ∈ S, localMean p (factor (3/4) N q p)

def normalized (S : Finset ℕ) (N q p : ℕ) : ℝ :=
  if p ∈ S then (3/4)/localMean p (factor (3/4) N q p) else 1

theorem mean_pos {p : ℕ} (hp : p.Prime) (N q : ℕ) :
    0 < localMean p (factor (3/4) N q p) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [factor_mean hp]
  split_ifs <;> apply sub_pos.mpr <;> apply (div_lt_one hp0).mpr <;> linarith

theorem mean_eq_bool {p : ℕ} (hp : p.Prime) (N q : ℕ) :
    localMean p (factor (3/4) N q p) =
      B33AffineTiltLocal.meanWeight (p : ℝ) (3/4) (decide (p ∣ N*q)) := by
  rw [factor_mean hp]
  simp [B33AffineTiltLocal.meanWeight]

theorem normalized_bounds (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hlarge : ∀ p ∈ S, 1000 ≤ p) (N q : ℕ) :
    (∀ p, (3/4 : ℝ) ≤ normalized S N q p ∧ normalized S N q p ≤ 1) ∧
      (∀ p ∈ S, normalized S N q p ≤ 751/1000) := by
  have he : normalized S N q =
      B33AffineTiltKernel.kernel S (fun p => decide (p ∣ N*q)) := by
    funext p
    by_cases hp : p ∈ S
    · simp only [normalized,B33AffineTiltKernel.kernel,if_pos hp,
        B33AffineTiltLocal.normalizedKernel,mean_eq_bool (hS p hp)]
    · simp only [normalized,B33AffineTiltKernel.kernel,if_neg hp]
  rw [he]
  exact B33AffineTiltKernel.kernel_bounds S (fun p => decide (p ∣ N*q)) hlarge

theorem progression_main_density (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N q B l : ℕ) (hl : Squarefree l) :
    progressionMain S (3/4) N q B l =
      ((B : ℝ)*density S N q)*
        ∏ p ∈ l.primeFactors, normalized S N q p/(p : ℝ) := by
  have hfilter : S.filter (fun p => p ∣ l) =
      S.filter (fun p => p ∈ l.primeFactors) := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors_of_ne_zero hl.ne_zero]
    constructor
    · rintro ⟨hp,hd⟩
      exact ⟨hp,hS p hp,hd⟩
    · rintro ⟨hp,_,hd⟩
      exact ⟨hp,hd⟩
  have hfilter' : S.filter (fun p => ¬p ∣ l) =
      S.filter (fun p => p ∉ l.primeFactors) := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors_of_ne_zero hl.ne_zero]
    constructor
    · rintro ⟨hp,hd⟩
      exact ⟨hp,fun hh => hd hh.2⟩
    · rintro ⟨hp,hd⟩
      exact ⟨hp,fun hh => hd ⟨hS p hp,hh⟩⟩
  unfold progressionMain forced
  rw [hfilter,hfilter']
  exact B33AffineTiltKernel.squarefree_main_density S (fun _ => (3/4 : ℝ))
    (fun p => localMean p (factor (3/4) N q p))
    (fun p hp => (mean_pos (hS p hp) N q).ne') hl (B : ℝ)

private theorem squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  let P := (Nat.lcm d e).primeFactors
  have hl : Nat.lcm d e ≠ 0 :=
    (Nat.lcm_pos (Nat.pos_of_ne_zero hd.ne_zero) (Nat.pos_of_ne_zero he.ne_zero)).ne'
  have hPd : d.primeFactors ⊆ P := by
    exact Nat.primeFactors_mono (Nat.dvd_lcm_left d e) hl
  have hPe : e.primeFactors ⊆ P := by
    exact Nat.primeFactors_mono (Nat.dvd_lcm_right d e) hl
  have hdvd : Nat.lcm d e ∣ ∏ p ∈ P, p := Nat.lcm_dvd
    (by rw [← Nat.prod_primeFactors_of_squarefree hd]; exact prod_dvd_prod_of_subset _ _ _ hPd)
    (by rw [← Nat.prod_primeFactors_of_squarefree he]; exact prod_dvd_prod_of_subset _ _ _ hPe)
  exact (Nat.lcm d e).squarefree_prod_primeFactors.squarefree_of_dvd hdvd

theorem affine_square_normalized (S D : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N q B k : ℕ) (c : ℕ → ℝ) (hD : ∀ d ∈ D, Squarefree d) :
    |(∑ b ∈ Ioc 0 B, weight S (3/4) N q b*
        (∑ d ∈ D.filter (fun d => d ∣ b), c d)^2)-
      ((B : ℝ)*density S N q)*
        (∑ d ∈ D, ∑ e ∈ D, c d*c e*
          ∏ p ∈ (Nat.lcm d e).primeFactors, normalized S N q p/(p : ℝ))| ≤
      ∑ d ∈ D, ∑ e ∈ D, |c d*c e| *
        progressionError S (3/4) N q B (Nat.lcm d e) k := by
  have hh := affine_cutoff_square_main S D hS (v := (3/4 : ℝ))
    (by norm_num) (by norm_num) N q B k c
    (fun d hd => Nat.pos_of_ne_zero (hD d hd).ne_zero)
  have hmain : (∑ d ∈ D, ∑ e ∈ D, c d*c e*
      progressionMain S (3/4) N q B (Nat.lcm d e)) =
      ((B : ℝ)*density S N q)*(∑ d ∈ D, ∑ e ∈ D, c d*c e*
        ∏ p ∈ (Nat.lcm d e).primeFactors, normalized S N q p/(p : ℝ)) := by
    simp_rw [mul_sum]
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    rw [progression_main_density S hS N q B (Nat.lcm d e)
      (squarefree_lcm (hD d hd) (hD e he))]
    ring
  rw [hmain] at hh
  exact hh

end
end B33AffineNormalizedKernel

end

section

namespace B33PrimeDensity
open Finset B33PrimeMertens
open scoped Classical
noncomputable section

theorem prime_support_log {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ)*Real.log 2 ≤ Real.log n := by
  have htwo : (2 : ℕ)^n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hhR : (2 : ℝ)^n.primeFactors.card ≤ n := by exact_mod_cast htwo
  have hh := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hhR
  simpa only [Real.log_pow] using hh

theorem bad_prime_mass (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 < z)
    (hmin : ∀ p ∈ S, z ≤ (p : ℝ)) :
    (∑ p ∈ S.filter (fun p => p ∣ n), (1 : ℝ)/(p : ℝ)) ≤
      Real.log n/(Real.log 2*z) := by
  let T := S.filter (fun p => p ∣ n)
  have hs : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpS,hpn⟩ := mem_filter.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hn)).mpr ⟨hS p hpS,hpn⟩
  have hcard : (T.card : ℝ) ≤ (n.primeFactors.card : ℝ) := by
    exact_mod_cast card_le_card hs
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  calc
    _ ≤ ∑ _p ∈ T, (1 : ℝ)/z := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hz (hmin p (mem_filter.mp hp).1)
    _ = (T.card : ℝ)/z := by simp [div_eq_mul_inv]
    _ ≤ (n.primeFactors.card : ℝ)/z := div_le_div_of_nonneg_right hcard hz.le
    _ ≤ (Real.log n/Real.log 2)/z :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hlog2).mpr (prime_support_log hn)) hz.le
    _ = _ := by ring

def localDensity (κ : ℝ) (n p : ℕ) : ℝ :=
  1-κ/(p : ℝ)+(if p ∣ n then 1/(p : ℝ) else 0)

theorem localDensity_nonneg {κ : ℝ} (hκ : κ ≤ 2) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0 ≤ localDensity κ n p := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hh : κ/(p : ℝ) ≤ 1 := (div_le_one hp0).mpr (hκ.trans hpR)
  unfold localDensity
  split_ifs <;> linarith [one_div_nonneg.mpr hp0.le]

theorem density_exponential (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {κ : ℝ} (hκ : κ ≤ 2) (n : ℕ) :
    (∏ p ∈ S, localDensity κ n p) ≤
      Real.exp (-κ*(∑ p ∈ S, (1 : ℝ)/(p : ℝ))+
        (∑ p ∈ S.filter (fun p => p ∣ n), (1 : ℝ)/(p : ℝ))) := by
  calc
    _ ≤ ∏ p ∈ S, Real.exp (-κ/(p : ℝ)+(if p ∣ n then 1/(p : ℝ) else 0)) := by
      apply prod_le_prod₀ (fun p hp => localDensity_nonneg hκ (hS p hp) n)
      intro p hp
      have hh := Real.add_one_le_exp (-κ/(p : ℝ)+(if p ∣ n then 1/(p : ℝ) else 0))
      dsimp only [localDensity]
      convert hh using 1 <;> ring
    _ = _ := by
      rw [← Real.exp_sum,sum_add_distrib,sum_filter,mul_sum]
      congr 2
      apply sum_congr rfl
      intro p hp
      ring

theorem band_density_bound : ∃ C : ℝ, 0 < C ∧ ∀ Z K n : ℕ,
    2 ≤ Z → Z ≤ K → ∀ κ : ℝ, 0 ≤ κ → κ ≤ 2 →
    (∑ p ∈ (band Z K).filter (fun p => p ∣ n), (1 : ℝ)/(p : ℝ)) ≤ 1 →
    (∏ p ∈ band Z K, localDensity κ n p) ≤
      C*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(-κ) := by
  obtain ⟨M,hM,hband⟩ := reciprocal_band_error
  refine ⟨Real.exp (2*M+1),Real.exp_pos _,?_⟩
  intro Z K n hZ hZK κ hκ hκ2 hbad
  have hZlog : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hKlog : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hm := (abs_le.mp (hband Z K hZ hZK)).1
  have hpay : -κ*(∑ p ∈ band Z K, (1 : ℝ)/(p : ℝ))+
      (∑ p ∈ (band Z K).filter (fun p => p ∣ n), (1 : ℝ)/(p : ℝ)) ≤
        (2*M+1)+(-κ)*(Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ))) := by
    nlinarith only [mul_le_mul_of_nonneg_left hm hκ,hbad,hκ2,hM]
  calc
    _ ≤ Real.exp (-κ*(∑ p ∈ band Z K, (1 : ℝ)/(p : ℝ))+
        (∑ p ∈ (band Z K).filter (fun p => p ∣ n), (1 : ℝ)/(p : ℝ))) :=
      density_exponential (band Z K) (fun p hp => (mem_filter.mp hp).2) hκ2 n
    _ ≤ Real.exp ((2*M+1)+(-κ)*
        (Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ)))) := Real.exp_le_exp.mpr hpay
    _ = _ := by
      rw [Real.exp_add,Real.rpow_def_of_pos (div_pos hKlog hZlog),
        Real.log_div hKlog.ne' hZlog.ne']
      congr 2
      ring

end
end B33PrimeDensity

end

section

namespace B33DensityScale
open Finset Filter B33PrimeMertens B33PrimeDensity
open scoped Classical
noncomputable section

theorem positive_band_product : ∃ C : ℝ, 0 < C ∧ ∀ Z K : ℕ,
    2 ≤ Z → Z ≤ K → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    (∏ p ∈ band Z K, (1+a/(p : ℝ))) ≤
      C*(Real.log (K : ℝ)/Real.log (Z : ℝ))^a := by
  obtain ⟨M,hM,hband⟩ := reciprocal_band_error
  refine ⟨Real.exp M,Real.exp_pos _,?_⟩
  intro Z K hZ hZK a ha ha1
  have hz : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hk : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hm := (abs_le.mp (hband Z K hZ hZK)).2
  have he : a*(∑ p ∈ band Z K, (1 : ℝ)/(p : ℝ)) ≤
      M+a*(Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ))) := by
    nlinarith only [mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_right ha1 hM.le]
  calc
    _ ≤ ∏ p ∈ band Z K, Real.exp (a/(p : ℝ)) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      simpa only [add_comm] using Real.add_one_le_exp (a/(p : ℝ))
    _ = Real.exp (a*(∑ p ∈ band Z K, (1 : ℝ)/(p : ℝ))) := by
      rw [← Real.exp_sum,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ Real.exp (M+a*(Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ)))) :=
      Real.exp_le_exp.mpr he
    _ = _ := by
      rw [Real.exp_add,Real.rpow_def_of_pos (div_pos hk hz),Real.log_div hk.ne' hz.ne']
      congr 2
      ring

theorem eventual_bad_mass (α C : ℝ) (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∀ Z K n : ℕ,
      2 ≤ Z → 0 < n → L^α/2 ≤ Real.log Z → Real.log n ≤ C*L →
      (∑ p ∈ (band Z K).filter (fun p => p ∣ n), (1 : ℝ)/(p : ℝ)) ≤ 1 := by
  have hsmall := (isLittleO_log_rpow_atTop hα).bound (by norm_num : (0 : ℝ) < 1/4)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [hsmall,eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (C/Real.log 2)]
      with L hs hL hCL
  intro Z K n hZ hn hZlo hnlog
  have hL0 : 0 < L := by linarith
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hsmall' : Real.log L ≤ (1/4 : ℝ)*L^α :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL0 _)] using hs)
  have hZsquare : L^2 ≤ (Z : ℝ) := by
    have he : Real.log (L^2) ≤ Real.log Z := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      nlinarith only [hsmall',hZlo]
    have hh := Real.exp_le_exp.mpr he
    simpa only [Real.exp_log (sq_pos_of_pos hL0),Real.exp_log hZ0] using hh
  have hCbound : C ≤ L*Real.log 2 := (div_le_iff₀ hlog2).mp hCL
  have hnlog' : Real.log n ≤ Real.log 2*(Z : ℝ) := by
    calc
      _ ≤ C*L := hnlog
      _ ≤ (L*Real.log 2)*L := mul_le_mul_of_nonneg_right hCbound hL0.le
      _ = Real.log 2*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZsquare hlog2.le
  have hS (p : ℕ) (hp : p ∈ band Z K) : p.Prime := (mem_filter.mp hp).2
  have hmin (p : ℕ) (hp : p ∈ band Z K) : (Z : ℝ) ≤ p := by
    exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  exact (bad_prime_mass (band Z K) hS hn hZ0 hmin).trans
    ((div_le_one (mul_pos hlog2 hZ0)).mpr hnlog')

end
end B33DensityScale

end

section

namespace B33AffineRoughKernel
open Finset B33PrimeMertens B33AffineNormalizedKernel B33CopiedB22RoughMoment
open scoped Classical
noncomputable section

def kernel (Z K N q p : ℕ) : ℝ :=
  if p.Prime then normalized (band Z K) N q p else 3/4

theorem kernel_bounds {Z K : ℕ} (hZ : 1000 ≤ Z) (N q : ℕ) :
    (∀ p, (3/4 : ℝ) ≤ kernel Z K N q p ∧ kernel Z K N q p ≤ 1) ∧
    (∀ p, Z < p → p ≤ K → kernel Z K N q p ≤ 751/1000) := by
  have hS (p : ℕ) (hp : p ∈ band Z K) : p.Prime := (mem_filter.mp hp).2
  have hlarge (p : ℕ) (hp : p ∈ band Z K) : 1000 ≤ p :=
    hZ.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hb := normalized_bounds (band Z K) hS hlarge N q
  constructor
  · intro p
    by_cases hp : p.Prime
    · simpa only [kernel,if_pos hp] using hb.1 p
    · simp only [kernel,if_neg hp]
      constructor <;> norm_num
  · intro p hpZ hpK
    by_cases hp : p.Prime
    · have hmem : p ∈ band Z K := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpZ,hpK⟩,hp⟩
      simpa only [kernel,if_pos hp] using hb.2 p hmem
    · simp only [kernel,if_neg hp]
      norm_num

theorem prime_product_eq (Z K N q l : ℕ) :
    (∏ p ∈ l.primeFactors, normalized (band Z K) N q p/(p : ℝ)) =
      supportWeight (fun p => kernel Z K N q p/(p : ℝ)) l.primeFactors := by
  unfold supportWeight
  apply prod_congr rfl
  intro p hp
  simp only [kernel,if_pos (Nat.prime_of_mem_primeFactors hp)]

end
end B33AffineRoughKernel

end
