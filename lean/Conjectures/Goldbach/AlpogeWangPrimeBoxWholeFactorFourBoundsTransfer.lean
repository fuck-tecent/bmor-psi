import Mathlib

section


open Finset MeasureTheory AddCircle Set
open scoped BigOperators

private noncomputable def ep (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

private theorem ep_add (x y : ℝ) : ep (x+y) = ep x * ep y := by
  unfold ep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem ep_int (n : ℤ) : ep (n : ℝ) = 1 := by
  unfold ep
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

private theorem ep_re (x : ℝ) : (ep x).re = Real.cos (2*Real.pi*x) := by
  exact Complex.exp_ofReal_mul_I_re _

private theorem window_lower {d H : ℕ} {w α : ℝ} {a : ℤ}
    (hw : 0 < w) (hH : (H : ℝ) ≤ 1/(8*w)+1)
    (ha : |(d : ℝ)*α-(a : ℝ)| ≤ w) :
    (H : ℝ)/2 ≤ ‖∑ j ∈ range H, ep (-((d : ℝ)*(j : ℝ)*α))‖ := by
  have hpoint (j : ℕ) (hj : j ∈ range H) :
      1/2 ≤ (ep (-((d : ℝ)*(j : ℝ)*α))).re := by
    have hj' : (j : ℝ)+1 ≤ H := by exact_mod_cast (show j+1 ≤ H from mem_range.mp hj)
    have hjw : (j : ℝ)*w ≤ 1/8 := by
      have hh : (j : ℝ) ≤ 1/(8*w) := by linarith
      have := (le_div_iff₀ (by positivity : 0 < 8*w)).mp hh
      linarith
    let x := -(j : ℝ)*((d : ℝ)*α-(a : ℝ))
    have hx : |x| ≤ 1/8 := by
      dsimp [x]
      rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg j)]
      exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg j)).trans hjw
    have hh : -((d : ℝ)*(j : ℝ)*α) = x + (((-(j : ℤ)*a : ℤ)) : ℝ) := by
      dsimp [x]; push_cast; ring
    rw [hh,ep_add,ep_int,mul_one,ep_re,← Real.cos_abs,← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left hx (le_of_lt Real.pi_pos),Real.pi_pos]
  calc
    (H : ℝ)/2 = ∑ _j ∈ range H, (1/2 : ℝ) := by simp; ring
    _ ≤ ∑ j ∈ range H, (ep (-((d : ℝ)*(j : ℝ)*α))).re := sum_le_sum hpoint
    _ = (∑ j ∈ range H, ep (-((d : ℝ)*(j : ℝ)*α))).re := by rw [Complex.re_sum]
    _ ≤ _ := Complex.re_le_norm _

private noncomputable def winPoly (a : ℤ →₀ ℂ) (d H : ℕ) : C(UnitAddCircle, ℂ) :=
  ∑ j ∈ range H, ∑ n ∈ a.support, a n • fourier (n-(d : ℤ)*(j : ℤ))

private theorem winCoeff (a : ℤ →₀ ℂ) (d H : ℕ) (s : ℤ) :
    fourierCoeff (winPoly a d H) s = ∑ j ∈ range H, a (s+(d : ℤ)*(j : ℤ)) := by
  classical
  have hsum {ι : Type} (S : Finset ι) (f : ι → C(UnitAddCircle,ℂ)) :
      fourierCoeff (∑ i ∈ S, f i : C(UnitAddCircle,ℂ)) s =
      ∑ i ∈ S, fourierCoeff (f i) s := by
    have hh := congrFun (fourierCoeff.sum (T := 1) S (fun i => ⇑(f i))
      (fun i _ => (f i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) s
    simpa only [ContinuousMap.coe_sum, Finset.sum_apply] using hh
  rw [winPoly, hsum]
  apply sum_congr rfl
  intro j _
  rw [hsum]
  let k := s+(d : ℤ)*(j : ℤ)
  have term (n : ℤ) : fourierCoeff (T := 1) (a n • fourier (n-(d : ℤ)*(j : ℤ)) : C(UnitAddCircle,ℂ)) s =
      if n = k then a n else 0 := by
    change fourierCoeff (T := 1) (fun x => a n * fourier (n-(d : ℤ)*(j : ℤ)) x) s = _
    rw [fourierCoeff.const_mul]
    rw [fourierCoeff_fourier]
    by_cases h : n = k
    · have he : n-(d : ℤ)*j = s := by dsimp [k] at h; omega
      rw [he,ite_eq_left h,Pi.single_eq_same,mul_one]
    · have he : s ≠ n-(d : ℤ)*j := by dsimp [k] at h; omega
      simp [Pi.single_eq_of_ne he,h]
  simp_rw [term]
  change (∑ n ∈ a.support, if n = k then a n else 0) = a k
  by_cases hk : k ∈ a.support
  · simp [hk]
  · have hzero : a k = 0 := by simpa using hk
    simp [hk,hzero]

private theorem winParseval (a : ℤ →₀ ℂ) (d H : ℕ) :
    (∫ x in Ico (0 : ℝ) 1, ‖winPoly a d H (x : UnitAddCircle)‖^2) =
      ∑' s : ℤ, ‖∑ j ∈ range H, a (s+(d : ℤ)*(j : ℤ))‖^2 := by
  let f := winPoly a d H
  let v := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f
  have hh := tsum_sq_fourierCoeff v
  have hcoeff (s : ℤ) : fourierCoeff v s = ∑ j ∈ range H, a (s+(d : ℤ)*(j : ℤ)) := by
    rw [show fourierCoeff v s = fourierCoeff f s from fourierCoeff_toLp f s,winCoeff]
  simp_rw [hcoeff] at hh
  rw [hh,integral_Ico_eq_integral_Ioc]
  calc
    _ = (∫ x : UnitAddCircle, ‖f x‖^2) := by
      simpa using UnitAddCircle.integral_preimage 0 (fun x => ‖f x‖^2)
    _ = (∫ x : UnitAddCircle, ‖f x‖^2 ∂haarAddCircle) := by simp [integral_haarAddCircle]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle f] with x hx
      rw [show v x = f x from hx]

private theorem winEval (a : ℤ →₀ ℂ) (d H : ℕ) (x : ℝ) :
    winPoly a d H (x : UnitAddCircle) =
      (∑ n ∈ a.support, a n*ep ((n : ℝ)*x)) *
        ∑ j ∈ range H, ep (-((d : ℝ)*(j : ℝ)*x)) := by
  classical
  rw [mul_comm,Finset.sum_mul_sum]
  simp only [winPoly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n _
  rw [mul_left_comm,← ep_add,fourier_coe_apply]
  congr 1
  unfold ep
  congr 1
  push_cast
  ring

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxFrequencyTubeEnergy :
by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Fhat := fun (a : ℤ →₀ ℂ) (α : ℝ) => ∑ n ∈ a.support, a n*e ((n : ℝ)*α)
    let tube := fun (d : ℕ) (w : ℝ) =>
      {α ∈ Set.Ico (0 : ℝ) 1 | ∃ j : ℤ, |(d : ℝ)*α-(j : ℝ)| ≤ w}
    ∀ (X d Z : ℕ) (M w : ℝ) (a : ℤ →₀ ℂ),
      2 ≤ X → 0 < d → 0 < Z → 0 ≤ M → 0 < w →
      (d : ℝ)/(X : ℝ) ≤ w → w ≤ 1/2 →
      (∀ H : ℕ, 0 < H → d*H ≤ X →
        (∑' s : ℤ, ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2) ≤
          M*((H : ℝ)+(H : ℝ)^2/(Z : ℝ))) →
      (∫ α in tube d w, ‖Fhat a α‖^2) ≤ 64*M*(w+1/(Z : ℝ)) := by
  classical
  dsimp only
  intro X d Z M w a hX hd hZ hM hw hdx hw' hbound
  let H := ⌊1/(8*w)⌋₊+1
  have hHpos : 0 < H := Nat.succ_pos _
  have hH : (H : ℝ) ≤ 1/(8*w)+1 := by
    dsimp [H]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 1/(8*w) by positivity)]
  have hH' : 1/(8*w) ≤ (H : ℝ) := by
    dsimp [H]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hXr : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hHw : (H : ℝ)*w ≤ 1 := by
    calc
      _ ≤ (1/(8*w)+1)*w := mul_le_mul_of_nonneg_right hH hw.le
      _ = 1/8+w := by field_simp
      _ ≤ _ := by linarith
  have hHX : d*H ≤ X := by
    have h := (div_le_iff₀ hXr).mp hdx
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg H)
    have h'' := mul_le_mul_of_nonneg_right hHw hXr.le
    exact_mod_cast (show (d : ℝ)*H ≤ X by nlinarith)
  let F := fun x : ℝ => ∑ n ∈ a.support, a n*ep ((n : ℝ)*x)
  let G := fun x : ℝ => winPoly a d H (x : UnitAddCircle)
  let S := {x ∈ Set.Ico (0 : ℝ) 1 | ∃ z : ℤ, |(d : ℝ)*x-(z : ℝ)| ≤ w}
  change (∫ x in S, ‖F x‖^2) ≤ _
  have hs : S ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx => hx.1
  have hms : MeasurableSet S := by
    change MeasurableSet (Set.Ico (0 : ℝ) 1 ∩ {x | ∃ z : ℤ, _})
    refine measurableSet_Ico.inter ?_
    simp_rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z => measurableSet_le (by fun_prop) measurable_const
  have hcF : Continuous F := by dsimp [F,ep]; fun_prop
  have hcG : Continuous G := (winPoly a d H).continuous.comp (by fun_prop)
  let u := (H : ℝ)/2
  have hiF : IntegrableOn (fun x => u^2 * ‖F x‖^2) S :=
    ((continuous_const.mul (hcF.norm.pow 2)).integrableOn_Icc).mono_set
      (hs.trans Set.Ico_subset_Icc_self)
  have hiG : IntegrableOn (fun x => ‖G x‖^2) (Set.Ico 0 1) :=
    ((hcG.norm.pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hint : u^2 * (∫ x in S, ‖F x‖^2) ≤ M*((H : ℝ)+(H : ℝ)^2/(Z : ℝ)) := by
    calc
      _ = ∫ x in S, u^2*‖F x‖^2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x in S, ‖G x‖^2 := by
        apply setIntegral_mono_on hiF (hiG.mono_set hs) hms
        intro x hx
        obtain ⟨z,hz⟩ := hx.2
        have h := window_lower (H:=H) hw hH hz
        dsimp only [G]
        rw [winEval,norm_mul,mul_pow]
        dsimp only [F,u]
        rw [mul_comm]
        gcongr
      _ ≤ ∫ x in Set.Ico 0 1, ‖G x‖^2 :=
        setIntegral_mono_set hiG (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx => hs hx)
      _ = _ := winParseval a d H
      _ ≤ _ := hbound H hHpos hHX
  have hu : 0 < u := by dsimp [u]; positivity
  have hrr : 1 ≤ (8*w)*(H : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < 8*w)).mp hH'
    linarith
  apply le_of_mul_le_mul_left (a := u^2) _ (sq_pos_of_pos hu)
  apply hint.trans
  have hA := mul_le_mul_of_nonneg_right hrr (Nat.cast_nonneg H)
  have hB : 0 ≤ (H : ℝ)^2/(Z : ℝ) := by positivity
  have hrw : u^2 * (64*M*(w+1/(Z : ℝ))) =
      M*(16*((H : ℝ)^2*w)+16*((H : ℝ)^2/(Z : ℝ))) := by dsimp [u]; ring
  rw [hrw]
  apply mul_le_mul_of_nonneg_left _ hM
  nlinarith [mul_nonneg (sq_nonneg (H : ℝ)) hw.le]

end

section


-- Character and divisor identities adapted from Conjectures.Goldbach.RamanujanSumBasics.
namespace WaveFourier
open Finset
noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma E_add_nat (x : ℝ) (m : ℕ) : E (x + (m : ℝ)) = E x := by
  rw [E_add, E_nat, mul_one]

lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn

lemma sum_E_range_mul (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
      if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hr : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) = (E ((k : ℝ) / (n : ℝ))) ^ j := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      have h1 : ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = ((j : ℝ) * (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [h1, E_add, ih, pow_succ]
  simp_rw [hr]
  by_cases hdiv : n ∣ k
  · rw [ite_eq_left hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [ite_eq_right hdiv]
    have hne : E ((k : ℝ) / (n : ℝ)) ≠ 1 := fun h => hdiv ((E_div_eq_one_iff k n hn0).mp h)
    have hpow : (E ((k : ℝ) / (n : ℝ))) ^ n = 1 := by
      have h2 : E ((k : ℝ) / (n : ℝ))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
        rw [E_eq]
        push_cast
        ring
      rw [h2, ← Complex.exp_nat_mul]
      have h3 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        calc (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((k : ℂ) / (n : ℂ))) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [mul_div_cancel₀ _ hnC]
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [h3, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul_neg (E ((k : ℝ) / (n : ℝ))) n
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (Ne.symm hne))

lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      change (a,m.div a) = (a,b)
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- Inclusion-exclusion step: the Moebius sum over the divisors of `q` that divide `a`. -/
lemma sum_moebius_indicator (a q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ (q.divisors).filter (fun d => d ∣ a), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = if Nat.Coprime a q then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < Nat.gcd a q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a q) hqpos
  have hdiv : (Nat.gcd a q).divisors = (q.divisors).filter (fun d => d ∣ a) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, -⟩
      have hd' := Nat.dvd_gcd_iff.mp hd
      exact ⟨⟨hd'.2, hq0⟩, hd'.1⟩
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨Nat.dvd_gcd_iff.mpr ⟨hda, hdq⟩, hpos.ne'⟩
  rw [← hdiv, sum_moebius_divisors (Nat.gcd a q) (by omega)]


private lemma orth (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range m, E ((j:ℝ)*(k:ℝ)/m) = if m ∣ k.natAbs then (m:ℂ) else 0 := by
  cases k with
  | ofNat n => simpa using sum_E_range_mul m n hm
  | negSucc n =>
    have hc := congrArg (starRingEnd ℂ) (sum_E_range_mul m (n+1) hm)
    have he (y : ℝ) : starRingEnd ℂ (E y) = E (-y) := by
      unfold E
      rw [← Complex.exp_conj]
      congr 1
      simp [map_ofNat]
    rw [map_sum] at hc
    simp_rw [he] at hc
    have hh (j : ℕ) : (j:ℝ)*(Int.negSucc n:ℝ)/m = -((j:ℝ)*((n+1:ℕ):ℝ)/m) := by
      push_cast
      ring
    simp_rw [hh]
    rw [hc]
    by_cases h : m ∣ n+1 <;> simp [h]

private lemma subgrid (n : ℤ) (q d : ℕ) (hq : 0 < q) (hd : d ∈ q.divisors) :
    ∑ a ∈ (range q).filter (fun a => d ∣ a), E ((a:ℝ)*n/q) =
      if q/d ∣ n.natAbs then ((q/d:ℕ):ℂ) else 0 := by
  have hdq := (Nat.mem_divisors.mp hd).1
  have hdpos := Nat.pos_of_mem_divisors hd
  have hmul : q = d * (q/d) := (Nat.mul_div_cancel' hdq).symm
  have hn : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hdpos
  have hinner : ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a),
      E ((a : ℝ) * (n : ℝ) / (q : ℝ)) =
      ∑ j ∈ Finset.range ((q / d)),
        E ((j : ℝ) * (n : ℝ) / (((q / d) : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun a => (a / d)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have e1 : d * (a / d) = a := Nat.mul_div_cancel' ha.2
      have e2 : d * (q / d) = q := Nat.mul_div_cancel' hdq
      have hlt : d * (a / d) < d * (q / d) := by
        rw [e1, e2]
        exact ha.1
      exact (Nat.mul_lt_mul_left hdpos).mp hlt
    · intro a1 ha1 a2 ha2 h
      have h1 : d ∣ a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 : d ∣ a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have e1 : d * Nat.div a1 d = a1 := Nat.mul_div_cancel' h1
      have e2 : d * Nat.div a2 d = a2 := Nat.mul_div_cancel' h2
      have h' : Nat.div a1 d = Nat.div a2 d := h
      rw [← e1, ← e2, h']
    · intro b hb
      have hb' : b ∈ Finset.range ((q / d)) := Finset.mem_coe.mp hb
      rw [Finset.mem_range] at hb'
      refine ⟨d * b, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d b⟩
        rw [hmul]
        exact (Nat.mul_lt_mul_left hdpos).mpr hb'
      · exact Nat.mul_div_cancel_left b hdpos
    · intro a ha
      have hda : d ∣ a := (Finset.mem_filter.mp ha).2
      have h1 : d * (a / d) = a := Nat.mul_div_cancel' hda
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hnR : (((q / d) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : (q / d) ≠ 0)
      have hmulR : (q : ℝ) = (d : ℝ) * (((q / d) : ℕ) : ℝ) := by exact_mod_cast hmul
      have h1R : (a : ℝ) = (d : ℝ) * (((a / d) : ℕ) : ℝ) := by exact_mod_cast h1.symm
      congr 1
      rw [hmulR, h1R]
      field_simp
  rw [hinner]
  exact orth n _ hn

end WaveFourier

open Finset WaveFourier

private noncomputable def coeff (q : ℕ) (n : ℤ) : ℂ :=
  ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)

private theorem unit_fourier (q : ℕ) (n : ℤ) (hq : 0 < q) :
    (if n.natAbs.Coprime q then (q:ℂ)/q.totient else 0) =
      (∑ b ∈ range q, coeff q (b:ℤ)*E ((b:ℝ)*(n:ℝ)/q))/q.totient := by
  classical
  have hdiv (b : ℕ) : (q.gcd b).divisors = q.divisors.filter (fun d => d ∣ b) := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',(Nat.gcd_pos_of_pos_left b hq).ne']
  have hc (b : ℕ) : coeff q b = ∑ d ∈ q.divisors,
      if d ∣ b then (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ) else 0 := by
    change (∑ d ∈ (q.gcd b).divisors, _) = _
    rw [hdiv, sum_filter]
  let μ (d : ℕ) : ℂ := ArithmeticFunction.moebius d
  let A (b : ℕ) : ℂ := E ((b:ℝ)*n/q)
  have hs : (∑ b ∈ range q, coeff q b * A b) =
      (q:ℂ)*(if n.natAbs.Coprime q then (1:ℂ) else 0) := by
    simp_rw [hc, Finset.sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ d ∈ q.divisors, (d:ℂ)*μ (q/d) *
          (if q/d ∣ n.natAbs then ((q/d:ℕ):ℂ) else 0) := by
        refine sum_congr rfl fun d hd => ?_
        rw [← subgrid n q d hq hd, mul_sum, sum_filter]
        refine sum_congr rfl fun b _ => ?_
        split_ifs <;> simp [μ, A, *]
      _ = ∑ d ∈ q.divisors, (q:ℂ)*(if q/d ∣ n.natAbs then μ (q/d) else 0) := by
        refine sum_congr rfl fun d hd => ?_
        have h : (d:ℂ)*((q/d:ℕ):ℂ) = q := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        split_ifs <;> simp_all [mul_right_comm]
      _ = _ := by
        rw [← mul_sum,Nat.sum_div_divisors q (fun j => if j ∣ n.natAbs then μ j else 0),← sum_filter]
        rw [show (∑ d ∈ q.divisors.filter (fun d => d ∣ n.natAbs), μ d) = _ from
          sum_moebius_indicator n.natAbs q hq]
  change (if n.natAbs.Coprime q then (q:ℂ)/q.totient else 0) =
    (∑ b ∈ range q, coeff q b * A b)/q.totient
  rw [hs]
  split_ifs <;> simp
-- Geometric sum estimate adapted from Conjectures.Goldbach.BinaryShiftThirteen.
private theorem goldbach_geometric_sum_le_inv_twice_round_distance (θ:ℝ) (K:ℕ)
  (hθ:0< |θ-(round θ:ℝ)|):
  ‖∑j∈Finset.range K,Complex.exp (((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)‖ ≤
   1/(2* |θ-(round θ:ℝ)|):=by
 let k:ℤ:=round θ
 let d:ℝ:=θ-(k:ℝ)
 let z:ℂ:=Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)
 have hpos:0< |d| :=hθ
 have habs: |d| ≤1/2:=abs_sub_round θ
 have hphase:z=Complex.exp (Complex.I*((2*Real.pi*d:ℝ):ℂ)):=by
  have hsplit:
    (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)=
     Complex.I*((2*Real.pi*d:ℝ):ℂ)+
      (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
   dsimp [d]
   push_cast
   ring
  dsimp only [z]
  rw [hsplit,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
 have harg: |Real.pi*d| ≤Real.pi/2:=by
  rw [abs_mul,abs_of_pos Real.pi_pos,show Real.pi/2=Real.pi*(1/2) by ring]
  exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
 have hsin:2* |d| ≤ |Real.sin (Real.pi*d)| :=calc
  _=2/Real.pi* |Real.pi*d| :=by
   rw [abs_mul,abs_of_pos Real.pi_pos]
   field_simp [Real.pi_pos.ne']
  _≤_:=Real.mul_abs_le_abs_sin harg
 have hdenom:4* |d| ≤ ‖z-1‖ :=by
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*Real.pi*d)/2=Real.pi*d by ring,
   Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
  linarith only [hsin]
 have hunit: ‖z‖ =1:=Complex.norm_exp_ofReal_mul_I _
 have hprod: ‖∑j∈Finset.range K,z^j‖ * ‖z-1‖ ≤2:=by
  rw [← norm_mul,geom_sum_mul]
  calc
   _≤ ‖z^K‖ + ‖(1:ℂ)‖ :=norm_sub_le _ _
   _=2:=by norm_num [norm_pow,hunit]
 have hscaled: ‖∑j∈Finset.range K,z^j‖ *(4* |d|)≤2:=
  (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
 have hterm (j:ℕ):
   Complex.exp (((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)=z^j:=by
  have he:(((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)=
   (j:ℂ)*((((2*Real.pi*θ:ℝ):ℂ))*Complex.I):=by
   push_cast
   ring
  simpa only [z,he] using Complex.exp_nat_mul
   ((((2*Real.pi*θ:ℝ):ℂ))*Complex.I) j
 simp_rw [hterm]
 change ‖∑j∈Finset.range K,z^j‖ ≤1/(2* |d|)
 apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
 nlinarith only [hscaled]

private noncomputable def ph (x : ℝ) := Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

private theorem geo (x : ℝ) (N : ℕ) (hx : 0 < |x-(round x : ℝ)|) :
    ‖∑ n ∈ Finset.Icc 1 N, ph ((n : ℝ)*x)‖ ≤ 1/(2*|x-(round x : ℝ)|) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  have h (i : ℕ) : ph ((↑(1+i : ℕ) : ℝ)*x) =
      ph x * Complex.exp (((2*Real.pi*(i:ℝ)*x : ℝ) : ℂ)*Complex.I) := by
    unfold ph
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, norm_mul, show ‖ph x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  exact goldbach_geometric_sum_le_inv_twice_round_distance x N hx


private theorem primitive_coeff (r n : ℕ) (hr : 0 < r) :
    coeff r n = ∑ b ∈ range r, (if b.Coprime r then (1:ℂ) else 0)*E ((b:ℝ)*n/r) := by
  classical
  have h1 (b : ℕ) : (if b.Coprime r then (1:ℂ) else 0) =
      ∑ j ∈ r.divisors, if j ∣ b then (ArithmeticFunction.moebius j : ℂ) else 0 := by
    rw [← sum_filter, sum_moebius_indicator b r hr]
  simp_rw [h1, sum_mul]
  rw [sum_comm]
  have h2 (j : ℕ) (hj : j ∈ r.divisors) :
      (∑ b ∈ range r, (if j ∣ b then (ArithmeticFunction.moebius j : ℂ) else 0)*E ((b:ℝ)*n/r)) =
       (if r/j ∣ n then ((r/j : ℕ):ℂ)*(ArithmeticFunction.moebius j : ℂ) else 0) := by
    have hh := subgrid (n:ℤ) r j hr hj
    simp only [Int.natAbs_natCast, Int.cast_natCast] at hh
    calc
      _ = (ArithmeticFunction.moebius j : ℂ)*(∑ b ∈ (range r).filter (fun b => j ∣ b), E ((b:ℝ)*n/r)) := by
        rw [mul_sum,sum_filter]
        apply sum_congr rfl
        intro b _
        split_ifs <;> simp
      _ = _ := by rw [hh]; split_ifs <;> ring
  rw [sum_congr rfl h2]
  have hv := Nat.sum_div_divisors r (fun j => if j ∣ n then (j:ℂ)*(ArithmeticFunction.moebius (r/j):ℂ) else 0)
  unfold coeff
  simp only [Int.natAbs_natCast]
  have he : (r.gcd n).divisors = r.divisors.filter (fun j => j ∣ n) := by
    ext j; simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hr.ne',(Nat.gcd_pos_of_pos_left n hr).ne']
  rw [he,sum_filter]
  rw [← hv]
  apply sum_congr rfl
  intro j hj
  rw [Nat.div_div_self (Nat.mem_divisors.mp hj).1 hr.ne']

private theorem c_bound (r n : ℕ) (hr : 0 < r) : ‖coeff r n‖ ≤ r := by
  rw [primitive_coeff r n hr]
  calc
    _ ≤ ∑ b ∈ range r, ‖(if b.Coprime r then (1:ℂ) else 0)*E ((b:ℝ)*n/r)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ range r, (1:ℝ) := by
      apply sum_le_sum
      intro b _
      split_ifs
      · rw [one_mul, show ‖E _‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
      · simp
    _ = _ := by simp

private noncomputable def amp (q r b : ℕ) : ℂ :=
  (((if b.Coprime r then (ArithmeticFunction.moebius r : ℂ) else 0) -
    (if r=q then coeff q b else 0)) / (r.totient:ℂ))

private theorem amp_bound {q r b : ℕ} (hr : 0 < r) : ‖amp q r b‖ ≤ 2*r := by
  have hm : ‖(ArithmeticFunction.moebius r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=r))
  have ht : 1 ≤ (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  unfold amp
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by linarith)).mpr
  apply (norm_sub_le _ _).trans
  have h1 : ‖(if b.Coprime r then (ArithmeticFunction.moebius r : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp_all
  have h2 : ‖(if r=q then coeff q b else 0)‖ ≤ r := by
    split_ifs with h
    · subst q; exact c_bound r b hr
    · simp
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r),(by exact_mod_cast hr : 1 ≤ (r:ℝ))]

private theorem amp_zero {a : ℤ} {q r b : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.natAbs.Coprime q) (h : ((q*r : ℕ):ℤ) ∣ a*r+(b:ℤ)*q) : amp q r b = 0 := by
  obtain ⟨z,hz⟩ := h
  push_cast at hz
  have hqdiv : (q:ℤ) ∣ a*r := ⟨(r:ℤ)*z-b, by linear_combination hz⟩
  have hrdiv : (r:ℤ) ∣ (b:ℤ)*q := ⟨(q:ℤ)*z-a, by linear_combination hz⟩
  have hc : IsCoprime a (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
  have hqr : q ∣ r := by exact_mod_cast hc.symm.dvd_of_dvd_mul_left hqdiv
  by_cases hb : b.Coprime r
  · have hrq : r ∣ q := by exact_mod_cast hb.isCoprime.symm.dvd_of_dvd_mul_left hrdiv
    obtain rfl := Nat.dvd_antisymm hrq hqr
    unfold amp
    rw [ite_eq_left hb,ite_eq_left rfl]
    simp [coeff,hb.symm.gcd_eq_one]
  · have hne : r ≠ q := by
      intro he
      subst r
      have hh : a+(b:ℤ) = (q:ℤ)*z := by
        apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne')
        linear_combination hz
      apply hb
      obtain ⟨u,v,hu⟩ := hc
      apply Nat.isCoprime_iff_coprime.mp
      refine ⟨-u,v+u*z,?_⟩
      linear_combination hu - u*hh
    simp [amp,hb,hne]

private theorem weight_sum {N : ℕ} (hN : 0 < N) (ρ : ℕ → ℝ) (f : ℕ → ℂ) (B : ℝ)
    (hf : ∀ k : ℕ, ‖∑ n ∈ Icc 1 k, f n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, (ρ n : ℂ)*f n‖ ≤
       (|ρ N|+∑ n ∈ Ico 1 N, |ρ (n+1)-ρ n|)*B := by
  let g := fun n : ℕ => if n=0 then (0:ℂ) else f n
  have h (k : ℕ) : ∑ i ∈ range (k+1), g i = ∑ i ∈ Icc 1 k, f i := by
    rw [sum_range_succ', ← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [g,Nat.add_comm]
  have hh := sum_Ico_by_parts (fun n => (ρ n : ℂ)) g (show 1 < N+1 by omega)
  simp only [smul_eq_mul, Nat.add_sub_cancel,h,g] at hh
  have hleft : (∑ i ∈ Ico 1 (N+1), (ρ i:ℂ)*(if i=0 then 0 else f i)) =
      ∑ i ∈ Icc 1 N, (ρ i:ℂ)*f i := by
    rw [Ico_add_one_right_eq_Icc]; apply sum_congr rfl; intro i hi
    simp [show i ≠ 0 by have := (mem_Icc.mp hi).1; omega]
  rw [hleft] at hh
  simp only [show Icc 1 0 = (∅ : Finset ℕ) by decide,sum_empty,mul_zero,sub_zero] at hh
  rw [hh,add_mul,sum_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf N) (abs_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

private noncomputable def model (R n : ℕ) : ℂ :=
  ∑ r ∈ Icc 1 R, (ArithmeticFunction.moebius r:ℂ)*coeff r n/(r.totient:ℂ)
private noncomputable def unitM (q n : ℕ) : ℂ := if n.Coprime q then (q:ℂ)/q.totient else 0

private theorem model_eq {q R : ℕ} (hq : 0 < q) (hR : q ≤ R) (n : ℕ) :
    model R n-unitM q n =
      ∑ r ∈ Icc 1 R, ∑ b ∈ range r, amp q r b*E ((b:ℝ)*n/r) := by
  classical
  let μ (r : ℕ) : ℂ := ArithmeticFunction.moebius r
  have qmem : q ∈ Icc 1 R := mem_Icc.mpr ⟨hq,hR⟩
  have term (r : ℕ) (hr : r ∈ Icc 1 R) :
      (∑ b ∈ range r, amp q r b*E ((b:ℝ)*n/r)) =
      μ r*coeff r n/(r.totient:ℂ) - (if q=r then unitM q n else 0) := by
    rw [primitive_coeff r n (mem_Icc.mp hr).1, mul_sum, Finset.sum_div]
    by_cases he : r=q
    · subst r
      rw [ite_eq_left rfl]
      have hh := unit_fourier q (n:ℤ) hq
      simp only [Int.natAbs_natCast,Int.cast_natCast] at hh
      change _ = _ - (if n.Coprime q then (q:ℂ)/q.totient else 0)
      rw [hh,Finset.sum_div,← sum_sub_distrib]
      apply sum_congr rfl
      intro b _
      simp only [amp,ite_true]
      split_ifs <;> dsimp only [μ] <;> ring
    · rw [ite_eq_right (Ne.symm he),sub_zero]
      apply sum_congr rfl
      intro b _
      simp only [amp,ite_eq_right he,sub_zero]
      split_ifs <;> dsimp only [μ] <;> ring
  rw [sum_congr rfl term,sum_sub_distrib]
  simp [model,μ,qmem]

private theorem crude_geo (a : ℤ) (q r b N : ℕ) (β : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hne : ¬ ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q)
    (hβ : |β| ≤ 1/(2*(q:ℝ)*r)) :
    ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))‖ ≤ (q:ℝ)*r := by
  let x := (a:ℝ)/q+(b:ℝ)/r+β
  let δ := x-(round x:ℝ)
  let m : ℤ := a*r+b*(q:ℤ)-(↑(q*r):ℤ)*round x
  have hm : m ≠ 0 := fun hh => hne ⟨round x, sub_eq_zero.mp hh⟩
  have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |m| by rcases abs_cases m with h|h <;> omega)
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq
  have rr : 0 < (r:ℝ) := by exact_mod_cast hr
  have em : (m:ℝ) = (q:ℝ)*r*δ-(q:ℝ)*r*β := by dsimp [m,δ,x]; push_cast; field_simp; ring
  have hh := abs_sub (q*(r:ℝ)*δ) (q*(r:ℝ)*β)
  rw [em] at hm1
  simp only [abs_mul,abs_of_pos qr,abs_of_pos rr] at hh
  have hβ' := (le_div_iff₀ (by positivity : 0 < 2*(q:ℝ)*r)).mp hβ
  have gap : 1 ≤ 2*(q:ℝ)*r*|δ| := by nlinarith only [hm1,hh,hβ']
  have hp : 0 < |δ| := by
    by_contra! hf
    rw [le_antisymm hf (abs_nonneg _),mul_zero] at gap
    norm_num at gap
  apply (geo x N hp).trans
  change 1/(2*|δ|) ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith only [gap]

private theorem model_bound (a : ℤ) (q R N : ℕ) (β : ℝ) (ρ : ℕ → ℝ) (hq : 0 < q)
    (hR : q ≤ R) (hN : 0 < N) (ha : a.natAbs.Coprime q)
    (hβ : |β| ≤ 1/(2*(q:ℝ)*R)) :
    ‖∑ n ∈ Icc 1 N, (ρ n:ℂ)*(model R n-unitM q n)*E ((n:ℝ)*((a:ℝ)/q+β))‖ ≤
      (|ρ N|+∑ n ∈ Ico 1 N, |ρ (n+1)-ρ n|)*(2*q*(R:ℝ)^4) := by
  classical
  let B := |ρ N|+∑ n ∈ Ico 1 N, |ρ (n+1)-ρ n|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let T (r b : ℕ) := ∑ n ∈ Icc 1 N, (ρ n:ℂ)*E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))
  have he (n r b : ℕ) : (ρ n:ℂ)*(amp q r b*E ((b:ℝ)*n/r))*E ((n:ℝ)*((a:ℝ)/q+β)) =
      amp q r b*((ρ n:ℂ)*E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))) := by
    rw [show (n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β) = (b:ℝ)*n/r+(n:ℝ)*((a:ℝ)/q+β) by ring,E_add]
    ring
  have ht (r : ℕ) (hr : r ∈ Icc 1 R) (b : ℕ) :
      ‖amp q r b*T r b‖ ≤ 2*R*(B*((q:ℝ)*R)) := by
    obtain ⟨hr0,hrR⟩ := mem_Icc.mp hr
    by_cases h : ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q
    · rw [amp_zero hq hr0 ha h,zero_mul,norm_zero]; positivity
    have hβr : |β| ≤ 1/(2*(q:ℝ)*r) := hβ.trans (by gcongr)
    have hv := weight_sum hN ρ _ ((q:ℝ)*r) (fun k => crude_geo a q r b k β hq hr0 h hβr)
    rw [norm_mul]
    apply (mul_le_mul (amp_bound (q:=q) (b:=b) hr0) hv (norm_nonneg _) (by positivity)).trans
    change 2*(r:ℝ)*(B*((q:ℝ)*r)) ≤ _
    gcongr
  have eq : (∑ n ∈ Icc 1 N, (ρ n:ℂ)*(model R n-unitM q n)*E ((n:ℝ)*((a:ℝ)/q+β))) =
      ∑ r ∈ Icc 1 R, ∑ b ∈ range r, amp q r b*T r b := by
    simp_rw [model_eq hq hR, mul_sum, sum_mul, he]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
    simp only [T,mul_sum]
  rw [eq]
  calc
    _ ≤ ∑ r ∈ Icc 1 R, ∑ b ∈ range r, ‖amp q r b*T r b‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)
    _ ≤ ∑ r ∈ Icc 1 R, ∑ _b ∈ range r, 2*(R:ℝ)*(B*((q:ℝ)*R)) :=
      sum_le_sum fun r hr => sum_le_sum fun b _ => ht r hr b
    _ ≤ ∑ _r ∈ Icc 1 R, (R:ℝ)*(2*R*(B*((q:ℝ)*R))) := by
      apply sum_le_sum
      intro r hr
      simp only [sum_const,card_range,nsmul_eq_mul]
      gcongr
      exact_mod_cast (mem_Icc.mp hr).2
    _ = _ := by simp [B]; ring

open MeasureTheory Filter

private theorem energy_assembly {Q : ℕ} {S : Set ℝ} (F : ℝ → ℂ) (G : ℕ → ℝ → ℂ)
    (tube : ℕ → Set ℝ) (U D : ℝ) (hF : Continuous F) (hG : ∀ d, Continuous (G d))
    (hS : MeasurableSet S) (hSI : S ⊆ Set.Ico 0 1)
    (ht : ∀ d, MeasurableSet (tube d)) (htI : ∀ d, tube d ⊆ Set.Ico 0 1)
    (_hD : 0 ≤ D)
    (hp : ∀ x ∈ S, ∃ d ∈ Icc 1 Q, x ∈ tube d ∧ ‖F x-G d x‖ ≤ D)
    (hE : ∀ d ∈ Icc 1 Q, (∫ x in tube d, ‖G d x‖^2) ≤ U) :
    (∫ x in S, ‖F x‖^2) ≤ 2*(Q:ℝ)*U+2*D^2 := by
  classical
  let A (d : ℕ) := (tube d).indicator fun x => ‖G d x‖^2
  have hAi (d : ℕ) : Integrable (A d) :=
    (integrable_indicator_iff (ht d)).mpr (((hG d).norm.pow 2).integrableOn_Icc.mono_set
      ((htI d).trans Set.Ico_subset_Icc_self))
  have hAn (d : ℕ) (x : ℝ) : 0 ≤ A d x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  let H := fun x => ∑ d ∈ Icc 1 Q, A d x
  have hHi : Integrable H := integrable_finsetSum _ fun d _ => hAi d
  have hHn (x : ℝ) : 0 ≤ H x := sum_nonneg fun d _ => hAn d x
  have hSfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hSI) measure_Ico_lt_top).ne
  have hpt (x : ℝ) (hx : x ∈ S) : ‖F x‖^2 ≤ 2*H x+2*D^2 := by
    obtain ⟨d,hd,hx',hg⟩ := hp x hx
    have hle := single_le_sum (f:=fun j => A j x) (fun j _ => hAn j x) hd
    change A d x ≤ H x at hle
    rw [show A d x = ‖G d x‖^2 from Set.indicator_of_mem hx' _] at hle
    have hn : ‖F x‖ ≤ D+‖G d x‖ := by
      calc
        _ = ‖(F x-G d x)+G d x‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hg _)
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (F x),norm_nonneg (G d x)] : -(D+‖G d x‖) ≤ ‖F x‖) hn,sq_nonneg (D-‖G d x‖)]
  have hH : (∫ x in S, H x) ≤ (Q:ℝ)*U := by
    apply (setIntegral_le_integral hHi (ae_of_all _ hHn)).trans
    change (∫ x, ∑ d ∈ Icc 1 Q, A d x) ≤ _
    rw [integral_finsetSum _ fun d _ => hAi d]
    calc
      _ ≤ ∑ _d ∈ Icc 1 Q, U := by
        apply sum_le_sum
        intro d hd
        simpa only [A, integral_indicator (ht d)] using hE d hd
      _ = _ := by simp
  have hv : volume.real S ≤ 1 := by
    simpa using measureReal_mono (μ:=volume) hSI measure_Ico_lt_top.ne
  calc
    _ ≤ ∫ x in S, (2*H x+2*D^2) :=
      setIntegral_mono_on ((hF.norm.pow 2).integrableOn_Icc.mono_set (hSI.trans Set.Ico_subset_Icc_self))
        ((hHi.const_mul 2).integrableOn.add (integrableOn_const hSfin)) hS hpt
    _ = 2*(∫ x in S, H x)+volume.real S*(2*D^2) := by
      rw [integral_add (hHi.const_mul 2).integrableOn (integrableOn_const hSfin),
        integral_const_mul,setIntegral_const,smul_eq_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg D)]

private theorem log_slack (B : ℕ) : ∀ᶠ X : ℕ in atTop,
    (1+Real.log (2*(X:ℝ)))^B ≤ (3:ℝ)^B*(X:ℝ)^(1/60:ℝ) := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (B:ℝ) (show 0 < (1/60:ℝ) by norm_num)).bound
    (show 0 < (1:ℝ) by norm_num)).filter_mono (show Filter.map (fun n : ℕ => (n:ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh,hl.eventually_ge_atTop 1,eventually_ge_atTop 2] with X hX hlog hX2
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  change 1 ≤ Real.log (X:ℝ) at hlog
  change ‖Real.log (X:ℝ)^(B:ℝ)‖ ≤ 1*‖(X:ℝ)^(1/60:ℝ)‖ at hX
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hX
  apply le_trans _ (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (3:ℝ)^B))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by have : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith [show 2 ≤ (X:ℝ) by exact_mod_cast hX2]); linarith)
  rw [Real.log_mul (by norm_num) hx.ne']
  linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

private theorem pow_budget (x t M C L : ℝ) (R Q : ℕ) (hx : 1 ≤ x) (ht : 1/15 < t)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hL : 0 ≤ L) (hL' : L ≤ C*x^(1/60:ℝ))
    (hR : (R:ℝ) ≤ x^(1/30:ℝ)) (hQ : (Q:ℝ) ≤ x^(1/60:ℝ)) :
    2*(Q:ℝ)*(M*x*L*(x^(-59/60:ℝ)+x^(-t))) +
        2*(M*(2*(Q:ℝ)*(R:ℝ)^4))^2 ≤ (4*M*C+8*M^2+1)*x^(1-1/200:ℝ) := by
  have xp : 0 < x := by linarith
  let P := x^(1/60:ℝ)
  let T := x^(1-1/200:ℝ)
  have hh (s : ℝ) (hs : 1+2/60+s ≤ 1-1/200) : P*x*P*x^s ≤ T := by
    change x^(1/60:ℝ)*x*x^(1/60:ℝ)*x^s ≤ _
    nth_rw 2 [← Real.rpow_one x]
    simp only [← Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hsq : (P*(x^(1/30:ℝ))^4)^2 ≤ T := by
    dsimp [P,T]
    rw [← Real.rpow_mul_natCast xp.le,← Real.rpow_add xp,← Real.rpow_mul_natCast xp.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
  have h1 : 2*(Q:ℝ)*(M*x*L*(x^(-59/60:ℝ)+x^(-t))) ≤ 4*M*C*T := by
    calc
      _ ≤ 2*P*(M*x*(C*P)*(x^(-59/60:ℝ)+x^(-t))) := by gcongr
      _ = (2*M*C)*(P*x*P*x^(-59/60:ℝ))+(2*M*C)*(P*x*P*x^(-t)) := by ring
      _ ≤ (2*M*C)*T+(2*M*C)*T := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hh _ (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_left (hh _ (by linarith)) (by positivity))
      _ = _ := by ring
  have h2 : 2*(M*(2*(Q:ℝ)*(R:ℝ)^4))^2 ≤ 8*M^2*T := by
    calc
      _ ≤ 2*(M*(2*P*(x^(1/30:ℝ))^4))^2 := by gcongr
      _ = 8*M^2*(P*(x^(1/30:ℝ))^4)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  change _ ≤ (4*M*C+8*M^2+1)*T
  linarith


theorem Conjectures.Goldbach.AlpogeWangPrimeBoxLowFareyPowerEnergyBound :
by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    ∀ (t M : ℝ) (B : ℕ), 1/15 < t → t < 1/6 → 0 ≤ M →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in Filter.atTop,
        ∀ (V : ℕ → ℂ) (ρ : ℕ → ℝ) (a : ℝ → ℤ) (q : ℝ → ℕ),
          2 ≤ X → Measurable a → Measurable q →
          (∀ α ∈ Set.Ico (0 : ℝ) 1, 0 < q α ∧ (q α : ℝ) ≤ Real.sqrt (X : ℝ) ∧
            (a α).natAbs.Coprime (q α) ∧
            |α-(a α : ℝ)/(q α : ℝ)| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
          |ρ (2*X)| + (∑ n ∈ Finset.Ico 1 (2*X), |ρ (n+1)-ρ n|) ≤ M →
          let R : ℕ := ⌊(X : ℝ)^(1/30 : ℝ)⌋₊
          let Q : ℕ := ⌊(X : ℝ)^(1/60 : ℝ)⌋₊
          let w := (X : ℝ)^(-59/60 : ℝ)
          let LB := 1+Real.log (2*(X : ℝ))
          let F := fun α : ℝ => ∑ n ∈ Finset.Icc 1 (2*X),
            (V n-(ρ n : ℂ)*g R n)*e ((n : ℝ)*α)
          let G := fun (d : ℕ) (α : ℝ) => ∑ n ∈ Finset.Icc 1 (2*X),
            (V n-(ρ n : ℂ)*u d n)*e ((n : ℝ)*α)
          let low := {α ∈ Set.Ico (0 : ℝ) 1 |
            (q α : ℝ)*(1+(X : ℝ)*|α-(a α : ℝ)/(q α : ℝ)|) < (X : ℝ)^(1/60 : ℝ)}
          (∀ d ∈ Finset.Icc 1 Q,
            (∫ α in {x ∈ Set.Ico (0 : ℝ) 1 |
              ∃ z : ℤ, |(d : ℝ)*x-(z : ℝ)| ≤ w}, ‖G d α‖^2) ≤
              M*(X : ℝ)*LB^B*(w+(X : ℝ)^(-t))) →
          (∫ α in low, ‖F α‖^2) ≤ K*(X : ℝ)^(1-1/200 : ℝ) := by
  classical
  dsimp only
  intro t M B ht _ hM
  let C := (3:ℝ)^B
  refine ⟨4*M*C+8*M^2+1,by dsimp [C]; positivity,?_⟩
  have hh := (tendsto_rpow_atTop (show (0:ℝ) < 57/60 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_slack B,hh.eventually_ge_atTop 2] with X hlog hxLarge
  intro V ρ a q hX ha hq happrox hb
  let x := (X:ℝ)
  let P := x^(1/60:ℝ)
  let R := ⌊x^(1/30:ℝ)⌋₊
  let Q := ⌊P⌋₊
  let w := x^(-59/60:ℝ)
  let L := (1+Real.log (2*x))^B
  let F := fun α : ℝ => ∑ n ∈ Icc 1 (2*X), (V n-(ρ n:ℂ)*model R n)*E ((n:ℝ)*α)
  let G := fun (d:ℕ) (α:ℝ) => ∑ n ∈ Icc 1 (2*X), (V n-(ρ n:ℂ)*unitM d n)*E ((n:ℝ)*α)
  let tube := fun (d : ℕ) => {α ∈ Set.Ico (0:ℝ) 1 | ∃ z : ℤ, |(d:ℝ)*α-(z:ℝ)| ≤ w}
  let low := {α ∈ Set.Ico (0:ℝ) 1 | (q α:ℝ)*(1+x*|α-(a α:ℝ)/(q α:ℝ)|)<P}
  change (∀ d ∈ Icc 1 Q, (∫ α in tube d, ‖G d α‖^2) ≤ M*x*L*(w+x^(-t))) →
    (∫ α in low, ‖F α‖^2) ≤ _
  intro henergy
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have xp : 0 < x := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos xp _
  have hQr : (Q:ℝ) ≤ P := Nat.floor_le hP.le
  have hRr : (R:ℝ) ≤ x^(1/30:ℝ) := Nat.floor_le (by positivity)
  have hQR : Q ≤ R := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/60 ≤ 1/30))
  have hw : w = P/x := by
    dsimp [w,P]; rw [← Real.rpow_sub_one xp.ne']; norm_num
  have hscale : 2*(R:ℝ)*w ≤ 1 := by
    have he : x^(1/30:ℝ)*w = x^(-(57/60):ℝ) := by
      dsimp [w]; rw [← Real.rpow_add xp]; norm_num
    change 2 ≤ x^(57/60:ℝ) at hxLarge
    calc
      _ ≤ 2*(x^(1/30:ℝ)*w) := by rw [← mul_assoc]; gcongr
      _ = 2/(x^(57/60:ℝ)) := by rw [he,Real.rpow_neg xp.le]; rfl
      _ ≤ _ := (div_le_one (by positivity)).mpr hxLarge
  have hms : MeasurableSet low := by
    change MeasurableSet (Set.Ico (0:ℝ) 1 ∩ {α : ℝ | (q α:ℝ)*(1+x*|α-(a α:ℝ)/(q α:ℝ)|)<P})
    apply measurableSet_Ico.inter
    apply measurableSet_lt _ measurable_const
    fun_prop
  have hmt (d : ℕ) : MeasurableSet (tube d) := by
    change MeasurableSet (Set.Ico (0:ℝ) 1 ∩ {α : ℝ | ∃ z : ℤ, |(d:ℝ)*α-(z:ℝ)| ≤ w})
    refine measurableSet_Ico.inter ?_
    simp_rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z => measurableSet_le (by fun_prop) measurable_const
  have hL : 0 ≤ L := by
    dsimp [L]
    have : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
    positivity
  apply (energy_assembly F G tube (M*x*L*(w+x^(-t))) (M*(2*(Q:ℝ)*(R:ℝ)^4))
    (by dsimp [F,E]; fun_prop) (fun d => by dsimp [G,E]; fun_prop) hms (fun _ h => h.1)
    hmt (fun _ _ h => h.1) (by positivity) _ henergy).trans
  · exact pow_budget x t M C L R Q hx ht hM (by dsimp [C]; positivity) hL hlog hRr hQr
  · intro α hα
    obtain ⟨hd,_,hac,_⟩ := happrox α hα.1
    let d := q α
    let β := α-(a α:ℝ)/(d:ℝ)
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hlow : (d:ℝ)*(1+x*|β|)<P := hα.2
    have hdQ : d ≤ Q := Nat.le_floor (by nlinarith [mul_nonneg hd'.le (mul_nonneg xp.le (abs_nonneg β))])
    have hwidth : (d:ℝ)*|β| ≤ w := by
      rw [hw, le_div_iff₀ xp]
      nlinarith only [hlow,hd']
    have hdR := hdQ.trans hQR
    have hR0 : 0 < R := hd.trans_le hdR
    have hβ : |β| ≤ 1/(2*(d:ℝ)*R) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hwidth (show 0 ≤ 2*(R:ℝ) by positivity),hscale]
    refine ⟨d,mem_Icc.mpr ⟨hd,hdQ⟩,⟨hα.1,a α,?_⟩,?_⟩
    · have he : (d:ℝ)*α-(a α:ℝ) = (d:ℝ)*β := by dsimp [β]; field_simp
      simpa only [he,abs_mul,abs_of_pos hd'] using hwidth
    · have hh' := model_bound (a α) d R (2*X) β ρ hd hdR (by omega) hac hβ
      rw [show (a α:ℝ)/(d:ℝ)+β = α by dsimp [β]; ring] at hh'
      have he : G d α-F α =
          ∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*(model R n-unitM d n)*E ((n:ℝ)*α) := by
        dsimp only [F,G]; rw [← sum_sub_distrib]
        apply sum_congr rfl; intro n _; ring
      rw [norm_sub_rev,he]
      apply hh'.trans
      gcongr

end

open Finset WaveFourier

open Finset Filter MeasureTheory

private noncomputable def seqZ (N : ℕ) (v : ℕ → ℂ) : ℤ →₀ ℂ :=
  Finsupp.onFinset ((Icc 1 N).image (fun n : ℕ => (n:ℤ)))
    (fun n => if n ∈ Set.Icc (1:ℤ) (N:ℤ) then v n.toNat else 0) (by
      intro n hn
      split_ifs at hn with h
      · exact mem_image.mpr ⟨n.toNat,mem_Icc.mpr ⟨by have := h.1; omega,by have := h.2; omega⟩,
          by have := h.1; omega⟩
      · exact (hn rfl).elim)

private theorem seq_sum {N : ℕ} (v : ℕ → ℂ) {A : Type} [AddCommMonoid A]
    (f : ℤ → ℂ → A) (hf : ∀ n, f n 0 = 0) :
    (∑ n ∈ (seqZ N v).support, f n (seqZ N v n)) = ∑ n ∈ Icc 1 N, f (n:ℤ) (v n) := by
  classical
  let S := (Icc 1 N).image (fun n : ℕ => (n:ℤ))
  have hs : (seqZ N v).support ⊆ S := by
    intro n hn
    have hh := Finsupp.mem_support_iff.mp hn
    change (if n ∈ Set.Icc (1:ℤ) N then v n.toNat else 0) ≠ 0 at hh
    split_ifs at hh with h
    · exact mem_image.mpr ⟨n.toNat,mem_Icc.mpr ⟨by have := h.1; omega,by have := h.2; omega⟩,
        by have := h.1; omega⟩
    · exact (hh rfl).elim
  rw [sum_subset hs (by intro n _ hn; rw [Finsupp.notMem_support_iff.mp hn,hf])]
  rw [show S = _ from rfl,sum_image (by intro i _ j _ h; exact Int.ofNat_inj.mp h)]
  apply sum_congr rfl
  intro n hn
  simp [seqZ,(mem_Icc.mp hn).1,(mem_Icc.mp hn).2]

private theorem seq_parseval (N : ℕ) (v : ℕ → ℂ) :
    (∫ x in Set.Ico (0:ℝ) 1, ‖∑ n ∈ Icc 1 N, v n*E ((n:ℝ)*x)‖^2) =
      ∑ n ∈ Icc 1 N, ‖v n‖^2 := by
  let a := seqZ N v
  have ev (x : ℝ) : winPoly a 1 1 (x : UnitAddCircle) = ∑ n ∈ Icc 1 N, v n*E ((n:ℝ)*x) := by
    rw [winEval]
    simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_mul,neg_zero,show ep 0=1 by simp [ep],mul_one]
    simpa only [a,E,ep,Int.cast_natCast] using seq_sum v (fun n z => z*ep ((n:ℝ)*x)) (fun _ => zero_mul _)
  have h := winParseval a 1 1
  simp only [ev,sum_range_one,Nat.cast_zero,mul_zero,add_zero] at h
  rw [h,tsum_eq_sum (s:=a.support) (fun s hs => by simp [Finsupp.notMem_support_iff.mp hs])]
  exact seq_sum v (fun _ z => ‖z‖^2) (by simp)

private theorem transfer_tube {X d : ℕ} {t M w : ℝ} (v : ℕ → ℂ) (hX : 2 ≤ X)
    (hd : 0 < d) (hM : 0 ≤ M) (hx : 1 ≤ (X:ℝ)^t)
    (hdw : (d:ℝ)/X ≤ w) (hw : w ≤ 1/2)
    (hstep : ∀ H : ℕ, 0 < H → d*H ≤ X →
      (∑' s : ℤ, ‖∑ j ∈ range H, seqZ (2*X) v (s+(d:ℤ)*(j:ℤ))‖^2) ≤
        M*((H:ℝ)+(H:ℝ)^2*(X:ℝ)^(-t))) :
    (∫ x in {x ∈ Set.Ico (0:ℝ) 1 | ∃ z : ℤ, |(d:ℝ)*x-(z:ℝ)| ≤ w},
      ‖∑ n ∈ Icc 1 (2*X), v n*E ((n:ℝ)*x)‖^2) ≤ 128*M*(w+(X:ℝ)^(-t)) := by
  let Z := ⌊(X:ℝ)^t⌋₊
  have hZ : 0 < Z := Nat.floor_pos.mpr hx
  have hZr : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have xt := Real.rpow_pos_of_pos xp t
  have hlow : (X:ℝ)^(-t) ≤ 1/(Z:ℝ) := by
    rw [Real.rpow_neg xp.le,one_div]
    exact inv_anti₀ hZr (Nat.floor_le xt.le)
  have hhigh : 1/(Z:ℝ) ≤ 2*(X:ℝ)^(-t) := by
    rw [Real.rpow_neg xp.le,← div_eq_mul_inv,div_le_div_iff₀ hZr xt]
    have h := Nat.lt_floor_add_one ((X:ℝ)^t)
    change (X:ℝ)^t < (Z:ℝ)+1 at h
    linarith [show 1 ≤ (Z:ℝ) by exact_mod_cast hZ]
  have wp : 0 < w := (div_pos (by exact_mod_cast hd) xp).trans_le hdw
  have h := Conjectures.Goldbach.AlpogeWangPrimeBoxFrequencyTubeEnergy X d Z M w (seqZ (2*X) v)
    hX hd hZ hM wp hdw hw (fun H hH hH' => (hstep H hH hH').trans (by rw [div_eq_mul_inv]; rw [one_div] at hlow; gcongr))
  have ev (x : ℝ) := seq_sum (N:=2*X) v (fun n z => z*E ((n:ℝ)*x)) (fun _ => zero_mul _)
  simp only [Int.cast_natCast] at ev
  change (∫ x in _, ‖∑ n ∈ (seqZ (2*X) v).support, seqZ (2*X) v n*E ((n:ℝ)*x)‖^2) ≤ _ at h
  simp_rw [ev] at h
  apply h.trans
  nlinarith [mul_le_mul_of_nonneg_left hhigh hM,mul_nonneg hM wp.le]

-- Reciprocal-totient bound from GoldbachEstermann in FrontierMedcoreGallagherBand.

open Finset

/-- Each divisor has totient at most that of the ambient integer. Summing over
divisors and using Gauss's identity gives a divisor-count majorant. -/
private theorem inv_totient_le_pairs (q : ℕ) (hq : 0 < q) :
    1 / (q.totient : ℝ) ≤ ∑ ab ∈ q.divisorsAntidiagonal, ((ab.1:ℝ)⁻¹ * (ab.2:ℝ)⁻¹) := by
  have hφ := Nat.totient_pos.mpr hq
  have hcount : q ≤ q.divisors.card * q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum (fun d hd =>
        Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      _ = _ := by simp
  calc
    _ ≤ (q.divisors.card : ℝ) / q := (div_le_div_iff₀ (by exact_mod_cast hφ) (by exact_mod_cast hq)).mpr
      (by rw [one_mul]; exact_mod_cast hcount)
    _ = ∑ _ ∈ q.divisorsAntidiagonal, (q:ℝ)⁻¹ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (q:ℝ)⁻¹)]; simp [div_eq_mul_inv]
    _ = _ := by
      apply sum_congr rfl
      intro ab hab
      rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, Nat.cast_mul, mul_inv]

/-- A finite reciprocal-totient bound with constant one. -/
theorem sum_inv_totient_le (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ)) ≤ (1 + Real.log Q)^2 := by
  let S := Icc 1 Q
  let w := fun ab : ℕ × ℕ => (ab.1:ℝ)⁻¹ * (ab.2:ℝ)⁻¹
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hab
      have hs := Nat.snd_mem_divisors_of_mem_antidiagonal hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ hf,hm _ hs⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hab
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hab).2,by omega⟩
  have hsum : (∑ i ∈ S, (i:ℝ)⁻¹) ≤ 1+Real.log Q := by
    simpa only [S,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log Q
  calc
    _ ≤ ∑ q ∈ S, ∑ ab ∈ q.divisorsAntidiagonal, w ab :=
      sum_le_sum (fun q hq => inv_totient_le_pairs q (mem_Icc.mp hq).1)
    _ = ∑ q ∈ S, ∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), w ab :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), w ab :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ ab ∈ S ×ˢ S, w ab := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)
    _ = (∑ i ∈ S, (i:ℝ)⁻¹)^2 := by rw [sq,sum_product,sum_mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum 2



private def mu (n : ℕ) : ℝ := ArithmeticFunction.moebius n
private def phi (n : ℕ) : ℝ := n.totient
private def P (d n : ℕ) : ℝ := if d ∣ n then d else 0
private noncomputable def C (r n : ℕ) : ℝ := ∑ d ∈ r.divisors, mu (r/d)*P d n

private lemma gcdfilter (a b : ℕ) (ha : 0 < a) :
    (a.gcd b).divisors = a.divisors.filter (fun t => t ∣ b) := by
  ext t
  simp [Nat.mem_divisors,Nat.dvd_gcd_iff,ha.ne',(Nat.gcd_pos_of_pos_left b ha).ne']

private lemma sum_real_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      change (a,m.div a) = (a,b)
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]


private lemma collapse (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
    ∑ d ∈ r.divisors, (if t ∣ d then mu (r/d) else 0) = if r=t then 1 else 0 := by
  classical
  by_cases htr : t ∣ r
  · have hv : 0 < r/t := Nat.div_pos (Nat.le_of_dvd hr htr) ht
    have hset : (r.divisors.filter (fun j => j ∣ r/t)) = (r/t).divisors := by
      ext j
      simp only [mem_filter,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,hv.ne'⟩
      · exact fun h => ⟨⟨h.1.trans (Nat.div_dvd_of_dvd htr), hr.ne'⟩,h.1⟩
    rw [← Nat.sum_div_divisors r (fun j => if t ∣ j then mu (r/j) else 0)]
    calc
      _ = ∑ j ∈ r.divisors, (if j ∣ r/t then mu j else 0) := by
        refine sum_congr rfl fun j hj => ?_
        have hjr := (Nat.mem_divisors.mp hj).1
        have eqv : t ∣ r/j ↔ j ∣ r/t := by
          rw [Nat.dvd_div_iff_mul_dvd hjr,Nat.dvd_div_iff_mul_dvd htr,mul_comm]
        simp only [eqv,Nat.div_div_self hjr hr.ne']
      _ = _ := by
        rw [← sum_filter,hset]
        have hm := sum_real_moebius_divisors (r/t) hv
        have iff1 : r/t=1 ↔ r=t := by
          have H := Nat.mul_div_cancel' htr
          constructor
          · intro hh
            simpa [hh] using H.symm
          · rintro rfl
            exact Nat.div_self ht
        simpa only [mu,iff1] using hm
  · rw [sum_eq_zero]
    · have hne : r ≠ t := by rintro rfl; exact htr dvd_rfl
      simp [hne]
    · intro j hj
      exact ite_eq_right fun h => htr (h.trans (Nat.mem_divisors.mp hj).1)

private lemma pairP (d e Q : ℕ) (_hQ : 0 < Q) (hdQ : d ∣ Q) (heQ : e ∣ Q) :
    ∑ n ∈ Icc 1 Q, P d n*P e n = (Q:ℝ)*(d.gcd e) := by
  have hl := Nat.lcm_dvd hdQ heQ
  have hc : ((Icc 1 Q).filter (fun n => d.lcm e ∣ n)).card = Q/(d.lcm e) := by
    rw [← Nat.card_multiples' Q (d.lcm e)]
    congr 1
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  have heq (n : ℕ) : P d n*P e n = if d.lcm e ∣ n then (d:ℝ)*e else 0 := by
    simp only [P,Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  simp_rw [heq]
  rw [← sum_filter,sum_const,hc,nsmul_eq_mul]
  have H1 : ((Q/(d.lcm e):ℕ):ℝ)*(d.lcm e:ℕ) = Q := by exact_mod_cast Nat.div_mul_cancel hl
  have H2 : ((d.gcd e:ℕ):ℝ)*(d.lcm e:ℕ) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  rw [← H2,← H1]
  ring

private lemma gcdmu (d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    ∑ e ∈ s.divisors, mu (s/e)*(d.gcd e:ℕ) = if s ∣ d then phi s else 0 := by
  have gg (e : ℕ) : ((d.gcd e:ℕ):ℝ) = ∑ t ∈ d.divisors, if t ∣ e then phi t else 0 := by
    rw [← sum_filter,← gcdfilter d e hd]
    unfold phi
    exact_mod_cast (Nat.sum_totient (d.gcd e)).symm
  simp_rw [gg,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ t ∈ d.divisors, phi t*(if s=t then 1 else 0) := by
      refine sum_congr rfl fun t ht => ?_
      rw [← collapse s t hs (Nat.pos_of_mem_divisors ht),mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    _ = _ := by
      simp [mul_ite,Nat.mem_divisors,hd.ne']

private lemma orthC (r s Q : ℕ) (hr : 0 < r) (hs : 0 < s) (hQ : 0 < Q)
    (hrQ : r ∣ Q) (hsQ : s ∣ Q) :
    ∑ n ∈ Icc 1 Q, C r n*C s n = if r=s then (Q:ℝ)*phi r else 0 := by
  classical
  let T := Icc 1 Q
  have hp (d : ℕ) (hd : d ∈ r.divisors) :
      ∑ n ∈ T, P d n*C s n = (Q:ℝ)*(if s ∣ d then phi s else 0) := by
    simp only [C,mul_sum]
    rw [sum_comm,← gcdmu d s (Nat.pos_of_mem_divisors hd) hs,mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [mul_left_comm (Q:ℝ),← pairP d e Q hQ ((Nat.mem_divisors.mp hd).1.trans hrQ)
      ((Nat.mem_divisors.mp he).1.trans hsQ),mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  change ∑ n ∈ T, C r n*C s n = _
  conv_lhs => arg 2; intro n; rw [C,sum_mul]
  rw [sum_comm]
  calc
    _ = ((Q:ℝ)*phi s)*(∑ d ∈ r.divisors, if s ∣ d then mu (r/d) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      simp_rw [mul_assoc]
      rw [← mul_sum,hp d hd]
      split_ifs <;> ring
    _ = _ := by rw [collapse r s hr hs]; split_ifs with h <;> simp_all

private theorem coeff_real (r n : ℕ) (hr : 0 < r) : coeff r n = (C r n:ℂ) := by
  change ∑ d ∈ (r.gcd n).divisors, _ = _
  rw [gcdfilter r n hr,sum_filter]
  simp only [C,Complex.ofReal_sum,Complex.ofReal_mul]
  refine sum_congr rfl fun d _ => ?_
  dsimp [mu,P]
  split_ifs <;> simp [mul_comm]

private theorem model_energy (N R : ℕ) :
    (∑ n ∈ Icc 1 N, ‖model R n‖^2) ≤ (N:ℝ)*(1+Real.log R)^2+2*(R:ℝ)^6 := by
  classical
  let w (r : ℕ) := mu r/phi r
  let A := Icc 1 R
  have mw (r : ℕ) (hr : 0 < r) : |w r| ≤ 1 := by
    have hμ : |mu r| ≤ 1 := by unfold mu; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=r))
    have hp : 1 ≤ phi r := by dsimp [phi];exact_mod_cast Nat.totient_pos.mpr hr
    rw [show |w r| = |mu r|/phi r by rw [show w r = _ from rfl,abs_div,abs_of_pos (by linarith : 0 < phi r)],div_le_one (by linarith)]
    linarith
  have cb (r n : ℕ) (hr : 0 < r) : |C r n| ≤ r := by
    simpa only [coeff_real r n hr,Complex.norm_real,Real.norm_eq_abs] using c_bound r n hr
  have gg (n : ℕ) : model R n = ((∑ r ∈ A, w r*C r n:ℝ):ℂ) := by
    unfold model
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [coeff_real r n (mem_Icc.mp hr).1]
    simp [w,mu,phi,div_eq_mul_inv,mul_right_comm]
  have hdiag (r s : ℕ) (hr : r ∈ A) (hs : s ∈ A) :
      (w r*w s)*(∑ n ∈ Icc 1 N, C r n*C s n) ≤
      (if r=s then (N:ℝ)/(r.totient:ℝ) else 0)+2*(R:ℝ)^4 := by
    obtain ⟨hr0,hrR⟩ := mem_Icc.mp hr
    obtain ⟨hs0,hsR⟩ := mem_Icc.mp hs
    let q := N/(r*s)*(r*s)
    have hq : q ≤ N := Nat.div_mul_le_self _ _
    have hq' : N-q ≤ r*s := by
      have hh := Nat.mod_add_div N (r*s)
      have hlt := Nat.mod_lt N (Nat.mul_pos hr0 hs0)
      dsimp [q];rw [mul_comm (N/(r*s))];omega
    have horth : (∑ n ∈ Icc 1 q, C r n*C s n) = if r=s then (q:ℝ)*phi r else 0 := by
      by_cases hz : q = 0
      · simp [hz]
      exact orthC r s q hr0 hs0 (Nat.pos_of_ne_zero hz)
        ((dvd_mul_right r s).trans (dvd_mul_left _ _)) ((dvd_mul_left s r).trans (dvd_mul_left _ _))
    have seg : (∑ n ∈ Icc 1 N, C r n*C s n) =
        (∑ n ∈ Icc 1 q, C r n*C s n)+(∑ n ∈ Ioc q N, C r n*C s n) := by
      rw [show Icc 1 N = Ioc 0 N by rfl,show Icc 1 q = Ioc 0 q by rfl]
      exact (sum_Ioc_consecutive _ (Nat.zero_le q) hq).symm
    rw [seg,horth,mul_add]
    apply add_le_add
    · by_cases he : r=s
      · subst s
        simp only [ite_true]
        have hp : 1 ≤ phi r := by dsimp [phi]; exact_mod_cast Nat.totient_pos.mpr hr0
        have hm : |mu r| ≤ 1 := by unfold mu; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=r))
        have he : w r*w r*((q:ℝ)*phi r) = (mu r)^2*q/phi r := by dsimp [w];field_simp
        rw [he]
        apply div_le_div_of_nonneg_right _ (by dsimp [phi];positivity)
        calc
          _ ≤ 1*(q:ℝ) := by gcongr; nlinarith [sq_abs (mu r),abs_nonneg (mu r),mul_self_le_mul_self (abs_nonneg (mu r)) hm]
          _ ≤ _ := by simpa using (show (q:ℝ) ≤ N by exact_mod_cast hq)
      · simp [he]
    · apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      have hw : |w r| * |w s| ≤ 1 := by simpa using mul_le_mul (mw r hr0) (mw s hs0) (abs_nonneg _) zero_le_one
      apply (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
      rw [one_mul]
      calc
        _ ≤ ∑ n ∈ Ioc q N, |C r n*C s n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Ioc q N, (R:ℝ)*R := by
          apply sum_le_sum
          intro n _
          rw [abs_mul]
          apply mul_le_mul ((cb r n hr0).trans (by exact_mod_cast hrR)) ((cb s n hs0).trans (by exact_mod_cast hsR)) (abs_nonneg _) (by positivity)
        _ = ((N-q:ℕ):ℝ)*((R:ℝ)*R) := by simp
        _ ≤ ((R:ℝ)*R)*((R:ℝ)*R) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hq'.trans (Nat.mul_le_mul hrR hsR)
        _ ≤ _ := by nlinarith [sq_nonneg ((R:ℝ)^2)]
  have hh (n : ℕ) : ‖model R n‖^2 = ∑ r ∈ A, ∑ s ∈ A, (w r*w s)*(C r n*C s n) := by
    rw [gg,Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two,sum_mul]
    apply sum_congr rfl; intro r _
    rw [mul_sum]; apply sum_congr rfl; intro s _; ring
  simp_rw [hh]
  rw [sum_comm]
  calc
    _ = ∑ r ∈ A, ∑ s ∈ A, (w r*w s)*(∑ n ∈ Icc 1 N, C r n*C s n) := by
      apply sum_congr rfl; intro r _;rw [sum_comm];simp only [mul_sum]
    _ ≤ ∑ r ∈ A, ∑ s ∈ A, ((if r=s then (N:ℝ)/(r.totient:ℝ) else 0)+2*(R:ℝ)^4) :=
      sum_le_sum fun r hr => sum_le_sum fun s hs => hdiag r s hr hs
    _ = (N:ℝ)*(∑ r ∈ Icc 1 R, 1/(r.totient:ℝ))+2*(R:ℝ)^6 := by
      have hrow (r : ℕ) (hr : r ∈ A) :
          (∑ s ∈ A, ((if r=s then (N:ℝ)/(r.totient:ℝ) else 0)+2*(R:ℝ)^4)) =
          (N:ℝ)/(r.totient:ℝ)+(R:ℝ)*(2*(R:ℝ)^4) := by
        rw [sum_add_distrib]
        simp [hr,A] at *
      rw [sum_congr rfl hrow,sum_add_distrib]
      simp [A,mul_sum,div_eq_mul_inv]
      ring
    _ ≤ _ := by gcongr; exact sum_inv_totient_le R

/- Divisor estimates from goldbach-proofs, Taskaff37cc2582121318628cf4b, Apache-2.0 (racerace, 7a2ea728). -/
namespace CubicHuaDivisorTools

noncomputable section

private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr



end
end CubicHuaDivisorTools

private theorem tot_ratio (q : ℕ) (hq : 0 < q) : (q:ℝ)/q.totient ≤ q.divisors.card := by
  rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq)]
  exact_mod_cast (calc
    q = ∑ j ∈ q.divisors, j.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _j ∈ q.divisors, q.totient := sum_le_sum fun j hj =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hj))
    _ = _ := by simp)

private theorem geom_triv (N : ℕ) (x : ℝ) : ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*x)‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simp only [show ∀ t, ‖E t‖=1 from fun _ => Complex.norm_exp_ofReal_mul_I _,sum_const,
    Nat.card_Icc,Nat.add_one_sub_one,nsmul_eq_mul,mul_one]
  exact le_rfl

private theorem phase_int (x : ℝ) (j : ℤ) : E (x+(j:ℝ)) = E x := by rw [E_add,show E (j:ℝ)=1 from ep_int j,mul_one]

private theorem near_integer_geo (N : ℕ) (α δ : ℝ) (j : ℤ) (hα : α=δ+j)
    (hδ : |δ| ≤ 1/2) :
    ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*α)‖ * |δ| ≤ 1 := by
  have he (n : ℕ) : E ((n:ℝ)*α) = E ((n:ℝ)*δ) := by
    rw [hα,mul_add,← Int.cast_natCast n,← Int.cast_mul,phase_int]
  simp_rw [he]
  by_cases hz : δ=0
  · simp [hz]
  have hp := abs_pos.mpr hz
  have hround : |δ-(round δ:ℝ)| = |δ| := by
    have hr := abs_sub_round δ
    have hz' := abs_le.mp hδ
    have hrr := abs_le.mp hr
    have hr0 : (-1:ℤ) ≤ round δ := by exact_mod_cast (show (-1:ℝ) ≤ round δ by linarith [hrr.2,hz'.1])
    have hr1 : round δ ≤ (1:ℤ) := by exact_mod_cast (show (round δ:ℝ) ≤ 1 by linarith [hrr.1,hz'.2])
    interval_cases round δ <;> simp_all <;> grind
  have hg := geo δ N (hround.symm ▸ hp)
  rw [hround] at hg
  have h := (le_div_iff₀ (by positivity)).mp hg
  change ‖∑ n ∈ Icc 1 N, ph ((n:ℝ)*δ)‖*|δ| ≤ 1
  linarith

private theorem single_multiples (X k q : ℕ) (a : ℤ) (α β : ℝ) (hX : 2 ≤ X) (hk : 0 < k)
    (hq : 0 < q) (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β) (hqS : (q:ℝ) ≤ Real.sqrt X)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (N : ℕ) (hN : N ≤ 2*X) :
    ‖∑ j ∈ Icc 1 (N/k), E ((j:ℝ)*((k:ℝ)*α))‖ ≤
      24*(X:ℝ)/((q:ℝ)*(1+(X:ℝ)*|β|)) := by
  let S := Real.sqrt (X:ℝ)
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  let U := ‖∑ j ∈ Icc 1 (N/k), E ((j:ℝ)*((k:ℝ)*α))‖
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have sp : 0 < S := Real.sqrt_pos.mpr xp
  have ss : S*S = X := by rw [← sq,Real.sq_sqrt xp.le]
  have bp : 0 < B := by dsimp [B]; positivity
  have un : 0 ≤ U := norm_nonneg _
  have ht : U*(k:ℝ) ≤ 2*(X:ℝ) := by
    calc
      _ ≤ ((N/k:ℕ):ℝ)*k := mul_le_mul_of_nonneg_right (geom_triv _ _) kp.le
      _ ≤ _ := by exact_mod_cast (Nat.div_mul_le_self N k).trans hN
  have hb := (le_div_iff₀ (show 0 < (q:ℝ)*S by positivity)).mp hβ
  have hBS : B ≤ 3*S := by
    dsimp [B]
    have hh := mul_le_mul_of_nonneg_right hb sp.le
    change (q:ℝ) ≤ S at hqS
    rw [← ss]
    nlinarith only [hh,hqS]
  change U ≤ 24*(X:ℝ)/B
  rw [le_div_iff₀ bp]
  by_cases hbig : S ≤ 4*k
  · have hh := mul_le_mul_of_nonneg_left (hBS.trans (by linarith : 3*S ≤ 12*(k:ℝ))) un
    linarith
  have hsmall : (k:ℝ)*|β| ≤ 1/(2*q) := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hbig) (mul_nonneg qp.le (abs_nonneg β))
    linarith
  by_cases hdv : (q:ℤ) ∣ a*(k:ℤ)
  · obtain ⟨z,hz⟩ := hdv
    have hp' : (k:ℝ)*α = (k:ℝ)*β+z := by
      rw [hα]
      have hh : (a:ℝ)*k=q*(z:ℝ) := by exact_mod_cast hz
      field_simp
      linarith
    have he := near_integer_geo (N/k) ((k:ℝ)*α) ((k:ℝ)*β) z hp' (by rw [abs_mul,abs_of_pos kp]; apply hsmall.trans; apply one_div_le_one_div_of_le <;> linarith)
    rw [abs_mul,abs_of_pos kp] at he
    change U*((k:ℝ)*|β|) ≤ 1 at he
    have hc : IsCoprime a (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
    have hdk : (q:ℤ) ∣ k := hc.symm.dvd_of_dvd_mul_left ⟨z,hz⟩
    have hqk : (q:ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk (show q ∣ k by exact_mod_cast hdk)
    have h1 := mul_le_mul_of_nonneg_left hqk un
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg β)
    have h3 : U*(q:ℝ)*|β| ≤ 1 := by linarith
    dsimp [B]
    nlinarith only [h1,ht,mul_le_mul_of_nonneg_right h3 xp.le,xp]
  · let z := round ((k:ℝ)*α)
    let m : ℤ := a*k-(q:ℤ)*z
    have hm : m ≠ 0 := fun h => hdv ⟨z,sub_eq_zero.mp h⟩
    have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| by rcases abs_cases m with h|h <;> omega)
    have e : (m:ℝ) = (q:ℝ)*((k:ℝ)*α-z)-(q:ℝ)*((k:ℝ)*β) := by dsimp only [m];push_cast;rw [hα];field_simp;ring
    rw [e] at hm1
    have h' := abs_sub ((q:ℝ)*((k:ℝ)*α-z)) ((q:ℝ)*((k:ℝ)*β))
    simp only [abs_mul,abs_of_pos qp,abs_of_pos kp] at h'
    have hc := (le_div_iff₀ (by positivity)).mp hsmall
    have gap : 1 ≤ 2*(q:ℝ)*|(k:ℝ)*α-z| := by nlinarith only [h',hc,hm1]
    have dp : 0 < |(k:ℝ)*α-z| := by by_contra! h; rw [le_antisymm h (abs_nonneg _),mul_zero] at gap; norm_num at gap
    have hu : U ≤ q := (geo _ _ dp).trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [gap]))
    have hh := mul_le_mul (hu.trans hqS) hBS bp.le sp.le
    nlinarith only [hh,ss,xp]

private theorem frac_unique {r s b c : ℕ} {i j : ℤ} (hr : 0 < r) (hs : 0 < s)
    (hb : b < r) (hc : c < s) (hp : b.Coprime r) (hp' : c.Coprime s)
    (h : (b:ℤ)*s-(c:ℤ)*r=(r:ℤ)*s*(i-j)) : r=s ∧ b=c := by
  have hrd : (r:ℤ) ∣ (b:ℤ)*s := ⟨(c:ℤ)+s*(i-j),by linear_combination h⟩
  have hsd : (s:ℤ) ∣ (c:ℤ)*r := ⟨(b:ℤ)-r*(i-j),by linear_combination -h⟩
  have hrs : r ∣ s := by exact_mod_cast hp.isCoprime.symm.dvd_of_dvd_mul_left hrd
  have hsr : s ∣ r := by exact_mod_cast hp'.isCoprime.symm.dvd_of_dvd_mul_left hsd
  obtain rfl := Nat.dvd_antisymm hrs hsr
  refine ⟨rfl,?_⟩
  have he : (b:ℤ)-(c:ℤ) = (r:ℤ)*(i-j) := by
    apply mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℤ)≠0)
    linear_combination h
  have hm := congrArg (fun z : ℤ => z % (r:ℤ)) (show (b:ℤ)=(r:ℤ)*(i-j)+c by linarith)
  simpa [Int.add_emod,Int.emod_eq_of_lt (by positivity : 0 ≤ (b:ℤ)) (by exact_mod_cast hb : (b:ℤ)<r),
    Int.emod_eq_of_lt (by positivity : 0 ≤ (c:ℤ)) (by exact_mod_cast hc : (c:ℤ)<r)] using hm

private theorem separated {R r s b c : ℕ} {α : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrR : r ≤ R) (hsR : s ≤ R) (hb : b < r) (hc : c < s) (hp : b.Coprime r) (hp' : c.Coprime s)
    (h1 : |α+b/(r:ℝ)-(round (α+b/(r:ℝ)):ℝ)| < 1/(2*(R:ℝ)^2))
    (h2 : |α+c/(s:ℝ)-(round (α+c/(s:ℝ)):ℝ)| < 1/(2*(R:ℝ)^2)) : r=s ∧ b=c := by
  let i := round (α+b/(r:ℝ))
  let j := round (α+c/(s:ℝ))
  let m : ℤ := (b:ℤ)*s-(c:ℤ)*r-(r:ℤ)*s*(i-j)
  let D := (α+b/(r:ℝ)-i)-(α+c/(s:ℝ)-j)
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have sp : 0<(s:ℝ) := by exact_mod_cast hs
  have Rp : 0<(R:ℝ) := by exact_mod_cast hr.trans_le hrR
  have hD : |D| < 1/(R:ℝ)^2 := by
    have hh := abs_sub (α+b/(r:ℝ)-i) (α+c/(s:ℝ)-j)
    change |α+b/(r:ℝ)-i| < _ at h1
    change |α+c/(s:ℝ)-j| < _ at h2
    change |(α+b/(r:ℝ)-i)-(α+c/(s:ℝ)-j)| < _
    linarith [show 1/(2*(R:ℝ)^2)+1/(2*(R:ℝ)^2)=1/(R:ℝ)^2 by ring]
  have he : (m:ℝ) = (r:ℝ)*s*D := by dsimp only [m,D];push_cast;field_simp;ring
  have hm : |(m:ℝ)| < 1 := by
    rw [he,abs_mul,abs_of_pos (mul_pos rp sp)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (r:ℝ)*s ≤ (R:ℝ)^2 by rw [sq];gcongr) (abs_nonneg D))
    have := (lt_div_iff₀ (sq_pos_of_pos Rp)).mp hD
    linarith only [this]
  have mz : m=0 := by
    have hh : |m| < (1:ℤ) := by exact_mod_cast hm
    rcases abs_cases m with h|h <;> omega
  exact frac_unique hr hs hb hc hp hp' (sub_eq_zero.mp mz)

private theorem model_wide (X R q N : ℕ) (a : ℤ) (α β D : ℝ) (hX : 2 ≤ X) (hN : N ≤ 2*X)
    (hq : 0 < q) (hqS : (q:ℝ) ≤ Real.sqrt X) (hR : 4*(R:ℝ) ≤ Real.sqrt X)
    (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (hB : (q:ℝ)*(1+(X:ℝ)*|β|) ≤ 3*Real.sqrt X)
    (hD : 0 ≤ D) (hφ : ∀ r ∈ Icc 1 R, (r:ℝ)/r.totient ≤ D) :
    ‖∑ n ∈ Icc 1 N, model R n*E ((n:ℝ)*α)‖ ≤
      (R:ℝ)^4+3*D*X/((q:ℝ)*(1+(X:ℝ)*|β|)) := by
  classical
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  let T := ((Icc 1 R) ×ˢ (range R)).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.2.Coprime p.1)
  let θ (p : ℕ × ℕ) := α+p.2/(p.1:ℝ)
  let K (p : ℕ × ℕ) := ((ArithmeticFunction.moebius p.1:ℂ)/(p.1.totient:ℂ)) *
    ∑ n ∈ Icc 1 N, E ((n:ℝ)*θ p)
  have hh (n : ℕ) : model R n*E ((n:ℝ)*α) =
      ∑ p ∈ T, ((ArithmeticFunction.moebius p.1:ℂ)/(p.1.totient:ℂ))*E ((n:ℝ)*θ p) := by
    dsimp [model,T]
    rw [sum_mul,sum_filter,sum_product]
    apply sum_congr rfl
    intro r hr
    rw [primitive_coeff r n (mem_Icc.mp hr).1,mul_sum,Finset.sum_div,sum_mul]
    rw [← sum_filter]
    have he : (range R).filter (fun b => b<r ∧ b.Coprime r) = (range r).filter (fun b => b.Coprime r) := by
      ext b; simp only [mem_filter,mem_range]; have := (mem_Icc.mp hr).2; omega
    rw [he,sum_filter]
    apply sum_congr rfl
    intro b _
    dsimp only [θ]
    rw [show (n:ℝ)*(α+b/(r:ℝ)) = (b:ℝ)*n/r+(n:ℝ)*α by ring,E_add]
    split_ifs <;> ring
  have hp (p : ℕ × ℕ) (h : p ∈ T) : p.1 ∈ Icc 1 R ∧ p.2<p.1 ∧ p.2.Coprime p.1 :=
    ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have sp := Real.sqrt_pos.mpr xp
  have bp : 0<B := by dsimp [B];positivity
  let near (p : ℕ × ℕ) := |θ p-(round (θ p):ℝ)| < 1/(2*(R:ℝ)^2)
  have hsub (p u : ℕ × ℕ) (hpT : p ∈ T) (huT : u ∈ T) (hn : near p) (hu : near u) : p=u := by
    obtain ⟨pr,pb,pc⟩ := hp p hpT
    obtain ⟨ur,ub,uc⟩ := hp u huT
    obtain ⟨h1,h2⟩ := separated (mem_Icc.mp pr).1 (mem_Icc.mp ur).1 (mem_Icc.mp pr).2 (mem_Icc.mp ur).2 pb ub pc uc hn hu
    exact Prod.ext h1 h2
  have normk (p : ℕ×ℕ) (_h : p ∈ T) : ‖K p‖ ≤ (1/(p.1.totient:ℝ))*‖∑ n ∈ Icc 1 N, E ((n:ℝ)*θ p)‖ := by
    dsimp only [K];rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_intCast]
    gcongr
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
  have far (p : ℕ×ℕ) (h : p ∈ T) (hn : ¬ near p) : ‖K p‖ ≤ (R:ℝ)^2 := by
    obtain ⟨hr,_,_⟩ := hp p h
    have rp := (mem_Icc.mp hr).1
    have Rpos : 0<(R:ℝ) := by exact_mod_cast (show 0<R from rp.trans (mem_Icc.mp hr).2)
    have hδ : 1/(2*(R:ℝ)^2) ≤ |θ p-(round (θ p):ℝ)| := le_of_not_gt hn
    have hpos : 0 < |θ p-(round (θ p):ℝ)| := lt_of_lt_of_le (by positivity) hδ
    have hgeo := geo (θ p) N hpos
    apply (normk p h).trans
    calc
      _ ≤ 1 * (1/(2*|θ p-(round (θ p):ℝ)|)) := by
        apply mul_le_mul _ hgeo (norm_nonneg _) zero_le_one
        exact (div_le_one (by exact_mod_cast Nat.totient_pos.mpr rp)).mpr (by exact_mod_cast Nat.totient_pos.mpr rp)
      _ ≤ _ := by
        rw [one_mul,div_le_iff₀ (by positivity)]
        have hh := (div_le_iff₀ (by positivity)).mp hδ
        linarith only [hh]
  have anyp (p : ℕ×ℕ) (h : p ∈ T) : ‖K p‖ ≤ 3*D*X/B := by
    obtain ⟨hr,_,hc⟩ := hp p h
    have rp := (mem_Icc.mp hr).1
    have rr : 0 < (p.1:ℝ) := by exact_mod_cast rp
    let U := ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*θ p)‖
    have fu : ‖K p‖ ≤ U/(p.1.totient:ℝ) := by simpa only [U,one_div,div_eq_mul_inv,mul_comm,mul_one] using normk p h
    have tp : 0 < (p.1.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr rp
    have ht := (div_le_iff₀ tp).mp (hφ _ hr)
    apply fu.trans
    rw [div_le_div_iff₀ tp bp]
    by_cases hd : ((q*p.1:ℕ):ℤ) ∣ a*p.1+(p.2:ℤ)*q
    · obtain ⟨z,hz⟩ := hd
      push_cast at hz
      have hθ : θ p = β+z := by
        have hreal : (a:ℝ)*p.1+(p.2:ℝ)*q=(q:ℝ)*p.1*(z:ℝ) := by exact_mod_cast hz
        dsimp [θ];rw [hα];field_simp;linarith
      have hqdiv : (q:ℤ) ∣ a*(p.1:ℤ) := ⟨(p.1:ℤ)*z-p.2,by linear_combination hz⟩
      have hi : IsCoprime a (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
      have hqr : q ∣ p.1 := by exact_mod_cast hi.symm.dvd_of_dvd_mul_left hqdiv
      have hle : (q:ℝ) ≤ p.1 := by exact_mod_cast Nat.le_of_dvd rp hqr
      have hb2 : |β| ≤ 1/2 := by
        apply hβ.trans
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : 1 ≤ (p.1:ℝ) := by exact_mod_cast rp
        have h2 : (p.1:ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hr).2
        nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (q:ℝ) by exact_mod_cast hq) sp.le]
      have hbnd := near_integer_geo N (θ p) β z hθ hb2
      change U*|β| ≤ 1 at hbnd
      have hu : U ≤ 2*(X:ℝ) := (geom_triv _ _).trans (by exact_mod_cast hN)
      have hb' : U*(1+(X:ℝ)*|β|) ≤ 3*X := by nlinarith only [hu,mul_le_mul_of_nonneg_right hbnd xp.le]
      dsimp only [B]
      nlinarith only [mul_le_mul_of_nonneg_left hb' qp.le,mul_le_mul_of_nonneg_right (hle.trans ht) xp.le]
    · have hb' : |β| ≤ 1/(2*(q:ℝ)*p.1) := by
        apply hβ.trans
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : (p.1:ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hr).2
        nlinarith [mul_le_mul_of_nonneg_left (show 4*(p.1:ℝ) ≤ Real.sqrt X by linarith) qp.le]
      have hθ : θ p = (a:ℝ)/q+(p.2:ℝ)/p.1+β := by dsimp [θ];rw [hα];ring
      have hu : U ≤ (q:ℝ)*p.1 := by dsimp only [U];rw [hθ];exact crude_geo a q p.1 p.2 N β hq rp hd hb'
      have hh := mul_le_mul hu hB bp.le (mul_nonneg qp.le rr.le)
      have hqX := mul_le_mul_of_nonneg_right hqS sp.le
      rw [Real.mul_self_sqrt xp.le] at hqX
      nlinarith only [hh,mul_le_mul_of_nonneg_right hqX rr.le,mul_le_mul_of_nonneg_right ht xp.le]
  have hcT : T.card ≤ R*R := by
    simpa [T] using card_filter_le ((Icc 1 R) ×ˢ range R) (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.2.Coprime p.1)
  simp_rw [hh]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  change (∑ p ∈ T, ‖K p‖) ≤ _
  have hf : (∑ p ∈ T.filter (fun p => ¬near p), ‖K p‖) ≤ (R:ℝ)^4 := by
    calc
      _ ≤ ∑ _p ∈ T.filter (fun p => ¬near p), (R:ℝ)^2 := sum_le_sum fun p hp' => far p (mem_filter.mp hp').1 (mem_filter.mp hp').2
      _ ≤ (R:ℝ)^2*(R:ℝ)^2 := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        calc
          _ ≤ (R:ℝ)*R := by exact_mod_cast (card_filter_le T (fun p => ¬near p)).trans hcT
          _ = _ := (sq _).symm
      _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not T near]
  rw [add_comm ((R:ℝ)^4)]
  apply add_le_add _ hf
  by_cases hn : (T.filter near).Nonempty
  · obtain ⟨p,hp'⟩ := hn
    have he : T.filter near = {p} := by
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨hp',fun u hu => hsub u p (mem_filter.mp hu).1 (mem_filter.mp hp').1 (mem_filter.mp hu).2 (mem_filter.mp hp').2⟩
    rw [he,sum_singleton]
    exact anyp p (mem_filter.mp hp').1
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

private theorem unit_wide (X d q N : ℕ) (a : ℤ) (α β D : ℝ) (hX : 2 ≤ X) (hN : N ≤ 2*X)
    (hd : 0 < d) (hq : 0 < q) (hqS : (q:ℝ) ≤ Real.sqrt X)
    (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (hcard : (d.divisors.card:ℝ) ≤ D) :
    ‖∑ n ∈ Icc 1 N, unitM d n*E ((n:ℝ)*α)‖ ≤
      D^2*(24*(X:ℝ)/((q:ℝ)*(1+(X:ℝ)*|β|))) := by
  classical
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hcard
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have bp : 0<B := by dsimp [B]; positivity
  have hunit (n : ℕ) : unitM d n = ((d:ℂ)/d.totient)*
      ∑ j ∈ d.divisors, if j ∣ n then (ArithmeticFunction.moebius j:ℂ) else 0 := by
    rw [←sum_filter,WaveFourier.sum_moebius_indicator n d hd]
    dsimp [unitM]
    split_ifs <;> ring
  have hj (k : ℕ) (hk : k ∈ d.divisors) : (∑ n ∈ Icc 1 N,
      (if k ∣ n then (ArithmeticFunction.moebius k:ℂ) else 0)*E ((n:ℝ)*α)) =
      (ArithmeticFunction.moebius k:ℂ)*(∑ j ∈ Icc 1 (N/k), E ((j:ℝ)*((k:ℝ)*α))) := by
    have kp := Nat.pos_of_mem_divisors hk
    simp only [ite_mul,zero_mul]
    rw [←sum_filter,←mul_sum]
    apply congrArg (fun z : ℂ => (ArithmeticFunction.moebius k:ℂ)*z)
    symm
    apply Finset.sum_nbij (fun j : ℕ => j*k)
    · intro j hj
      obtain ⟨hj0,hjN⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hj0 kp,(Nat.le_div_iff_mul_le kp).mp hjN⟩,dvd_mul_left _ _⟩
    · intro i _ j _ hh;exact Nat.eq_of_mul_eq_mul_right kp hh
    · intro n hn
      obtain ⟨hn0,hnN⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have dv := (mem_filter.mp hn).2
      refine ⟨n/k,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 dv) kp,Nat.div_le_div_right hnN⟩,Nat.div_mul_cancel dv⟩
    · intro j _
      rw [Nat.cast_mul,mul_assoc]
  simp_rw [hunit,mul_assoc,sum_mul]
  rw [← mul_sum,sum_comm,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  have hh : (d:ℝ)/d.totient ≤ D := (tot_ratio d hd).trans hcard
  calc
    _ ≤ D*(∑ k ∈ d.divisors, ‖∑ n ∈ Icc 1 N, (if k ∣ n then (ArithmeticFunction.moebius k:ℂ) else 0)*E ((n:ℝ)*α)‖) :=
      mul_le_mul hh (norm_sum_le _ _) (norm_nonneg _) hD
    _ ≤ D*∑ _k ∈ d.divisors, 24*(X:ℝ)/B := by
      apply mul_le_mul_of_nonneg_left _ hD
      apply sum_le_sum;intro k hk
      rw [hj k hk,norm_mul,Complex.norm_intCast]
      have hm : |(ArithmeticFunction.moebius k:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k))
      apply (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
      rw [one_mul]
      exact single_multiples X k q a α β hX (Nat.pos_of_mem_divisors hk) hq ha hα hqS hβ N hN
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,pow_two,mul_assoc]
      gcongr

private theorem wide_bound {X R d q : ℕ} {a : ℤ} {α β D M : ℝ} (ρ : ℕ → ℝ)
    (hX : 2 ≤ X) (hd : 0 < d) (hq : 0 < q) (hqS : (q:ℝ) ≤ Real.sqrt X)
    (hR : 4*(R:ℝ) ≤ Real.sqrt X) (hR4 : (R:ℝ)^4 ≤ Real.sqrt X)
    (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (hD : 1 ≤ D)
    (hφ : ∀ r ∈ Icc 1 R, (r:ℝ)/r.totient ≤ D) (hc : (d.divisors.card:ℝ) ≤ D)
    (hBV : |ρ (2*X)|+∑ n ∈ Ico 1 (2*X), |ρ (n+1)-ρ n| ≤ M) :
    ‖∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*((unitM d n-model R n)*E ((n:ℝ)*α))‖ ≤
      30*M*D^2*X/((q:ℝ)*(1+(X:ℝ)*|β|)) := by
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  let S := Real.sqrt (X:ℝ)
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have sp : 0<S := Real.sqrt_pos.mpr xp
  have ss : S*S = X := Real.mul_self_sqrt xp.le
  have bp : 0<B := by dsimp [B];positivity
  have dp : 0 ≤ D := by linarith
  have hb := (le_div_iff₀ (show 0<(q:ℝ)*S by positivity)).mp hβ
  have hB : B ≤ 3*S := by
    dsimp [B];rw [← ss];have hh := mul_le_mul_of_nonneg_right hb sp.le
    change (q:ℝ) ≤ S at hqS
    nlinarith only [hh,hqS]
  let f (n : ℕ) := if n ≤ 2*X then (unitM d n-model R n)*E ((n:ℝ)*α) else 0
  have hsum (N : ℕ) : ∑ n ∈ Icc 1 N, f n =
      ∑ n ∈ Icc 1 (min N (2*X)), (unitM d n-model R n)*E ((n:ℝ)*α) := by
    dsimp [f]; rw [← sum_filter];congr 1;ext n;simp [and_assoc]
  have hf (N : ℕ) : ‖∑ n ∈ Icc 1 N, f n‖ ≤ 30*D^2*X/B := by
    rw [hsum]
    simp only [sub_mul,sum_sub_distrib]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (unit_wide X d q _ a α β D hX (min_le_right _ _) hd hq hqS ha hα hβ hc)
      (model_wide X R q _ a α β D hX (min_le_right _ _) hq hqS hR ha hα hβ hB dp hφ)).trans
    change D^2*(24*(X:ℝ)/B)+((R:ℝ)^4+3*D*X/B) ≤ _
    have h1 : (R:ℝ)^4*B ≤ 3*X := by nlinarith only [mul_le_mul hR4 hB bp.le sp.le,ss]
    have h2 : D ≤ D^2 := by nlinarith [mul_le_mul_of_nonneg_left hD dp]
    have h3 : 1 ≤ D^2 := hD.trans h2
    field_simp
    nlinarith only [h1,mul_le_mul_of_nonneg_right h2 xp.le,mul_le_mul_of_nonneg_right h3 xp.le]
  have he := weight_sum (by omega : 0 < 2*X) ρ f _ hf
  have hleft : (∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*f n) =
      ∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*((unitM d n-model R n)*E ((n:ℝ)*α)) := by
    apply sum_congr rfl;intro n hn;simp [f,(mem_Icc.mp hn).2]
  rw [hleft] at he
  apply he.trans
  calc
    _ ≤ M*(30*D^2*X/B) := mul_le_mul_of_nonneg_right hBV (by positivity)
    _ = _ := by ring

private theorem bv_point {N n : ℕ} (ρ : ℕ → ℝ) (hn : n ∈ Icc 1 N) :
    |ρ n| ≤ |ρ N| + ∑ j ∈ Ico 1 N, |ρ (j+1)-ρ j| := by
  have htel : (∑ i ∈ Ico n N, (ρ (i+1)-ρ i)) = ρ N-ρ n := by
    rw [sum_Ico_eq_sub _ (mem_Icc.mp hn).2,sum_range_sub,sum_range_sub];ring
  have hh := Finset.abs_sum_le_sum_abs (fun i => ρ (i+1)-ρ i) (Ico n N)
  rw [htel] at hh
  have hs : Ico n N ⊆ Ico 1 N := fun i h => mem_Ico.mpr ⟨(mem_Icc.mp hn).1.trans (mem_Ico.mp h).1,(mem_Ico.mp h).2⟩
  have hb := (abs_sub (ρ N) (ρ N-ρ n))
  rw [sub_sub_cancel] at hb
  exact hb.trans (add_le_add_right (hh.trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))) _)

private theorem total_energy {X R : ℕ} (V : ℕ → ℂ) (ρ : ℕ → ℝ) {M L : ℝ}
    (_hX : 2 ≤ X) (hR : 0 < R) (hL : 1 ≤ L)
    (hlog : 1+Real.log R ≤ L) (hr6 : (R:ℝ)^6 ≤ X)
    (_hM : 0 ≤ M) (hV : ∀ n ∈ Icc 1 (2*X), ‖V n‖ ≤ M*L)
    (hbv : |ρ (2*X)|+∑ n ∈ Ico 1 (2*X), |ρ (n+1)-ρ n| ≤ M) :
    (∫ α in Set.Ico (0:ℝ) 1, ‖∑ n ∈ Icc 1 (2*X), (V n-(ρ n:ℂ)*model R n)*E ((n:ℝ)*α)‖^2) ≤
      12*M^2*X*L^2 := by
  rw [seq_parseval]
  have hpt (n : ℕ) (hn : n ∈ Icc 1 (2*X)) :
      ‖V n-(ρ n:ℂ)*model R n‖^2 ≤ 2*(M*L)^2+2*M^2*‖model R n‖^2 := by
    have hh := norm_sub_le (V n) ((ρ n:ℂ)*model R n)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
    have hr := (bv_point ρ hn).trans hbv
    have hh' : ‖V n-(ρ n:ℂ)*model R n‖ ≤ M*L+M*‖model R n‖ :=
      hh.trans (add_le_add (hV n hn) (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
    have hh'' := mul_self_le_mul_self (norm_nonneg _) hh'
    nlinarith only [hh'',sq_nonneg (M*L-M*‖model R n‖)]
  have hp : 0 ≤ 1+Real.log (R:ℝ) := by
    have := Real.log_nonneg (show 1 ≤ (R:ℝ) by exact_mod_cast hR);linarith
  have hm : (∑ n ∈ Icc 1 (2*X), ‖model R n‖^2) ≤ 4*(X:ℝ)*L^2 := by
    apply (model_energy _ _).trans
    push_cast
    have hl' := mul_self_le_mul_self hp hlog
    have hl'' : 1 ≤ L^2 := by nlinarith [mul_self_le_mul_self zero_le_one hL]
    nlinarith [mul_le_mul_of_nonneg_right hl'' (Nat.cast_nonneg X),mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg X)]
  calc
    _ ≤ ∑ n ∈ Icc 1 (2*X), (2*(M*L)^2+2*M^2*‖model R n‖^2) := sum_le_sum hpt
    _ = (2*(X:ℝ))*(2*(M*L)^2)+2*M^2*(∑ n ∈ Icc 1 (2*X), ‖model R n‖^2) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_one_sub_one,← Finset.mul_sum, Nat.cast_mul,Nat.cast_ofNat]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg M)]


theorem Conjectures.Goldbach.AlpogeWangPrimeBoxWholeFactorFourBoundsTransfer :
by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    ∀ (t ε M : ℝ) (A : ℕ), 1/15 < t → t < 1/6 → 0 < ε → 0 ≤ M →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in Filter.atTop,
        ∀ (V : ℕ → ℂ) (ρ : ℕ → ℝ) (a : ℝ → ℤ) (q : ℝ → ℕ),
          2 ≤ X → Measurable a → Measurable q →
          (∀ α ∈ Set.Ico (0 : ℝ) 1, 0 < q α ∧ (q α : ℝ) ≤ Real.sqrt (X : ℝ) ∧
            (a α).natAbs.Coprime (q α) ∧
            |α-(a α : ℝ)/(q α : ℝ)| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
          let R : ℕ := ⌊(X : ℝ)^(1/30 : ℝ)⌋₊
          let L := 1+Real.log (2*(X : ℝ))
          let F := fun α : ℝ => ∑ n ∈ Finset.Icc 1 (2*X),
            (V n-(ρ n : ℂ)*g R n)*e ((n : ℝ)*α)
          let G := fun (d : ℕ) (α : ℝ) => ∑ n ∈ Finset.Icc 1 (2*X),
            (V n-(ρ n : ℂ)*u d n)*e ((n : ℝ)*α)
          let r := fun (d : ℕ) (n : ℤ) =>
            if n ∈ Set.Icc (1 : ℤ) (2*(X : ℤ)) then
              V n.toNat-(ρ n.toNat : ℂ)*u d n.toNat
            else 0
          let B := fun α : ℝ => (q α : ℝ)*(1+(X : ℝ)*|α-(a α : ℝ)/(q α : ℝ)|)
          let tube := fun (d : ℕ) (w : ℝ) =>
            {α ∈ Set.Ico (0 : ℝ) 1 | ∃ z : ℤ, |(d : ℝ)*α-(z : ℝ)| ≤ w}
          (∀ n ∈ Finset.Icc 1 (2*X), ‖V n‖ ≤ M*L) →
          |ρ (2*X)|+(∑ n ∈ Finset.Ico 1 (2*X), |ρ (n+1)-ρ n|) ≤ M →
          (∀ (d H : ℕ), 0 < d → 0 < H → d*H ≤ X →
            (∑' s : ℤ, ‖∑ j ∈ Finset.range H, r d (s+(d : ℤ)*(j : ℤ))‖^2) ≤
              M*(X : ℝ)*L^A*((H : ℝ)+(H : ℝ)^2*(X : ℝ)^(-t))) →
          (∫ α in Set.Ico (0 : ℝ) 1, ‖F α‖^2) ≤ K*(X : ℝ)*L^2 ∧
          (∫ α in {x ∈ Set.Ico (0 : ℝ) 1 | B x < (X : ℝ)^(1/60 : ℝ)}, ‖F α‖^2) ≤
            K*(X : ℝ)^(1-1/200 : ℝ) ∧
          (∀ (d : ℕ) (α : ℝ), 0 < d → d ≤ X →
            α ∈ Set.Ico (0 : ℝ) 1 → (X : ℝ)^(1/60 : ℝ) ≤ B α →
            ‖F α-G d α‖ ≤ K*(X : ℝ)^(1+ε)/B α) ∧
          (∀ (d : ℕ) (w : ℝ), 0 < d → (d : ℝ)/(X : ℝ) ≤ w → w ≤ 1/2 →
            (∫ α in tube d w, ‖G d α‖^2) ≤
              K*(X : ℝ)*L^A*(w+(X : ℝ)^(-t))) := by
  classical
  dsimp only
  intro t ε M A ht ht' hε hM
  obtain ⟨C,hC,hdiv⟩ := CubicHuaDivisorTools.card_divisors_le_rpow (show 0 < ε/2 by linarith)
  let c := max 1 C
  obtain ⟨J,hJ,hlow⟩ := Conjectures.Goldbach.AlpogeWangPrimeBoxLowFareyPowerEnergyBound t (128*M) A ht ht' (by positivity)
  let K := 12*M^2+J+30*M*c^2+128*M+1
  refine ⟨K,by dsimp [K];positivity,?_⟩
  have htend (s : ℝ) (hs : 0<s) := (tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlow,(htend (1/2-1/30) (by norm_num)).eventually_ge_atTop 4,
    (htend (59/60) (by norm_num)).eventually_ge_atTop 2] with X hlo hlarge hlarge'
  intro V ρ a q hX ha hq happ
  let x := (X:ℝ)
  let R := ⌊x^(1/30:ℝ)⌋₊
  let L := 1+Real.log (2*x)
  let F := fun α : ℝ => ∑ n ∈ Icc 1 (2*X), (V n-(ρ n:ℂ)*model R n)*E ((n:ℝ)*α)
  let G := fun (d:ℕ) (α:ℝ) => ∑ n ∈ Icc 1 (2*X), (V n-(ρ n:ℂ)*unitM d n)*E ((n:ℝ)*α)
  let B := fun α : ℝ => (q α:ℝ)*(1+x*|α-(a α:ℝ)/(q α:ℝ)|)
  let tube := fun (d : ℕ) (w : ℝ) => {α ∈ Set.Ico (0:ℝ) 1 | ∃ z : ℤ, |(d:ℝ)*α-(z:ℝ)| ≤ w}
  intro hV hb hs
  have hx2 : 2 ≤ x := by dsimp [x];exact_mod_cast hX
  have xp : 0<x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL : 1 ≤ L := by dsimp [L];linarith [Real.log_nonneg (show 1≤2*x by linarith)]
  have hLp : 0 < L := by linarith
  have hR : 0 < R := Nat.floor_pos.mpr (Real.one_le_rpow hx1 (by norm_num))
  have hr : (R:ℝ) ≤ x^(1/30:ℝ) := Nat.floor_le (by positivity)
  have hrX : (R:ℝ) ≤ x := hr.trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hxp : 1 ≤ x^t := Real.one_le_rpow hx1 (by linarith)
  have hT (d : ℕ) (w : ℝ) (hd : 0<d) (hdw : (d:ℝ)/x ≤ w) (hw : w ≤ 1/2) :
      (∫ α in tube d w, ‖G d α‖^2) ≤ (128*M)*x*L^A*(w+x^(-t)) := by
    apply (transfer_tube (fun n => V n-(ρ n:ℂ)*unitM d n) hX hd
      (show 0≤M*x*L^A by positivity) hxp hdw hw _).trans_eq
    · ring
    · intro H hH hHX
      have hh := hs d H hd hH hHX
      simpa only [seqZ,Finsupp.onFinset_apply,Nat.cast_mul,Nat.cast_ofNat,L,x,unitM] using hh
  change (∫ α in Set.Ico (0:ℝ) 1, ‖F α‖^2) ≤ K*x*L^2 ∧
      (∫ α in {u ∈ Set.Ico (0:ℝ) 1 | B u<x^(1/60:ℝ)}, ‖F α‖^2) ≤ K*x^(1-1/200:ℝ) ∧
      (∀ (d : ℕ) (α : ℝ), 0<d → d≤X → α ∈ Set.Ico 0 1 → x^(1/60:ℝ)≤B α →
        ‖F α-G d α‖ ≤ K*x^(1+ε)/B α) ∧
      (∀ (d : ℕ) (w : ℝ), 0<d → (d:ℝ)/x ≤ w → w≤1/2 →
        (∫ α in tube d w, ‖G d α‖^2) ≤ K*x*L^A*(w+x^(-t)))
  have K1 : 12*M^2 ≤ K := by dsimp [K];nlinarith [mul_nonneg hM (sq_nonneg c)]
  have K2 : J ≤ K := by dsimp [K];nlinarith [mul_nonneg hM (sq_nonneg c)]
  have K3 : 30*M*c^2 ≤ K := by dsimp [K];nlinarith [sq_nonneg M]
  have K4 : 128*M ≤ K := by dsimp [K];nlinarith [mul_nonneg hM (sq_nonneg c),sq_nonneg M]
  refine ⟨?_,?_,?_,?_⟩
  · have hlog : 1+Real.log (R:ℝ) ≤ L := by dsimp [L];gcongr;exact hrX.trans (by linarith)
    have h6 : (R:ℝ)^6 ≤ x := by
      calc
        _ ≤ (x^(1/30:ℝ))^6 := by gcongr
        _ ≤ _ := by rw [← Real.rpow_mul_natCast xp.le];apply Real.rpow_le_self_of_one_le hx1;norm_num
    exact (total_energy V ρ hX hR hL hlog h6 hM hV hb).trans (by gcongr)
  · have hM' : M ≤ 128*M := by linarith
    have hz := hlo V ρ a q hX ha hq happ (hb.trans hM')
    apply (hz _).trans (mul_le_mul_of_nonneg_right K2 (by positivity))
    intro d hd
    have hdp := (mem_Icc.mp hd).1
    have hd' : (d:ℝ) ≤ x^(1/60:ℝ) := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hd).2
    have hdw : (d:ℝ)/x ≤ x^(-59/60:ℝ) := by
      rw [show (-59/60:ℝ)=1/60-1 by norm_num,Real.rpow_sub_one xp.ne']
      gcongr
    have hw : x^(-59/60:ℝ) ≤ 1/2 := by
      rw [show (-59/60:ℝ)=-(59/60) by norm_num,Real.rpow_neg xp.le,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hlarge'
    exact hT d _ hdp hdw hw
  · intro d α hd hdX hα _
    obtain ⟨hqp,hqs,hac,happ'⟩ := happ α hα
    let D := c*x^(ε/2)
    have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left 1 C) (Real.one_le_rpow hx1 (by linarith))
    have hcard (j:ℕ) (hj : 0<j) (hjX : (j:ℝ)≤x) : (j.divisors.card:ℝ) ≤ D := by
      apply (hdiv j hj.ne').trans
      dsimp only [D]
      gcongr
      exact le_max_right _ _
    have hR4 : (R:ℝ)^4 ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ ≤ (x^(1/30:ℝ))^4 := by gcongr
        _ ≤ _ := by rw [← Real.rpow_mul_natCast xp.le];apply Real.rpow_le_rpow_of_exponent_le hx1;norm_num
    change 4 ≤ x^(1/2-1/30:ℝ) at hlarge
    have hRs : 4*(R:ℝ) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ ≤ x^(1/2-1/30:ℝ)*x^(1/30:ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_add xp];norm_num
    let β := α-(a α:ℝ)/(q α:ℝ)
    have hp : 0 < B α := by dsimp [B];positivity
    have he : F α-G d α = ∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*((unitM d n-model R n)*E ((n:ℝ)*α)) := by
      dsimp [F,G];rw [← sum_sub_distrib];apply sum_congr rfl;intro n _;ring
    rw [he]
    apply (wide_bound (α:=α) (β:=β) ρ hX hd hqp hqs hRs hR4 hac (by dsimp [β];ring) happ' hD
      (fun j hj => (tot_ratio j (mem_Icc.mp hj).1).trans (hcard j (mem_Icc.mp hj).1
        ((show (j:ℝ) ≤ R by exact_mod_cast (mem_Icc.mp hj).2).trans hrX)))
      (hcard d hd (by dsimp [x];exact_mod_cast hdX)) hb).trans
    change 30*M*D^2*x/B α ≤ _
    have hh : 30*M*D^2*x = (30*M*c^2)*x^(1+ε) := by
      dsimp [D];rw [mul_pow,← Real.rpow_mul_natCast xp.le,Real.rpow_add xp,Real.rpow_one]
      norm_num
      ring
    rw [hh];gcongr
  · intro d w hd hdw hw
    have wp : 0 < w := (div_pos (by exact_mod_cast hd) xp).trans_le hdw
    apply (hT d w hd hdw hw).trans
    gcongr
