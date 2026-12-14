import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part005
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part004
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

section
namespace GoldbachDot.HinzMitsuiSectorDiscrepancy

open scoped Classical BigOperators Interval
open Set MeasureTheory
open HinzMitsuiSectorFibers

 
noncomputable def countFiber (l u shift : ℝ) : Finset ℤ := Finset.Ioc ⌊l-shift⌋ ⌊u-shift⌋

theorem mem_countFiber {l u shift : ℝ} {a : ℤ} :
    a∈countFiber l u shift ↔ l<(a:ℝ)+shift ∧ (a:ℝ)+shift≤u := by
  rw [countFiber,Finset.mem_Ioc,Int.floor_lt,Int.le_floor]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

theorem countFiber_err (l u shift : ℝ) :
    |((countFiber l u shift).card:ℝ)-max 0 (u-l)|≤1 := by
  by_cases h : l≤u
  · have hh := Int.card_Ioc_of_le _ _ (Int.floor_mono (show l-shift≤u-shift by linarith))
    have he : ((countFiber l u shift).card:ℝ) =
        (⌊u-shift⌋:ℝ)-(⌊l-shift⌋:ℝ) := by exact_mod_cast hh
    rw [he,max_eq_right (sub_nonneg.mpr h),abs_le]
    constructor <;> linarith [Int.floor_le (u-shift),Int.floor_le (l-shift),
      Int.lt_floor_add_one (u-shift),Int.lt_floor_add_one (l-shift)]
  · have hh : countFiber l u shift=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,_⟩:= mem_countFiber.mp hi
      linarith
    simp [hh,max_eq_left (by linarith : u-l≤0)]

 

theorem antitone_integral_sum (f : ℝ→ℝ) (hf : Continuous f)
    (hmono : AntitoneOn f (Ici 0)) (N : ℕ) :
    |(∑ i∈Finset.range N, f i) - (∫ t in 0..(N:ℝ), f t)| ≤ f 0 - f N := by
  have hu : ∀ i : ℕ, (∫ t in (i:ℝ)..((i+1:ℕ):ℝ), f t)≤f i := by
    intro i
    calc
      _ ≤ ∫ _ in (i:ℝ)..((i+1:ℕ):ℝ), f i :=
        intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ i)
          (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (by
            intro t ht
            exact hmono (mem_Ici.mpr (Nat.cast_nonneg i)) (mem_Ici.mpr ((Nat.cast_nonneg i).trans ht.1)) ht.1)
      _ = _ := by simp
  have hl : ∀ i : ℕ, f ((i+1:ℕ):ℝ)≤(∫ t in (i:ℝ)..((i+1:ℕ):ℝ), f t) := by
    intro i
    calc
      _ = (∫ _ in (i:ℝ)..((i+1:ℕ):ℝ), f ((i+1:ℕ):ℝ)) := by simp
      _ ≤ _ :=
        intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ i)
          (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) (by
            intro t ht
            exact hmono (mem_Ici.mpr ((Nat.cast_nonneg i).trans ht.1)) (mem_Ici.mpr (Nat.cast_nonneg _)) ht.2)
  have hh := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=fun i:ℕ=>(i:ℝ))
    (n:=N) (fun _ _ => hf.intervalIntegrable _ _)
  simp only [Nat.cast_zero] at hh
  rw [←hh]
  have hU := Finset.sum_le_sum (s:=Finset.range N) (fun i _=>hu i)
  have hL := Finset.sum_le_sum (s:=Finset.range N) (fun i _=>hl i)
  have ht : (∑ i∈Finset.range N, f i)-(∑ i∈Finset.range N, f ((i+1:ℕ):ℝ)) =
      f 0 - f N := by
    clear hh hU hL
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hU)]
  linarith

 
theorem angular_slice_discrepancy {Y C d : ℝ} (hY : 0≤Y) (hC : 0<C) (hd : 0<d)
    (shift : ℕ→ℝ) (N : ℕ) :
    |(∑ b∈Finset.range N, ((countFiber (d*(b:ℝ)/C) (sliceTop Y (d*b)) (shift b)).card:ℝ)) -
      (∫ b in 0..(N:ℝ), max 0 (sliceTop Y (d*b) - d*b/C))| ≤ (N:ℝ)+Real.sqrt Y := by
  let f (b : ℝ) := max 0 (sliceTop Y (d*b)-d*b/C)
  let c (b : ℕ) := ((countFiber (d*(b:ℝ)/C) (sliceTop Y (d*b)) (shift b)).card:ℝ)
  have hf : Continuous f := by unfold f sliceTop; fun_prop
  have hm : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact sliceLength_antitone hY hC (mem_Ici.mpr (mul_nonneg hd.le hx))
      (mem_Ici.mpr (mul_nonneg hd.le hy)) (mul_le_mul_of_nonneg_left hxy hd.le)
  have ht := antitone_integral_sum f hf hm N
  have hf0 : f 0=Real.sqrt Y := by simp [f,sliceTop,Real.sqrt_nonneg]
  have hp : 0≤f N := le_max_left _ _
  have he : |(∑ b∈Finset.range N,c b)-(∑ b∈Finset.range N,f b)|≤(N:ℝ) := by
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ b∈Finset.range N,|c b-f b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b∈Finset.range N,(1:ℝ) := by
        exact Finset.sum_le_sum (fun b _=>countFiber_err _ _ _)
      _ = _ := by simp
  change |(∑ b∈Finset.range N,c b) - (∫ t in 0..(N:ℝ), f t)|≤_
  rw [show (∑ b∈Finset.range N,c b) - (∫ t in 0..(N:ℝ), f t) =
    ((∑ b∈Finset.range N,c b)-(∑ b∈Finset.range N,f b))+
    ((∑ b∈Finset.range N,f b)-(∫ t in 0..(N:ℝ), f t)) by ring]
  exact (abs_add_le _ _).trans (add_le_add he (ht.trans (by linarith)))

theorem slice_cutoff {Y C B : ℝ} (hY : 0≤Y) (hC : 0<C) (hB : C*Real.sqrt Y≤B) (shift : ℝ) :
    countFiber (B/C) (sliceTop Y B) shift=∅ ∧ max 0 (sliceTop Y B-B/C)=0 := by
  have hB0 : 0≤B := (mul_nonneg hC.le (Real.sqrt_nonneg _)).trans hB
  have h₁ := sliceTop_antitone hY (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hB0) hB0
  have h₂ : Real.sqrt Y≤B/C := (le_div_iff₀ hC).mpr (by simpa [mul_comm] using hB)
  have hne : sliceTop Y B≤B/C := by
    apply le_trans _ h₂
    simpa [sliceTop] using h₁
  refine ⟨?_,max_eq_left (sub_nonpos.mpr hne)⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hlo,hup⟩:=mem_countFiber.mp hi
  exact (not_lt_of_ge hne) (hlo.trans_le hup)

end GoldbachDot.HinzMitsuiSectorDiscrepancy

end

section
namespace GoldbachDot.HinzMitsuiModes
open GoldenTypeI HinzVaughan HinzMitsuiAngle
open scoped Classical

noncomputable def phase (k : ℤ) (t : ℝ) : ℂ :=
    Complex.exp ((2*(Real.pi : ℂ)*Complex.I) * (k : ℂ) * (t : ℂ))

theorem phase_add (k : ℤ) (t u : ℝ) : phase k (t+u)=phase k t*phase k u := by
  unfold phase
  rw [←Complex.exp_add,Complex.ofReal_add,mul_add]

theorem phase_int (k j : ℤ) : phase k j=1 := by
  unfold phase
  rw [Complex.ofReal_intCast,← Complex.exp_int_mul_two_pi_mul_I (k*j)]
  congr 1
  push_cast
  ring

theorem phase_norm (k : ℤ) (t : ℝ) : ‖phase k t‖=1 := by
  have hh : (2*(Real.pi : ℂ)*Complex.I) * (k : ℂ) * (t : ℂ) =
      ((2*Real.pi*(k:ℝ)*t:ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [phase,hh,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero]

noncomputable def canonicalGenerator {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) (hJ : J≠⊥) : GI :=
  Classical.choose (existsUnique_angular_generator ht hn hr J hJ).exists

theorem canonical_spec {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) (hJ : J≠⊥) :
    let a := canonicalGenerator ht hn hr J hJ
    Ideal.span ({a} : Set GI)=J ∧ (0<σ r a ∧ 0<σ s a) ∧ rawAngle r s a ∈ Set.Ico 0 1 :=
  Classical.choose_spec (existsUnique_angular_generator ht hn hr J hJ).exists

 

noncomputable def idealMode {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (J : Ideal GI) : ℂ :=
  if hJ : J≠⊥ then phase k (rawAngle r s (canonicalGenerator ht hn hr J hJ)) else 0

theorem idealMode_generator {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {a : GI} {J : Ideal GI} (ha : 0<σ r a ∧ 0<σ s a)
    (hJ : Ideal.span ({a} : Set GI)=J) :
    idealMode ht hn hr k J=phase k (rawAngle r s a) := by
  have hj : J≠⊥ := by
    rw [←hJ]
    intro he
    obtain rfl := Ideal.span_singleton_eq_bot.mp he
    simp [σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] at ha
  rw [idealMode,dite_eq_left hj]
  obtain ⟨i,hi,he⟩ := positive_generators_related ht hn hr ha
    (canonical_spec ht hn hr J hj).2.1 (hJ.trans (canonical_spec ht hn hr J hj).1.symm)
  rw [he,phase_add,phase_int,mul_one]

theorem idealMode_norm {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (J : Ideal GI) (hJ : J≠⊥) : ‖idealMode ht hn hr k J‖=1 := by
  simp [idealMode,hJ,phase_norm]

theorem idealMode_mul {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (J K : Ideal GI) :
    idealMode ht hn hr k (J*K)=idealMode ht hn hr k J*idealMode ht hn hr k K := by
  by_cases hJ : J=⊥
  · subst J; simp [idealMode]
  by_cases hK : K=⊥
  · subst K; simp [idealMode]
  obtain ⟨a,ha,har,has,_,_⟩ := positive_balanced_ideal_generator ht hn hr J hJ
  obtain ⟨b,hb,hbr,hbs,_,_⟩ := positive_balanced_ideal_generator ht hn hr K hK
  have hJK : Ideal.span ({a*b} : Set GI)=J*K := by rw [←ha,←hb,Ideal.span_singleton_mul_span_singleton]
  rw [idealMode_generator ht hn hr k (mul_pos_both ht hn ⟨har,has⟩ ⟨hbr,hbs⟩) hJK,
    idealMode_generator ht hn hr k ⟨har,has⟩ ha,idealMode_generator ht hn hr k ⟨hbr,hbs⟩ hb,
    rawAngle_mul ht hn ⟨har,has⟩ ⟨hbr,hbs⟩,phase_add]

theorem idealMode_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ) :
    idealMode ht hn hr k ⊤=1 := by
  have hp (x : ℝ) : σ x (1 : GI)=1 := by simp [σ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [idealMode_generator ht hn hr k (a:=1)
    (by simp [hp]) (by exact Ideal.span_singleton_one),rawAngle,hp,hp,sub_self,zero_div,phase]
  simp

theorem phase_eq_one_iff {k : ℤ} {t : ℝ} :
    phase k t=1 ↔ ∃ j : ℤ, (k:ℝ)*t=j := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨j,?_⟩
    have h' := congrArg Complex.im hj
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,
      Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one] at h'
    have hp := Real.pi_pos
    nlinarith
  · rintro ⟨j,hj⟩
    unfold phase
    rw [← Complex.exp_int_mul_two_pi_mul_I j]
    congr 1
    have h' : (k:ℂ)*(t:ℂ)=j := by exact_mod_cast hj
    linear_combination (2*(Real.pi:ℂ)*Complex.I)*h'

 

theorem small_positive_angle {r s δ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hδ : 0<δ) : ∃ a : GI, (0<σ r a ∧ 0<σ s a) ∧ 0<rawAngle r s a ∧ rawAngle r s a<δ := by
  have hrs : 0<r-s := by linarith
  have hlog : 0<2*Real.log (r^2) := by
    have : 1<r^2 := by nlinarith
    have := Real.log_pos this
    positivity
  let D := 2*Real.log (r^2)
  have hD : 0<D := hlog
  obtain ⟨n,hn'⟩ := exists_nat_gt ((r-s)/(D*δ)-s)
  let a : GI := ⟨n,1⟩
  have he (t : ℝ) : σ t a=(n:ℝ)+t := by simp [σ,a]
  have hlo : (r-s)/(D*δ)<(n:ℝ)+s := by linarith
  have hs : 0<(n:ℝ)+s := (div_pos hrs (mul_pos hD hδ)).trans hlo
  have ht' : (n:ℝ)+s<(n:ℝ)+r := by linarith
  have hx := hs.trans ht'
  have hupper : Real.log ((n:ℝ)+r) - Real.log ((n:ℝ)+s) < D*δ := by
    rw [← Real.log_div hx.ne' hs.ne']
    have hll := Real.log_le_sub_one_of_pos (div_pos hx hs)
    refine hll.trans_lt ?_
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hs]
    have hh := (div_lt_iff₀ (mul_pos hD hδ)).mp hlo
    nlinarith
  refine ⟨a,by simp [he,hx,hs],?_⟩
  unfold rawAngle
  rw [he r,he s]
  exact ⟨div_pos (sub_pos.mpr (Real.log_lt_log hs ht')) hD,
    (div_lt_iff₀ hD).mpr (by rwa [mul_comm])⟩

theorem idealMode_nontrivial {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) : ∃ J : Ideal GI, J≠⊥ ∧ idealMode ht hn hr k J≠1 := by
  have hk' : (k:ℝ)≠0 := by exact_mod_cast hk
  obtain ⟨a,ha,hpos,hsm⟩ := small_positive_angle ht hn hr (inv_pos.mpr (abs_pos.mpr hk'))
  refine ⟨Ideal.span ({a} : Set GI),?_,?_⟩
  · intro he
    obtain rfl := Ideal.span_singleton_eq_bot.mp he
    simp [σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] at ha
  rw [idealMode_generator ht hn hr k ha rfl]
  intro hh
  obtain ⟨j,hj⟩ := phase_eq_one_iff.mp hh
  have h₁ : |(j:ℝ)|<1 := by
    rw [←hj,abs_mul,abs_of_pos hpos]
    rw [←one_div] at hsm
    simpa [mul_comm] using ((lt_div_iff₀ (abs_pos.mpr hk')).mp hsm)
  have h₂ : j≠0 := by
    rintro rfl
    exact mul_ne_zero hk' hpos.ne' (by simpa using hj)
  have hx : (1:ℤ)≤|j| := by
    rcases lt_or_gt_of_ne h₂ with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hy : (1:ℝ)≤|(j:ℝ)| := by exact_mod_cast hx
  linarith

theorem phase_double (k : ℤ) (t : ℝ) : (phase k t)^2 = phase (2*k) t := by
  rw [pow_two,phase,phase,←Complex.exp_add]
  congr 1
  push_cast
  ring

 

theorem idealMode_not_quadratic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) : ∃ J : Ideal GI, J≠⊥ ∧ (idealMode ht hn hr k J)^2≠1 := by
  obtain ⟨J,hJ,hne⟩ := idealMode_nontrivial ht hn hr (k:=2*k) (by omega)
  refine ⟨J,hJ,?_⟩
  simpa only [idealMode,dite_eq_left hJ,phase_double] using hne

end GoldbachDot.HinzMitsuiModes

end

section
namespace GoldbachDot.HinzDivisorMoment
open HinzVaughan HinzMobius HinzDivisorEnergy GoldenTypeI
open scoped Classical BigOperators
abbrev Id := Ideal GI
noncomputable def bounded (X : ℝ) : Finset Id :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S:=GI) ⌊X⌋₊).toFinset).filter (· ≠ ⊥)

theorem mem_bounded {X : ℝ} (hX : 0 ≤ X) {i : Id} :
    i∈bounded X ↔ i≠⊥ ∧ normI i ≤ X := by
  simp only [bounded,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  rw [Nat.le_floor_iff hX,Ideal.absNorm_eq_natCard]
  exact and_comm

theorem normI_le_of_dvd {a b : Id} (hb : b≠⊥) (h : a∣b) : normI a≤normI b := by
  dsimp only [normI]
  simp only [←Ideal.absNorm_eq_natCard,Nat.cast_le]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb)) (map_dvd Ideal.absNorm h)

noncomputable def divs (i : Id) := (bounded (normI i)).filter (· ∣ i)
theorem mem_divs {i a : Id} (hi : i≠⊥) : a∈divs i ↔ a∣i := by
  rw [divs,Finset.mem_filter,mem_bounded (zero_le_one.trans (normI_ge_one hi))]
  refine ⟨fun h=>h.2,fun h=>⟨⟨?_,normI_le_of_dvd hi h⟩,h⟩⟩
  rintro rfl; exact hi (zero_dvd_iff.mp h)

theorem card_real {r s X : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr : 1<r)
    (hX : 0<X) (S : Finset Id) (hS : ∀ i∈S, i≠⊥ ∧ normI i≤X) :
    (S.card:ℝ) ≤ 3*X+1 := by
  have h : (S.card:ℝ) ≤ (⌊3*X⌋₊:ℝ)+1 := by
    exact_mod_cast nonzero_ideal_count_le htr hnm hr hX S hS
  linarith [Nat.floor_le (show 0≤3*X by linarith)]

 
theorem harmonic_dyadic {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr : 1<r)
    (k : ℕ) (S : Finset Id) (hS : ∀ i∈S, i≠⊥ ∧ normI i ≤ (2:ℝ)^k) :
    ∑ i∈S,(normI i)⁻¹ ≤ 8*((k:ℝ)+1) := by
  induction k generalizing S with
  | zero =>
    have hc := card_real htr hnm hr (by norm_num : (0:ℝ)<1) S (by simpa using hS)
    calc
      _ ≤ ∑ _i∈S,(1:ℝ) := Finset.sum_le_sum (fun i hi=>inv_le_one_of_one_le₀ (normI_ge_one (hS i hi).1))
      _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul,mul_one,Nat.cast_zero]; linarith
  | succ k ih =>
    let M := (2:ℝ)^k
    have hm : 1≤M := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have hp : 0<M := zero_lt_one.trans_le hm
    let P (i : Id) := normI i ≤ M
    let T := S.filter fun i=>¬P i
    have hc : (T.card:ℝ)≤3*(M*2)+1 := card_real htr hnm hr (by positivity) T (by
      intro i hi; simpa [M,pow_succ] using hS i (Finset.mem_filter.mp hi).1)
    have htail : ∑ i∈T,(normI i)⁻¹ ≤ 8 := by
      calc
        _ ≤ ∑ _i∈T,M⁻¹ := Finset.sum_le_sum (by
          intro i hi; exact inv_anti₀ hp (le_of_not_ge (Finset.mem_filter.mp hi).2))
        _ = (T.card:ℝ)/M := by simp [div_eq_mul_inv]
        _ ≤ _ := (div_le_iff₀ hp).mpr (by linarith)
    have hhead := ih (S.filter P) (by
      intro i hi; exact ⟨(hS i (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
    rw [←Finset.sum_filter_add_sum_filter_not S P]
    change _ + (∑ i∈T,(normI i)⁻¹) ≤ _
    push_cast; linarith

theorem harmonic_ideal {r s X : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (S : Finset Id) (hS : ∀ i∈S, i≠⊥ ∧ normI i≤X) :
    ∑ i∈S,(normI i)⁻¹ ≤ 8*(3+1/Real.log 2)*(1+Real.log X) := by
  obtain ⟨k,hk,hk'⟩ := choose_dyadic_depth X hX
  have h := harmonic_dyadic htr hnm hr k S (by
    intro i hi; exact ⟨(hS i hi).1,(hS i hi).2.trans hk.le⟩)
  linarith

 

theorem ideal_box_pack {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hW : 0<W) (hH : 0<H) (J : Id) (hJ : J≠⊥) (S : Finset GI)
    (hS : ∀ z∈S, z∈J ∧ 0≤σ r z ∧ σ r z≤W ∧ 0≤σ s z ∧ σ s z≤H) :
    S.card ≤ ⌊W*H/normI J⌋₊+1 := by
  obtain ⟨d,hd⟩ := (inferInstance : J.IsPrincipal).principal
  change J=Ideal.span ({d}:Set GI) at hd
  have hd0 : d≠0 := by rintro rfl; exact hJ (hd.trans Ideal.span_singleton_zero)
  obtain ⟨q,hq,hrq,hsq,harea,_,_⟩ := balanced_modulus_associate htr hnm hr1 hW hH hd0
  have hqJ : Ideal.span ({q}:Set GI)=J := hq.trans hd.symm
  let f (z : GI) := if h : q∣z then h.choose else 0
  have hf {z} (hz : z∈S) : z=q*f z := by
    have hdv := Ideal.mem_span_singleton.mp (hqJ ▸ (hS z hz).1)
    simpa only [f,dite_eq_left hdv] using hdv.choose_spec
  have hinj : Set.InjOn f S := by intro a ha b hb he; rw [hf ha,hf hb,he]
  have hr : r*r=1+r := by linear_combination r*htr-hnm
  have hs : s*s=1+s := by linear_combination s*htr-hnm
  have hcap := rectangle_pack (L:=0) (V:=0) htr hnm (div_pos hW hrq).le (div_pos hH hsq) (S.image f) (by
    intro v hv; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    have hz' := (hS z hz).2
    rw [hf hz,σ_mul hr,σ_mul hs] at hz'
    simp only [zero_add,le_div_iff₀ hrq,le_div_iff₀ hsq]
    exact ⟨nonneg_of_mul_nonneg_right hz'.1 hrq, by linarith [hz'.2.1],
      nonneg_of_mul_nonneg_right hz'.2.2.1 hsq, by linarith [hz'.2.2.2]⟩)
  rw [Finset.card_image_of_injOn hinj,harea] at hcap
  simpa only [normI,hd,GoldenModulus.GMod] using hcap

abbrev Triple := Id×Id×Id
noncomputable def joinCode (v : Id×Id) : Triple :=
  let g := v.1⊔v.2
  (g,quotI v.1 g,quotI v.2 g)
def prod₃ (h : Triple) := h.1*h.2.1*h.2.2

theorem code_rec (a b : Id) : a=(joinCode (a,b)).1*(joinCode (a,b)).2.1 ∧
    b=(joinCode (a,b)).1*(joinCode (a,b)).2.2 :=
  ⟨quotI_spec le_sup_left,quotI_spec le_sup_right⟩

theorem code_injective : Function.Injective joinCode := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  exact Prod.ext (by rw [(code_rec a b).1,(code_rec c d).1,he])
    (by rw [(code_rec a b).2,(code_rec c d).2,he])

theorem code_prod {i a b : Id} (hi : i≠⊥) (ha : a∣i) (hb : b∣i) :
    prod₃ (joinCode (a,b)) ∣ i := by
  let g := a⊔b
  let x := quotI a g
  let y := quotI b g
  have h0 : a≠0 := by rintro rfl; exact hi (zero_dvd_iff.mp ha)
  have hg0 : g≠0 := by
    intro h; exact h0 (le_bot_iff.mp (show a≤⊥ from (show a≤g from le_sup_left).trans h.le))
  have hax : a = g*x := quotI_spec le_sup_left
  have hby : b = g*y := quotI_spec le_sup_right
  have he : a⊓b = g*x*y := mul_left_cancel₀ hg0 (calc
    g*(a⊓b) = a*b := Ideal.sup_mul_inf a b
    _ = g*(g*x*y) := by rw [hax,hby]; ring)
  change g*x*y∣i
  rw [←he]
  exact Ideal.dvd_iff_le.mpr (le_inf (Ideal.dvd_iff_le.mp ha) (Ideal.dvd_iff_le.mp hb))

def prin (z : GI) : Id := Ideal.span ({z}:Set GI)
theorem prin_ne {z : GI} (hz : z≠0) : prin z≠⊥ := by
  exact mt Ideal.span_singleton_eq_bot.mp hz

theorem norm_prin {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) {z : GI}
    (hrz : 0≤σ r z) (hsz : 0≤σ s z) : normI (prin z)=σ r z*σ s z := by
  rw [normI,prin,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
    σ_norm htr hnm,abs_of_nonneg (mul_nonneg hrz hsz)]

def triples (B : Finset Id) := B.product (B.product B)
theorem tau2_charge {z : GI} (hz : z≠0) {X : ℝ} (hX : 0≤X) (hzX : normI (prin z)≤X) :
    (((divs (prin z)).card : ℝ)^2) ≤
    ∑ v∈triples (bounded X), if z∈prod₃ v then (1:ℝ) else 0 := by
  let D := divs (prin z)
  let B := bounded X
  let P := (triples B).filter (fun v=>z∈prod₃ v)
  have maps : Set.MapsTo joinCode (D.product D) P := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hdiv := code_prod (prin_ne hz) ((mem_divs (prin_ne hz)).mp ha) ((mem_divs (prin_ne hz)).mp hb)
    let v := joinCode (a,b)
    have hdx (j : Id) (hj : j∣prod₃ v) : j∈B := by
      have hd := dvd_trans hj hdiv
      have hj0 : j≠0 := by rintro rfl; exact prin_ne hz (zero_dvd_iff.mp hd)
      exact (mem_bounded hX).mpr ⟨hj0,(normI_le_of_dvd (prin_ne hz) hd).trans hzX⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hdx v.1 ?_,Finset.mem_product.mpr ⟨hdx v.2.1 ?_,hdx v.2.2 ?_⟩⟩,
      (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdiv)⟩
    · exact ⟨v.2.1*v.2.2,by simp [prod₃,mul_assoc]⟩
    · exact ⟨v.1*v.2.2,by simp [prod₃,mul_comm,mul_left_comm]⟩
    · exact ⟨v.1*v.2.1,by simp [prod₃,mul_comm]⟩
  have hcard := Finset.card_le_card_of_injOn joinCode maps code_injective.injOn
  change (D ×ˢ D).card ≤ P.card at hcard
  rw [Finset.card_product] at hcard
  rw [Finset.sum_boole]
  change (D.card:ℝ)^2 ≤ (P.card:ℝ)
  rw [sq]
  exact_mod_cast hcard


theorem triple_reciprocal (B : Finset Id) :
    (∑ v∈triples B,(normI (prod₃ v))⁻¹) = (∑ i∈B,(normI i)⁻¹)^3 := by
  change (∑ v∈B ×ˢ (B ×ˢ B),_) = _
  simp_rw [Finset.sum_product]
  simp only [prod₃,normI_mul,mul_inv_rev]
  rw [show (∑ i∈B,(normI i)⁻¹)^3 =
    (∑ i∈B,(normI i)⁻¹)*((∑ i∈B,(normI i)⁻¹)*(∑ i∈B,(normI i)⁻¹)) by ring]
  simp only [Finset.sum_mul, Finset.mul_sum]

 


theorem tau2_element_box {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (S : Finset GI)
    (hS : ∀ z∈S, z≠0 ∧ 0≤σ r z ∧ σ r z≤W ∧ 0≤σ s z ∧ σ s z≤H) :
    (∑ z∈S,((divs (prin z)).card : ℝ)^2) ≤
      2*(W*H)*(8*(3+1/Real.log 2)*(1+Real.log (W*H)))^3 := by
  let X := W*H
  let B := bounded X
  have hx : 0<X := mul_pos hW hH
  have hNx {z} (hz : z∈S) : normI (prin z) ≤ X := by
    have H := hS z hz
    rw [norm_prin htr hnm H.2.1 H.2.2.2.1]
    exact mul_le_mul H.2.2.1 H.2.2.2.2 H.2.2.2.1 hW.le
  have Hmass (v : Triple) (hv : v∈triples B) :
      (∑ z∈S, if z∈prod₃ v then (1:ℝ) else 0) ≤ 2*X*(normI (prod₃ v))⁻¹ := by
    let A := prod₃ v
    let T := S.filter (fun z=>z∈A)
    have hv1 := Finset.mem_product.mp hv
    have hv2 := Finset.mem_product.mp hv1.2
    have HA : A≠0 := mul_ne_zero (mul_ne_zero ((mem_bounded hx.le).mp hv1.1).1
      ((mem_bounded hx.le).mp hv2.1).1) ((mem_bounded hx.le).mp hv2.2).1
    have hAp : 0<normI A := zero_lt_one.trans_le (normI_ge_one HA)
    rw [Finset.sum_boole]
    change (T.card:ℝ) ≤ 2*X*(normI A)⁻¹
    by_cases hne : T.Nonempty
    · obtain ⟨w,hw⟩ := hne
      obtain ⟨hwS,hwA⟩ := Finset.mem_filter.mp hw
      have hd : A∣prin w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hwA)
      have hN := (normI_le_of_dvd (prin_ne (hS w hwS).1) hd).trans (hNx hwS)
      have hcap := ideal_box_pack htr hnm hr1 hW hH A HA T (by
        intro z hz; obtain ⟨hzS,hzA⟩ := Finset.mem_filter.mp hz
        exact ⟨hzA,(hS z hzS).2⟩)
      have hreal : (T.card:ℝ) ≤ (⌊X/normI A⌋₊:ℝ)+1 := by exact_mod_cast hcap
      have hf := Nat.floor_le (show 0≤X/normI A from div_nonneg hx.le hAp.le)
      have hu : 1≤X/normI A := (one_le_div hAp).mpr hN
      rw [←div_eq_mul_inv,mul_div_assoc]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
  have hsum := harmonic_ideal htr hnm hr1 hX B (fun _ hi=>(mem_bounded hx.le).mp hi)
  calc
    _ ≤ ∑ z∈S,∑ v∈triples B, if z∈prod₃ v then (1:ℝ) else 0 :=
      Finset.sum_le_sum (fun z hz=>tau2_charge (hS z hz).1 hx.le (hNx hz))
    _ = ∑ v∈triples B,∑ z∈S,if z∈prod₃ v then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ v∈triples B,2*X*(normI (prod₃ v))⁻¹ := Finset.sum_le_sum Hmass
    _ = 2*X*(∑ i∈B,(normI i)⁻¹)^3 := by rw [←Finset.mul_sum,triple_reciprocal]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun i hi=>
      inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded hx.le).mp hi).1))) hsum 3)
      (by positivity)
end GoldbachDot.HinzDivisorMoment

end

section
namespace GoldbachDot.HinzMitsuiSectorIdeals
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
open HinzMitsuiSectorFibers HinzMitsuiSectorDiscrepancy
open scoped Classical BigOperators Interval
open Set MeasureTheory

 
noncomputable def sectorIdeals (r s Y v : ℝ) : Finset (Ideal GI) :=
  (bounded Y).filter (fun J => ∃ a : GI, prin a=J ∧ (0<σ r a ∧ 0<σ s a) ∧
    rawAngle r s a∈Ico 0 1 ∧ rawAngle r s a<v)

noncomputable def sectorSlope (r v : ℝ) := Real.exp (2*Real.log (r^2)*v)-1

theorem slope_pos {r v : ℝ} (hr : 1<r) (hv : 0<v) : 0<sectorSlope r v := by
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have h := Real.exp_lt_exp.mpr (show 0<2*Real.log (r^2)*v by positivity)
  simpa [sectorSlope,Real.exp_zero,sub_pos] using h

noncomputable def sectorFiber (r s Y v : ℝ) (b : ℕ) : Finset ℤ :=
  countFiber ((r-s)*b/(sectorSlope r v)) (sliceTop Y ((r-s)*b)) (s*b)

theorem pos_of_fiber {r s Y v : ℝ} (ht : r+s=1) (hr : 1<r) (hv : 0<v)
    {b : ℕ} {a : ℤ} (ha : a∈sectorFiber r s Y v b) :
    let w : GI := ⟨a,b⟩
    0<σ r w ∧ 0<σ s w := by
  obtain ⟨hl,hu⟩ := mem_countFiber.mp ha
  have hB : 0≤(r-s)*(b:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hp : 0<(a:ℝ)+s*b := (div_nonneg hB (slope_pos hr hv).le).trans_lt hl
  have hq : (a:ℝ)+s*b≤(a:ℝ)+r*b := by nlinarith only [hB]
  constructor
  · simpa [σ,mul_comm] using hp.trans_le hq
  · simpa [σ,mul_comm] using hp

 

theorem sector_card_eq {r s Y v : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 0≤Y) (hv : 0<v) (hv1 : v≤1) (N : ℕ)
    (hN : sectorSlope r v*Real.sqrt Y≤(r-s)*N) :
    (sectorIdeals r s Y v).card=∑ b∈Finset.range N,(sectorFiber r s Y v b).card := by
  let F := (Finset.range N).sigma (sectorFiber r s Y v)
  let w (p : Σ _ : ℕ, ℤ) : GI := ⟨p.2,p.1⟩
  have hd : 0<r-s := by linarith
  have hC : 0<sectorSlope r v := slope_pos hr hv
  have hmap (p : Σ _ : ℕ, ℤ) (hp : p∈F) :
      prin (w p)∈sectorIdeals r s Y v := by
    obtain ⟨hb,ha⟩ := Finset.mem_sigma.mp hp
    have hp0 := pos_of_fiber ht hr hv ha
    change 0<σ r (w p) ∧ 0<σ s (w p) at hp0
    have he := (fiber_iff ht hn hr hv hY hp0).mpr (by
      obtain ⟨hl,hu⟩ := mem_countFiber.mp ha
      simp only [w,Int.cast_natCast,σ]
      refine ⟨mul_nonneg hd.le (Nat.cast_nonneg _),?_,?_⟩
      · simpa [sectorSlope,mul_comm] using hl
      · simpa [mul_comm] using hu)
    have hpne : w p≠0 := by rintro he; simp [he,σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] at hp0
    refine Finset.mem_filter.mpr ⟨(mem_bounded hY).mpr ⟨prin_ne hpne,?_⟩,?_⟩
    · rw [norm_prin ht hn hp0.1.le hp0.2.le]; exact he.2
    · exact ⟨w p,rfl,hp0,⟨he.1.1,he.1.2.trans_le hv1⟩,he.1.2⟩
  have hinj (p : Σ _ : ℕ, ℤ) (hp : p∈F) (q : Σ _ : ℕ, ℤ) (hq : q∈F)
      (he : prin (w p)=prin (w q)) : p=q := by
    have hp0 : 0<σ r (w p) ∧ 0<σ s (w p) := pos_of_fiber ht hr hv (Finset.mem_sigma.mp hp).2
    have hq0 : 0<σ r (w q) ∧ 0<σ s (w q) := pos_of_fiber ht hr hv (Finset.mem_sigma.mp hq).2
    have hprops (z : Σ _ : ℕ, ℤ) (hz : z∈F) :
        rawAngle r s (w z)∈Ico 0 1 := by
      obtain ⟨hm,⟨a,ha,ha0,haa,_⟩⟩ := Finset.mem_filter.mp (hmap z hz)
      have hw := pos_of_fiber ht hr hv (Finset.mem_sigma.mp hz).2
      obtain ⟨hl,hu⟩ := mem_countFiber.mp (Finset.mem_sigma.mp hz).2
      have hhz := (fiber_iff ht hn hr hv hY hw).mpr (by
        simp only [w,Int.cast_natCast,σ]
        exact ⟨mul_nonneg hd.le (Nat.cast_nonneg _),by simpa [sectorSlope,mul_comm] using hl,
          by simpa [mul_comm] using hu⟩)
      exact ⟨hhz.1.1,hhz.1.2.trans_le hv1⟩
    have hne : prin (w p)≠⊥ := ((mem_bounded hY).mp (Finset.mem_filter.mp (hmap p hp)).1).1
    have hw := (existsUnique_angular_generator ht hn hr (prin (w p)) hne).unique
      ⟨rfl,hp0,hprops p hp⟩ ⟨he.symm,hq0,hprops q hq⟩
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    have h₁ : a=b := congrArg QuadraticAlgebra.re hw
    have h₂ : (i:ℤ)=j := congrArg QuadraticAlgebra.im hw
    have h₃ : i=j := by exact_mod_cast h₂
    subst j; subst b; rfl
  have hsurj (J : Ideal GI) (hJ : J∈sectorIdeals r s Y v) :
      ∃ p∈F, prin (w p)=J := by
    obtain ⟨hB,a,ha,ha0,ha1,hav⟩ := Finset.mem_filter.mp hJ
    have hnJ := ((mem_bounded hY).mp hB).2
    rw [←ha,norm_prin ht hn ha0.1.le ha0.2.le] at hnJ
    obtain ⟨hl,hm,hu⟩ := (fiber_iff ht hn hr hv hY ha0).mp ⟨⟨ha1.1,hav⟩,hnJ⟩
    have hbi : 0≤a.im := by
      by_contra! h
      have hh : (a.im:ℝ)<0 := by exact_mod_cast h
      linarith [mul_neg_of_pos_of_neg hd hh]
    let b := a.im.toNat
    have hb : (b:ℤ)=a.im := Int.toNat_of_nonneg hbi
    have hb' : (b:ℝ)=a.im := by exact_mod_cast hb
    have hf : a.re ∈ sectorFiber r s Y v b := by
      apply mem_countFiber.mpr
      change (r-s)*(b:ℝ)/sectorSlope r v < (a.re:ℝ)+s*b ∧
        (a.re:ℝ)+s*b ≤ sliceTop Y ((r-s)*(b:ℝ))
      rw [hb']; exact ⟨by simpa [sectorSlope,σ,mul_comm] using hm,by simpa [σ,mul_comm] using hu⟩
    have hbN : b<N := by
      by_contra! hh
      have h' : sectorSlope r v*Real.sqrt Y≤(r-s)*(b:ℝ) :=
        hN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hd.le)
      rw [sectorFiber,(slice_cutoff hY hC h' (s*b)).1] at hf
      exact Finset.notMem_empty a.re hf
    refine ⟨⟨b,a.re⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hbN,hf⟩,?_⟩
    have he : w ⟨b,a.re⟩=a := by
      apply QuadraticAlgebra.ext
      · rfl
      · exact hb
    simpa only [he] using ha
  have hc:=Finset.card_nbij (fun p=>prin (w p)) hmap hinj hsurj
  simpa [F,Finset.card_sigma] using hc.symm

end GoldbachDot.HinzMitsuiSectorIdeals

end

section
namespace GoldbachDot.HinzMitsuiSectorArea
open HinzMitsuiSectorFibers HinzMitsuiSectorDiscrepancy
open scoped Interval BigOperators
open Set MeasureTheory

noncomputable def param (Y t : ℝ) := Real.sqrt Y*(Real.exp t-Real.exp (-t))
noncomputable def speed (Y t : ℝ) := Real.sqrt Y*(Real.exp t+Real.exp (-t))

theorem param_zero (Y : ℝ) : param Y 0 = 0 := by simp [param]
theorem param_deriv (Y t : ℝ) : HasDerivAt (param Y) (speed Y t) t := by
  have h : HasDerivAt (fun x : ℝ=>Real.exp (-x)) (-(Real.exp (-t))) t := by
    simpa using (hasDerivAt_id t).neg.exp
  change HasDerivAt (fun x=> Real.sqrt Y*(Real.exp x-Real.exp (-x))) _ t
  simpa [speed] using ((Real.hasDerivAt_exp t).sub h).const_mul (Real.sqrt Y)

theorem param_monotone (Y : ℝ) : Monotone (param Y) := by
  intro x y h
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact sub_le_sub (Real.exp_le_exp.mpr h) (Real.exp_le_exp.mpr (neg_le_neg h))

theorem param_endpoint (Y t : ℝ) :
    param Y t=(Real.exp (2*t)-1)*Real.sqrt Y/Real.exp t := by
  rw [param,Real.exp_neg,show 2*t=t+t by ring,Real.exp_add]
  field_simp
  <;> ring

theorem top_param {Y : ℝ} (hY : 0≤Y) (t : ℝ) :
    sliceTop Y (param Y t)=Real.sqrt Y*Real.exp (-t) := by
  let a := Real.sqrt Y
  let E := Real.exp t
  have hE : 0<E := Real.exp_pos _
  have hs : 0≤a*(E+E⁻¹)/2 := by positivity
  have hsq : Y+(a*(E-E⁻¹)/2)^2=(a*(E+E⁻¹)/2)^2 := by
    rw [show Y=a^2 from (Real.sq_sqrt hY).symm]
    field_simp
    <;> ring
  change Real.sqrt (Y+(a*(E-Real.exp (-t))/2)^2)-a*(E-Real.exp (-t))/2 =
    a*Real.exp (-t)
  rw [Real.exp_neg]
  change Real.sqrt (Y+(a*(E-E⁻¹)/2)^2)-a*(E-E⁻¹)/2=a*E⁻¹
  rw [hsq,Real.sqrt_sq hs]
  ring

noncomputable def rawLength (Y C B : ℝ) := sliceTop Y B-B/C

 
theorem integral_slice_area {Y d T U : ℝ} (hY : 0<Y) (hd : 0<d) (hT : 0<T)
    (hU : (Real.exp (2*T)-1)*Real.sqrt Y≤d*U) :
    let C := Real.exp (2*T)-1
    (∫ b in 0..U,max 0 (rawLength Y C (d*b))) = Y*T/d := by
  dsimp only
  let C := Real.exp (2*T)-1
  let B := param Y T
  let g (x : ℝ) := max 0 (rawLength Y C x)
  have hE : 1<Real.exp T := by simpa using Real.exp_lt_exp.mpr hT
  have hC : 0<C := by
    have h := Real.exp_lt_exp.mpr (by linarith : 0<2*T)
    simpa [C,sub_pos] using h
  have hB : 0≤B := by
    have h := param_monotone Y hT.le
    rwa [param_zero] at h
  have hB_le : B≤d*U := calc
    B = C*Real.sqrt Y/Real.exp T := param_endpoint Y T
    _ ≤ C*Real.sqrt Y := by
      exact (div_le_iff₀ (Real.exp_pos T)).mpr (le_mul_of_one_le_right
        (mul_nonneg hC.le (Real.sqrt_nonneg Y)) hE.le)
    _ ≤ _ := hU
  have hB_eq : sliceTop Y B=B/C := by
    change sliceTop Y (param Y T) = param Y T / C
    rw [top_param hY.le,param_endpoint,Real.exp_neg]
    change Real.sqrt Y*(Real.exp T)⁻¹ = (C*Real.sqrt Y / Real.exp T)/C
    field_simp
  have hG : Continuous g := by unfold g rawLength sliceTop; fun_prop
  have hpos (x : ℝ) (hx : 0≤x) (hxB : x≤B) : 0≤rawLength Y C x := by
    unfold rawLength
    have htop := sliceTop_antitone hY.le (mem_Ici.mpr hx) (mem_Ici.mpr hB) hxB
    rw [hB_eq] at htop
    exact sub_nonneg.mpr ((div_le_div_of_nonneg_right hxB hC.le).trans htop)
  have hzero (x : ℝ) (hx : B≤x) : g x=0 := by
    have htop := sliceTop_antitone hY.le (mem_Ici.mpr hB) (mem_Ici.mpr (hB.trans hx)) hx
    rw [hB_eq] at htop
    exact max_eq_left (sub_nonpos.mpr (htop.trans (div_le_div_of_nonneg_right hx hC.le)))
  have hcap : (∫ x in 0..d*U,g x) = ∫ x in 0..B,g x := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable 0 B) (hG.intervalIntegrable B (d*U))]
    have hv : (∫ x in B..d*U,g x)=0 := by
      rw [←intervalIntegral.integral_zero]
      exact intervalIntegral.integral_congr fun x hx => hzero x ((uIcc_of_le hB_le ▸ hx).1)
    rw [hv,add_zero]
  have hchange := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=T) (f:=param Y) (f':=speed Y) (g:=g)
    (fun t _=>param_deriv Y t) (by unfold speed; fun_prop) hG
  rw [param_zero] at hchange
  change (∫ t in 0..T, g (param Y t)*speed Y t)=∫ x in 0..B,g x at hchange
  let F (t : ℝ) := Y*t - (Y/2)*Real.exp (-(2*t)) - (param Y t)^2/(2*C)
  have hF (t : ℝ) (ht : t∈uIcc 0 T) :
      HasDerivAt F (g (param Y t)*speed Y t) t := by
    have ht' : t∈Icc 0 T := uIcc_of_le hT.le ▸ ht
    have hx : 0≤param Y t := by simpa [param_zero] using param_monotone Y ht'.1
    have hxB : param Y t≤B := param_monotone Y ht'.2
    have eDer : HasDerivAt (fun z:ℝ=>Real.exp (-(2*z))) ((-2)*Real.exp (-(2*t))) t := by
      simpa [neg_mul,mul_comm] using ((hasDerivAt_id t).const_mul (-2:ℝ)).exp
    have hD := (((hasDerivAt_id t).const_mul Y).sub (eDer.const_mul (Y/2))).sub
      (((param_deriv Y t).pow 2).div_const (2*C))
    convert hD using 1
    · funext z; rfl
    · rw [show g (param Y t)=rawLength Y C (param Y t) from max_eq_right (hpos _ hx hxB)]
      rw [rawLength,top_param hY.le]
      have hprod : (Real.sqrt Y*Real.exp (-t))*speed Y t = Y+Y*Real.exp (-(2*t)) := by
        unfold speed
        have hex : Real.exp (-t)*Real.exp t=1 := by rw [←Real.exp_add]; simp
        have hxx : Real.exp (-t)*Real.exp (-t)=Real.exp (-(2*t)) := by rw [←Real.exp_add]; congr 1; ring
        calc
          _ = (Real.sqrt Y)^2*(Real.exp (-t)*Real.exp t+Real.exp (-t)*Real.exp (-t)) := by ring
          _ = _ := by rw [hex,hxx,Real.sq_sqrt hY.le]; ring
      rw [sub_mul,hprod]
      field_simp
      <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((show Continuous (fun t=>g (param Y t)*speed Y t) by unfold speed param; fun_prop).intervalIntegrable _ _)
  have hend : B^2/C=Y*(1-Real.exp (-(2*T))) := by
    rw [show B=C*Real.sqrt Y/Real.exp T from param_endpoint Y T]
    have hex : Real.exp (2*T)=Real.exp T*Real.exp T := by rw [show 2*T=T+T by ring,Real.exp_add]
    rw [Real.exp_neg,hex]
    have heY := Real.sq_sqrt hY.le
    unfold C
    rw [hex]
    field_simp
    nlinarith only [heY]
  have hval : F T-F 0=Y*T := by
    have ha : B^2/(2*C)=Y*(1-Real.exp (-(2*T)))/2 := by
      calc
        _= (B^2/C)/2 := by ring
        _=_ := by rw [hend]
    dsimp only [F]
    rw [param_zero]
    change Y*T-Y/2*Real.exp (-(2*T))-B^2/(2*C)-
      (Y*0-Y/2*Real.exp (-(2*0))-0^2/(2*C))=Y*T
    rw [ha]
    simp
    <;> ring
  change (∫ b in 0..U,g (d*b))=_
  rw [intervalIntegral.integral_comp_mul_left g hd.ne',mul_zero,hcap,←hchange,hFTC,hval]
  simp [div_eq_mul_inv,mul_comm]

end GoldbachDot.HinzMitsuiSectorArea

end
