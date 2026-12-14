import Mathlib
import Conjectures.Goldbach.Anon06Mobius.Sieve

-- Remove short arcs around rationals, leaving at least half the horizontal period.
noncomputable section
open MeasureTheory ModularGroup UpperHalfPlane ModularForm Finset
open scoped Modular MatrixGroups Real ModularForm
namespace DeltaHeight

def arc (t : ℝ) (c d : ℕ) : Set ℝ :=
  Set.Ioc 0 1 ∩ Set.Icc (((d:ℝ)-1/(8*t))/c) ((d+1/(8*t))/c)

def bad (t : ℝ) : Set ℝ :=
  ⋃ c ∈ Icc 1 ⌊t⌋₊, ⋃ d ∈ range (c+1), arc t c d

def good (t : ℝ) := Set.Ioc 0 1 \ bad t

lemma measurable_good (t : ℝ) : MeasurableSet (good t) := by
  unfold good bad arc
  exact measurableSet_Ioc.diff (MeasurableSet.biUnion (Set.to_countable _)
    fun i _ => MeasurableSet.biUnion (Set.to_countable _)
      fun j _ => measurableSet_Ioc.inter measurableSet_Icc)

lemma good_measure {t : ℝ} (ht : 1 ≤ t) : 1/2 ≤ volume.real (good t) := by
  have ht' : 0 < t := by linarith
  have hsub : bad t ⊆ Set.Ioc (0:ℝ) 1 := by
    simp only [bad,Set.iUnion_subset_iff]
    exact fun _ _ _ _ => Set.inter_subset_left
  have hm : volume.real (bad t) ≤ 1/2 := by
    unfold bad
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 1/(2*t)) ?_).trans ?_
    · intro c hc
      have hc' : (1:ℝ) ≤ c := by exact_mod_cast (mem_Icc.mp hc).1
      have hc0 : (0:ℝ) < c := by linarith
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ => 1/(4*t*c)) ?_).trans ?_
      · intro d _
        unfold arc
        refine (measureReal_mono Set.inter_subset_right (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
        rw [Real.volume_real_Icc,max_le_iff]
        constructor
        · exact le_of_eq (by field_simp; ring)
        · positivity
      · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
        field_simp
        linarith
    · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      field_simp
      linarith [Nat.floor_le ht'.le]
  have hx := le_measureReal_sdiff (s₁ := Set.Ioc (0:ℝ) 1)
    (measure_ne_top_of_subset hsub (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top : volume (Set.Ioc (0:ℝ) 1) ≠ ⊤))
  rw [Real.volume_real_Ioc_of_le zero_le_one] at hx
  exact le_trans (by linarith) hx

lemma safe {t x : ℝ} (ht : 1 ≤ t) (hx : x ∈ good t) (c d : ℤ) (hc : c ≠ 0)
    (hs : |(c:ℝ)| ≤ t) : 1/(8*t) ≤ |(c:ℝ)*x + d| := by
  by_contra! h
  have ht' : 0 < t := by linarith
  have hcx : |(c:ℝ)| = (c.natAbs:ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
  have hdx : |(d:ℝ)| = (d.natAbs:ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
  have hh : |(c.natAbs:ℝ)*x - d.natAbs| < 1/(8*t) := by
    have h1 := abs_abs_sub_abs_le ((c:ℝ)*x) (-(d:ℝ))
    rw [sub_neg_eq_add,abs_neg,abs_mul,abs_of_pos hx.1.1,hcx,hdx] at h1
    exact h1.trans_lt h
  obtain ⟨ha,hb⟩ := abs_lt.mp hh
  have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
  have hc0 : (0:ℝ) < c.natAbs := Nat.cast_pos.mpr hc1
  have hdc : d.natAbs ≤ c.natAbs := by
    by_contra! hlt
    have hlt' : (c.natAbs:ℝ)+1 ≤ d.natAbs := by exact_mod_cast hlt
    have hi : 1/(8*t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [mul_le_of_le_one_right hc0.le hx.1.2]
  apply hx.2
  unfold bad
  refine Set.mem_iUnion₂.mpr ⟨c.natAbs,mem_Icc.mpr ⟨hc1,Nat.le_floor (hcx ▸ hs)⟩,
    Set.mem_iUnion₂.mpr ⟨d.natAbs,mem_range.mpr (Nat.lt_succ_of_le hdc),hx.1,?_⟩⟩
  exact ⟨(div_le_iff₀ hc0).mpr (by linarith),(le_div_iff₀ hc0).mpr (by linarith)⟩

lemma height {x y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hx : x ∈ good (1/√y)) (z : ℍ) (hz : z.re = x) (hi : z.im = y) (g : SL(2,ℤ)) :
    (g • z).im ≤ 64 := by
  have hr : 0 < √y := by positivity
  have hs : √y ≤ 1 := Real.sqrt_le_one.mpr hy1
  have ht : 1 ≤ 1/√y := (le_div_iff₀ hr).mpr (by linarith)
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  rw [show Complex.normSq ((g 1 0) * (z:ℂ) + (g 1 1)) =
      ((g 1 0) * z.re + (g 1 1)) ^ 2 + (g 1 0) ^ 2 * z.im ^ 2 by
        simp [Complex.normSq_apply]; ring, hz, hi]
  suffices h : y ≤ 64 * (((g 1 0:ℤ) * x + (g 1 1))^2 + (g 1 0:ℤ)^2 * y^2) by
    exact (div_le_iff₀ (by linarith)).mpr h
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := Matrix.GeneralLinearGroup.d_ne_zero_of_c_eq_zero (R := ℤ) (g := g) hc
    have h1 : (1:ℝ) ≤ (g 1 1:ℝ)^2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hd)
    simp only [hc, Int.cast_zero,zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0),add_zero]
    linarith
  rcases le_or_gt |(g 1 0:ℝ)| (1/√y) with h|h
  · have h1 := safe ht hx _ (g 1 1) hc h
    rw [show 1/(8*(1/√y)) = √y/8 by field_simp] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, Real.sq_sqrt hy.le, sq_abs] at h2
    nlinarith only [h2, mul_nonneg (sq_nonneg (g 1 0:ℝ)) (sq_nonneg y)]
  · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ((div_lt_iff₀ hr).mp h).le 2
    rw [mul_pow,sq_abs,Real.sq_sqrt hy.le] at hh
    nlinarith only [mul_le_mul_of_nonneg_right hh hy.le,hy,sq_nonneg ((g 1 0:ℝ)*x+g 1 1)]

def energy (z : ℍ) := ‖(CuspForm.discriminant z)‖^2 * z.im^12
lemma energy_pos (z : ℍ) : 0 < energy z := by
  have hp : 0 < ‖CuspForm.discriminant z‖ := norm_pos_iff.mpr (discriminant_ne_zero z)
  unfold energy
  positivity

lemma compact : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ truncatedFundamentalDomain 64, c ≤ energy z := by
  have hne : (truncatedFundamentalDomain 64).Nonempty := ⟨I,I_mem_fd,by norm_num⟩
  have hcont : Continuous energy := by unfold energy; fun_prop
  obtain ⟨z,hz,hmin⟩ := (isCompact_truncatedFundamentalDomain 64).exists_isMinOn hne hcont.continuousOn
  exact ⟨energy z,energy_pos z,fun _ hw => hmin hw⟩

lemma invariant (z : ℍ) (g : SL(2,ℤ)) : energy (g • z) = energy z := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g,rfl⟩
  have h := SlashInvariantFormClass.norm_petersson_smul (τ := z)
    (f := CuspForm.discriminant) (f' := CuspForm.discriminant) hg
  simpa [energy, petersson, sq, abs_of_pos (im_pos _), sl_moeb] using h

def line (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ :=
  ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩

lemma int_lower : ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, ∀ hy : 0 < y, y ≤ 1 →
    c / y^12 ≤ ∫ x in (0:ℝ)..1, ‖CuspForm.discriminant (line y hy x)‖^2 := by
  obtain ⟨c,hc,hm⟩ := compact
  refine ⟨c/2,by positivity,?_⟩
  intro y hy hy1
  let t := 1/√y
  have ht : 1 ≤ t := (le_div_iff₀ (by positivity : 0 < √y)).mpr
    (by simpa using Real.sqrt_le_one.mpr hy1)
  let f (x : ℝ) := ‖CuspForm.discriminant (line y hy x)‖^2
  have hlin : Continuous (line y hy) := by
    rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
    exact Complex.continuous_ofReal.add continuous_const
  have hD : Continuous (CuspForm.discriminant : ℍ → ℂ) := by fun_prop
  have hf : Continuous f := ((hD.comp hlin).norm).pow 2
  have hint : IntegrableOn f (Set.Ioc 0 1) volume := hf.integrableOn_Ioc (a := 0) (b := 1)
  have hsub : good t ⊆ Set.Ioc (0:ℝ) 1 := Set.sdiff_subset
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = 1/2 * (c/y^12) := by ring
    _ ≤ volume.real (good t) * (c/y^12) := mul_le_mul_of_nonneg_right (good_measure ht) (by positivity)
    _ = ∫ _ in good t, c/y^12 := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ x in good t, f x := by
      refine setIntegral_mono_on (integrableOn_const
        (measure_ne_top_of_subset hsub (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)))
        (hint.mono_set hsub) (measurable_good t) ?_
      intro x hx
      let z := line y hy x
      have hi : z.im = y := by simp [z,line]
      obtain ⟨g,hg⟩ := exists_smul_mem_fd z
      have hh := hm (g • z) ⟨hg,height hy hy1 hx z (by simp [z,line]) hi g⟩
      rw [invariant,energy,hi] at hh
      exact (div_le_iff₀ (by positivity)).mpr hh
    _ ≤ _ := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hsub hx)

end DeltaHeight
end

-- Parseval at heights y and y/2 gives a lower bound for finite sums. Then sum by parts.
noncomputable section
open MeasureTheory ModularGroup UpperHalfPlane ModularForm Finset Filter DeltaMean DeltaTransfer
open scoped Modular MatrixGroups Real ModularForm
namespace DeltaHeight

def E (y : ℝ) (hy : 0 < y) := ∫ x in (0:ℝ)..1, ‖CuspForm.discriminant (line y hy x)‖^2

lemma int_upper : ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ, ∀ hy : 0 < y, E y hy ≤ B / y^12 := by
  obtain ⟨B,hB⟩ := CuspFormClass.petersson_bounded_left 12 𝒮ℒ CuspForm.discriminant CuspForm.discriminant
  have hb (z : ℍ) : energy z ≤ B := by
    simpa [energy,petersson,sq,abs_of_pos (im_pos _)] using hB z
  refine ⟨B,(energy_pos I).trans_le (hb I),?_⟩
  intro y hy
  have hlin : Continuous (line y hy) := by
    rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
    exact Complex.continuous_ofReal.add continuous_const
  have hD : Continuous (CuspForm.discriminant : ℍ → ℂ) := by fun_prop
  have hf := ((hD.comp hlin).norm).pow 2
  unfold E
  refine le_trans (b := ∫ _ in (0:ℝ)..1, B/y^12)
    (intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _) intervalIntegrable_const ?_)
    (by simp)
  intro x _
  rw [le_div_iff₀ (by positivity)]
  simpa [energy,line] using hb (line y hy x)

def u (n : ℕ) := ‖DeltaProof.t n‖ ^ 2

lemma series (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => u n * Real.exp (-(4 * π * n * y))) (E y hy) := by
  have h := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
    (ModularFormClass.holo CuspForm.discriminant) (ModularFormClass.bdd_at_infty CuspForm.discriminant) hy
  simp only [inv_one,one_mul,div_one] at h
  exact h

lemma u_zero : u 0 = 0 := by
  have h : DeltaProof.t 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  simp [u,h]

lemma ueq (n : ℕ) (hn : 0 < n) : u n = (tau n : ℝ)^2 := by
  unfold u
  rw [DeltaProof.tpoly n hn,Complex.norm_intCast,sq_abs]
  rfl

lemma weighted_bound (y : ℝ) (hy : 0 < y) (N : ℕ) :
    E y hy ≤ (∑ n ∈ Icc 1 N, (tau n : ℝ)^2) +
      Real.exp (-(2*π*N*y)) * E (y/2) (by positivity) := by
  let f := fun n : ℕ => if n ∈ Icc 1 N then (tau n : ℝ)^2 else 0
  have hf : HasSum f (∑ n ∈ Icc 1 N, (tau n : ℝ)^2) := by
    have h : HasSum f (∑ n ∈ Icc 1 N, f n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
    exact (sum_congr rfl (fun n hn => show f n = (tau n : ℝ)^2 from ite_eq_left hn)) ▸ h
  refine hasSum_le ?_ (series y hy) (hf.add ((series (y/2) (by positivity)).mul_left _))
  intro n
  have hu : 0 ≤ u n := sq_nonneg _
  by_cases hn : n ∈ Icc 1 N
  · simp only [f,ite_eq_left hn]
    refine le_trans (mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))) ?_
    rw [← ueq n (mem_Icc.mp hn).1]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [f,ite_eq_right hn, zero_add]
    rcases n.eq_zero_or_pos with rfl|hpos
    · simp [u_zero]
    have hN : (N:ℝ) ≤ n := by simp only [mem_Icc] at hn; exact_mod_cast (by omega : N ≤ n)
    rw [mul_left_comm (Real.exp _),← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ π * y)])) hu

lemma partial_lower : ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    D * (N:ℝ)^12 ≤ ∑ n ∈ Icc 1 N, (tau n:ℝ)^2 := by
  obtain ⟨c,hc,h⟩ := int_lower
  obtain ⟨B,hB,hb⟩ := int_upper
  let A := 1 + B * 2^13 / c
  have hx : 0 < B*2^13/c := by positivity
  have ha : 0 < A := by unfold A; linarith
  have he : Real.exp (-(2*π*A)) * (B * 2^12) ≤ c/2 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have hp := Real.add_one_le_exp (2*π*A)
    have h1 : A ≤ Real.exp (2*π*A) := by nlinarith only [hp,ha,Real.pi_gt_three]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
    unfold A
    field_simp
    linarith
  refine ⟨c / (2*A^12),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with N hn
  have hn' : 0 < (N:ℝ) := ha.trans_le hn
  let y := A / N
  have hy : 0 < y := div_pos ha hn'
  have hlo : c / y^12 ≤ E y hy := h _ hy ((div_le_one hn').mpr hn)
  have hmain := weighted_bound y hy N
  have htail : Real.exp (-(2*π*N*y)) * E (y/2) (by positivity) ≤ (c/2)/y^12 := by
    rw [show 2*π*N*y = 2*π*A by unfold y; field_simp]
    refine (mul_le_mul_of_nonneg_left (hb _ (by positivity : 0 < y/2)) (Real.exp_pos _).le).trans ?_
    rw [show B / (y/2)^12 = B * 2^12 / y^12 by field_simp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (by positivity)
  rw [show c/(2*A^12)*(N:ℝ)^12 = (c/2)/y^12 by unfold y; field_simp]
  rw [show c/2/y^12 = c/y^12 / 2 by ring] at htail ⊢
  linarith only [hlo,hmain,htail]

lemma point_w {n : ℕ} (hn : 0 < n) : w n = (tau n:ℝ)^2 / (n:ℝ)^12 := by
  rw [w,normalized,div_div,← pow_succ]

lemma lower_all : ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ,
    D * (N:ℝ)^12 ≤ ∑ n ∈ Icc 1 N, (tau n:ℝ)^2 := by
  obtain ⟨c,hc,h⟩ := partial_lower
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨min c (1/((K:ℝ)+1)^12),by positivity,?_⟩
  intro N
  rcases le_or_gt K N with hle|hlt
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hK N hle)
  rcases N.eq_zero_or_pos with rfl|hn
  · simp
  have hx : (N:ℝ) ≤ K+1 := by exact_mod_cast (by omega : N ≤ K+1)
  have hx' := single_le_sum (f := fun n => (tau n:ℝ)^2) (fun n _ => sq_nonneg _)
    (mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ N from ⟨le_rfl,hn⟩))
  simp only [tau_one,Int.cast_one,one_pow] at hx'
  refine le_trans ?_ hx'
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact pow_le_pow_left₀ (by positivity) hx _

theorem lower : Lower := by
  obtain ⟨D,hD,hd⟩ := lower_all
  let s (N : ℕ) := ∑ n ∈ Icc 1 N, (tau n:ℝ)^2
  have main (N : ℕ) :
      D/2 * Real.log (N+1:ℝ) + s N / (N+1:ℝ)^12 ≤ ∑ n ∈ Icc 1 N, w n := by
    induction N with
    | zero => simp [s]
    | succ N ih =>
      have hi : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by ext; simp; omega
      have he : N+1 ∉ Icc 1 N := by simp
      have hs : s (N+1) = (tau (N+1):ℝ)^2 + s N := by unfold s; rw [hi,sum_insert he]
      rw [hi,sum_insert he,point_w (Nat.succ_pos N),Nat.cast_succ]
      let x := (N:ℝ)+1
      have hx : 1 ≤ x := by unfold x; simp
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x+1 := by linarith
      have hlog : Real.log (x+1) - Real.log x ≤ 1/x := by
        rw [← Real.log_div hx1.ne' hx0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hx1 hx0)).trans_eq ?_
        field_simp
        ring
      have hlow : D ≤ s (N+1)/x^12 := by
        rw [le_div_iff₀ (by positivity)]
        simpa only [Nat.cast_succ] using hd (N+1)
      have hnn : 0 ≤ s (N+1)/x^12 := hD.le.trans hlow
      have hq : x/(x+1) ≤ 1 := (div_le_one hx1).mpr (by linarith)
      have hr : s (N+1)/(x+1)^12 ≤ s (N+1)/x^12 * (x/(x+1)) := by
        refine le_trans (b := s (N+1)/x^12 * (x/(x+1))^12) ?_ ?_
        · exact le_of_eq (by field_simp)
        · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) hq (by decide)) hnn
      have hdiff : D/2 * (Real.log (x+1) - Real.log x) ≤ s (N+1)/x^12 * (1-x/(x+1)) := by
        refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ D/2)).trans ?_
        rw [show D/2*(1/x) = D*(1/(2*x)) by ring]
        refine mul_le_mul hlow ?_ (by positivity) hnn
        field_simp
        linarith
      have hstep : D/2 * (Real.log (x+1) - Real.log x) + s (N+1)/(x+1)^12 ≤ s (N+1)/x^12 := by
        linarith only [hr,hdiff]
      rw [hs] at hstep
      rw [add_div ((↑(tau (N+1)):ℝ)^2) (s N) (x^12)] at hstep
      unfold x at hstep
      rw [hs]
      linarith only [ih,hstep]
  refine ⟨D/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hs : 0 ≤ s N := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (main N)
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith)) (by positivity))
    (by positivity)

end DeltaHeight
end
