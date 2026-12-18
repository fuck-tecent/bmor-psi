import Mathlib

open MeasureTheory
open scoped Classical

private def hit (p : ℕ) (a d t : ℝ) := ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d
private noncomputable def pulse (p : ℕ) (a d t : ℝ) : ℝ :=
  if hit p a d t then 1 else 0

private lemma countHits (p q : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (a b d x : ℝ) (hd : 0 < d) :
    (∑ k ∈ Finset.range p, pulse q b d (x/p+(a+k)/p)) ≤ 2*d*p+1 := by
  let s := (Finset.range p).filter fun k : ℕ => hit q b d (x/p+(a+k)/p)
  have e : (∑ k ∈ Finset.range p, pulse q b d (x/p+(a+k)/p)) = s.card := by
    simp [pulse, s]
  rw [e]
  have h : ∀ k ∈ s, ∃ z : ℤ, |(q:ℝ)*(x/p+(a+k)/p)-b-z| ≤ d :=
    fun k hk => (Finset.mem_filter.mp hk).2
  choose! z hz using h
  let f := fun k : ℕ => (q:ℤ)*k-p*z k
  let c := p*b-q*(x+a)
  have P : (0:ℝ) < p := by exact_mod_cast hp
  have bound : s.card ≤ (Finset.Icc ⌈c-p*d⌉ ⌊c+p*d⌋).card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      have hh := abs_le.mp (hz k hk)
      have eq : (p:ℝ)*(q*(x/p+(a+k)/p)-b-z k) = (f k:ℝ)-c := by
        dsimp [c, f]
        push_cast
        field_simp
        ring
      have h1 := mul_le_mul_of_nonneg_left hh.1 P.le
      have h2 := mul_le_mul_of_nonneg_left hh.2 P.le
      rw [eq] at h1 h2
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    · intro i hi j hj hij
      apply Nat.ModEq.eq_of_lt_of_lt _ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      apply Nat.ModEq.cancel_left_of_coprime hc
      rw [Nat.modEq_iff_dvd]
      refine ⟨z j - z i, ?_⟩
      push_cast
      dsimp [f] at hij
      linarith
  rw [Int.card_Icc] at bound
  apply le_trans (Nat.cast_le.mpr bound)
  by_cases hpos : 0 ≤ ⌊c+p*d⌋ + 1 - ⌈c-p*d⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
    push_cast
    linarith [Int.floor_le (c+p*d), Int.le_ceil (c-p*d)]
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
    positivity

private lemma measPulse (p : ℕ) (a d : ℝ) : Measurable (pulse p a d) := by
  have h : MeasurableSet {t | hit p a d t} := by
    unfold hit
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z => measurableSet_le (by fun_prop) measurable_const
  exact Measurable.ite h measurable_const measurable_const

private lemma perPulse (p : ℕ) (a d : ℝ) : Function.Periodic (pulse p a d) 1 := by
  intro x
  have he : hit p a d (x+1) ↔ hit p a d x := by
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z-p, ?_⟩
      push_cast
      convert hz using 2
      ring
    · rintro ⟨z,hz⟩
      refine ⟨z+p, ?_⟩
      push_cast
      convert hz using 2
      ring
  simp only [pulse, he]

private lemma splitMass (p : ℕ) (hp : 0 < p) (a : ℝ) (f : ℝ → ℝ)
    (per : Function.Periodic f 1) (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ 1)
    (d C : ℝ) (hd : 0 < d) (hu : d < 1/2)
    (hs : ∀ x ∈ Set.Icc (-1/2:ℝ) (1/2),
      (∑ k ∈ Finset.range p, f (x/p+(a+k)/p)) ≤
        (Set.Icc (-d) d).indicator (fun _ => C) x) :
    (p:ℝ) * (∫ t in Set.Icc (0:ℝ) 1, f t) ≤ 2*d*C := by
  have P : (0:ℝ) < p := by exact_mod_cast hp
  let u := fun k : ℕ => (-1/2:ℝ)/p+(a+k)/p
  let g := fun (k : ℕ) (x : ℝ) => f (x/p+(a+k)/p)
  have gi : ∀ k ∈ Finset.range p, IntervalIntegrable (g k) volume (-1/2) (1/2) := by
    intro k _
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    · exact (hf.comp (by fun_prop : Measurable fun x : ℝ => x/p+(a+k)/p)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by simpa only [norm_one] using hb (t/p+(a+k)/p)
  have fi : ∀ k < p, IntervalIntegrable f volume (u k) (u (k+1)) := by
    intro k _
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by simpa only [norm_one] using hb t
  have eq : (∫ x in (-1/2:ℝ)..1/2, ∑ k ∈ Finset.range p, g k x) =
      (p:ℝ) * (∫ t in Set.Icc (0:ℝ) 1, f t) := by
    rw [intervalIntegral.integral_finsetSum gi, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have he := per.intervalIntegral_add_eq 0 (u 0)
    rw [zero_add, show u 0 + 1 = u p by simp [u]; field_simp; ring] at he
    rw [he, ← intervalIntegral.sum_integral_adjacent_intervals fi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [g]
    rw [intervalIntegral.integral_comp_div_add f P.ne', smul_eq_mul,
      show (1/2:ℝ)/p+(a+k)/p = u (k+1) by simp [u]; ring]
  let v := (Set.Icc (-d) d).indicator (fun _ => C)
  have vi : IntervalIntegrable v volume (-1/2) (1/2) := by
    apply (intervalIntegrable_const (c := C)).mono_fun
    · exact (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by simp [v, Set.indicator]; split <;> simp
  have si := IntervalIntegrable.sum _ gi
  rw [show (∑ k ∈ Finset.range p, g k) = (fun x => ∑ k ∈ Finset.range p, g k x) by funext x; rw [Finset.sum_apply]] at si
  rw [← eq]
  refine (intervalIntegral.integral_mono_on (by norm_num) si vi hs).trans_eq ?_
  have sub : Set.Icc (-d) d ⊆ Set.Ioc (-1/2:ℝ) (1/2) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  dsimp [v]
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right sub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -d ≤ d), intervalIntegral.integral_const,
    smul_eq_mul]
  ring

private lemma insidePulse (p k : ℕ) (hp : 0 < p) (a d x : ℝ)
    (hu : d < 1/2) (hx : x ∈ Set.Icc (-1/2:ℝ) (1/2))
    (h : hit p a d (x/p+(a+k)/p)) : x ∈ Set.Icc (-d) d := by
  obtain ⟨z,hz⟩ := h
  have P : (0:ℝ) < p := by exact_mod_cast hp
  rw [show (p:ℝ)*(x/p+(a+k)/p)-a-z = x-((z-(k:ℤ):ℤ):ℝ) by
    push_cast; field_simp; ring] at hz
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  have lo : (-1:ℤ) < z-k := by
    exact_mod_cast (show (-1:ℝ) < ((z-(k:ℤ):ℤ):ℝ) by linarith [hx.1])
  have hi : z-k < (1:ℤ) := by
    exact_mod_cast (show ((z-(k:ℤ):ℤ):ℝ) < 1 by linarith [hx.2])
  rw [show z-(k:ℤ) = 0 by omega, Int.cast_zero, sub_zero] at hz
  exact abs_le.mp hz

theorem Conjectures.Goldbach.Gs08JointMass : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ d : ℝ, 0 < d → d < 1/2 → ∀ p q : ℕ, 0 < p → Nat.Coprime p q → ∀ a ∈ Set.Ico (0:ℝ) 1, ∀ b : ℝ, (∫ t in (Set.Icc (0:ℝ) 1), I p a d t * I q b d t) ≤ 2*d*(2*d+1/p)) := by
  intro H I d hd hu p q hp hc a _ b
  have P : (0:ℝ) < p := by exact_mod_cast hp
  let f := fun t => pulse p a d t * pulse q b d t
  have per : Function.Periodic f 1 := fun t => by
    dsimp [f]
    rw [perPulse p a d t, perPulse q b d t]
  have hb : ∀ t, ‖f t‖ ≤ 1 := by
    intro t
    unfold f pulse
    split_ifs <;> simp
  apply le_of_mul_le_mul_left _ P
  rw [show (p:ℝ)*(2*d*(2*d+1/p)) = 2*d*(2*d*p+1) by field_simp]
  refine splitMass p hp a f per ((measPulse p a d).mul (measPulse q b d)) hb d _ hd hu ?_
  intro x hx
  by_cases h : x ∈ Set.Icc (-d) d
  · rw [Set.indicator_of_mem h]
    refine le_trans (Finset.sum_le_sum ?_) (countHits p q hp hc a b d x hd)
    intro k _
    unfold f pulse
    split_ifs <;> norm_num
  · rw [Set.indicator_of_notMem h]
    apply le_of_eq
    refine Finset.sum_eq_zero fun k _ => ?_
    have hn := mt (insidePulse p k hp a d x hu hx) h
    simp [f, pulse, hn]
