import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Conjectures.TriangleLogSaving.Fa2.Summability

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.TriangleLogSaving.Fa2

noncomputable def JFn (A B : ℕ) (H : ℝ) : ℝ :=
  let g : ℝ := Nat.gcd A B
  let t := Int.fract (H / g)
  g ^ 2 / ((A : ℝ) * B) * t * (1 - t)

noncomputable def KFn (d e : ℕ) (H : ℝ) : ℝ :=
  let R := Finset.Icc 1 ⌊H ^ 2⌋₊
  ∑ r ∈ R, ∑ s ∈ R, muFn r * muFn s * JFn (d * r ^ 2) (e * s ^ 2) H

noncomputable def fDiff (A : ℕ) (H x : ℝ) : ℝ :=
  Int.fract (x / (A : ℝ)) - Int.fract ((x + H) / (A : ℝ))

lemma fract_add_int_eq (x : ℝ) (k : ℤ) : Int.fract (x + (k : ℝ)) = Int.fract x := by
  rw [Int.fract, Int.fract, Int.floor_add_intCast, Int.cast_add]
  ring

lemma measurable_int_fract : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (measurable_from_top.comp (Monotone.measurable fun _ _ h => Int.floor_mono h))
  exact measurable_id.sub hfl

lemma ae_ne_real (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ x ≠ c} = {c} := by ext x; simp
  rw [hset]
  exact measure_singleton c

lemma fDiff_periodic (A : ℕ) (H : ℝ) : Function.Periodic (fDiff A H) (A : ℝ) := by
  intro x
  unfold fDiff
  by_cases hA : A = 0
  · subst hA; simp
  · have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA
    have h1 : (x + (A : ℝ)) / (A : ℝ) = x / (A : ℝ) + ((1 : ℤ) : ℝ) := by
      push_cast; field_simp
    have h2 : (x + (A : ℝ) + H) / (A : ℝ) = (x + H) / (A : ℝ) + ((1 : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [h1, h2, fract_add_int_eq, fract_add_int_eq]

lemma fDiff_measurable (A : ℕ) (H : ℝ) : Measurable (fDiff A H) := by
  unfold fDiff
  exact (measurable_int_fract.comp (measurable_id.div_const _)).sub
    (measurable_int_fract.comp ((measurable_id.add_const _).div_const _))

lemma fDiff_abs_le_one (A : ℕ) (H x : ℝ) : |fDiff A H x| ≤ 1 := by
  unfold fDiff
  have h1 := Int.fract_nonneg (x / (A : ℝ))
  have h2 := Int.fract_lt_one (x / (A : ℝ))
  have h3 := Int.fract_nonneg ((x + H) / (A : ℝ))
  have h4 := Int.fract_lt_one ((x + H) / (A : ℝ))
  rw [abs_le]
  constructor <;> linarith

lemma intervalIntegrable_fDiff (A : ℕ) (H a b : ℝ) :
    IntervalIntegrable (fDiff A H) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ))
    intervalIntegrable_const (fDiff_measurable A H).aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using fDiff_abs_le_one A H x

lemma intervalIntegrable_fDiff_mul (A B : ℕ) (H a b : ℝ) :
    IntervalIntegrable (fun x => fDiff A H x * fDiff B H x) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ))
    intervalIntegrable_const
    ((fDiff_measurable A H).mul (fDiff_measurable B H)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  have hA := fDiff_abs_le_one A H x
  have hB := fDiff_abs_le_one B H x
  nlinarith [abs_nonneg (fDiff A H x), abs_nonneg (fDiff B H x)]

lemma sum_fract_div_eq {m : ℕ} (hm : 0 < m) (y : ℝ) :
    ∑ r ∈ Finset.range m, Int.fract (((r : ℝ) + y) / (m : ℝ)) =
    (∑ s ∈ Finset.range m, (s : ℝ) / (m : ℝ)) + Int.fract y := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  set k : ℤ := ⌊y⌋
  set f : ℝ := Int.fract y
  have hy : y = (k : ℝ) + f := by
    dsimp [k, f]; linarith [Int.fract_add_floor y]
  have hf0 : 0 ≤ f := Int.fract_nonneg y
  have hf1 : f < 1 := Int.fract_lt_one y
  let σ : ℕ → ℕ := fun r => (((r : ℤ) + k) % (m : ℤ)).toNat
  have hσ_mem : ∀ r ∈ Finset.range m, σ r ∈ Finset.range m := by
    intro r _
    rw [Finset.mem_range]
    dsimp [σ]
    have hnn : 0 ≤ ((r : ℤ) + k) % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_z)
    have hlt : ((r : ℤ) + k) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hm_z
    omega
  have hσ_inj : ∀ r1 ∈ Finset.range m, ∀ r2 ∈ Finset.range m, σ r1 = σ r2 → r1 = r2 := by
    intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_range] at hr1 hr2
    have hnn1 : 0 ≤ ((r1 : ℤ) + k) % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_z)
    have hnn2 : 0 ≤ ((r2 : ℤ) + k) % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_z)
    have hmod : ((r1 : ℤ) + k) % (m : ℤ) = ((r2 : ℤ) + k) % (m : ℤ) := by
      dsimp [σ] at heq
      omega
    have hdvd : (m : ℤ) ∣ ((r2 : ℤ) - (r1 : ℤ)) := by
      have h := Int.ModEq.dvd (show ((r1 : ℤ) + k) ≡ ((r2 : ℤ) + k) [ZMOD (m : ℤ)] from hmod)
      have hsub : ((r2 : ℤ) + k) - ((r1 : ℤ) + k) = (r2 : ℤ) - (r1 : ℤ) := by ring
      rwa [hsub] at h
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      have habs : (m : ℤ) ≤ |(m : ℤ) * q| := by
        rw [abs_mul, abs_of_pos hm_z]
        have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
        nlinarith
      rw [← hq] at habs
      have hlt : |(r2 : ℤ) - (r1 : ℤ)| < (m : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      omega
    rw [hq0, mul_zero] at hq
    omega
  have hσ_surj : ∀ s ∈ Finset.range m, ∃ r, ∃ (_ : r ∈ Finset.range m), σ r = s := by
    intro s hs
    rw [Finset.mem_range] at hs
    let r : ℕ := (((s : ℤ) - k) % (m : ℤ)).toNat
    have hnn : 0 ≤ ((s : ℤ) - k) % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_z)
    have hlt : ((s : ℤ) - k) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hm_z
    refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [σ, r]
    have hr_cast : ((((s : ℤ) - k) % (m : ℤ)).toNat : ℤ) = ((s : ℤ) - k) % (m : ℤ) :=
      Int.toNat_of_nonneg hnn
    rw [hr_cast]
    have hmod : (((s : ℤ) - k) % (m : ℤ) + k) % (m : ℤ) = (s : ℤ) % (m : ℤ) := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      ring_nf
    rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast s
  have hterm : ∀ r ∈ Finset.range m,
      Int.fract (((r : ℝ) + y) / (m : ℝ)) = ((σ r : ℝ) + f) / (m : ℝ) := by
    intro r _
    set q : ℤ := ((r : ℤ) + k) / (m : ℤ)
    set rem : ℤ := ((r : ℤ) + k) % (m : ℤ)
    have hnn : 0 ≤ rem := Int.emod_nonneg _ (ne_of_gt hm_z)
    have hlt : rem < (m : ℤ) := Int.emod_lt_of_pos _ hm_z
    have hdiv : (r : ℤ) + k = (m : ℤ) * q + rem :=
      (Int.mul_ediv_add_emod ((r : ℤ) + k) (m : ℤ)).symm
    have hσ_eq : (σ r : ℝ) = (rem : ℝ) := by
      dsimp [σ]
      exact_mod_cast Int.toNat_of_nonneg hnn
    have harg : ((r : ℝ) + y) / (m : ℝ) = ((σ r : ℝ) + f) / (m : ℝ) + (q : ℝ) := by
      rw [hy, hσ_eq]
      have hcast : (r : ℝ) + (k : ℝ) = (m : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv
      field_simp [ne_of_gt hm_r]
      linarith
    rw [harg, fract_add_int_eq]
    refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
    rw [div_lt_one hm_r]
    have hrem_le : (rem : ℝ) ≤ (m : ℝ) - 1 := by
      have : rem ≤ (m : ℤ) - 1 := by omega
      exact_mod_cast this
    rw [hσ_eq]
    linarith
  calc
    ∑ r ∈ Finset.range m, Int.fract (((r : ℝ) + y) / (m : ℝ))
      = ∑ r ∈ Finset.range m, ((σ r : ℝ) + f) / (m : ℝ) := Finset.sum_congr rfl hterm
    _ = ∑ s ∈ Finset.range m, ((s : ℝ) + f) / (m : ℝ) :=
        Finset.sum_bij (fun r _ => σ r) hσ_mem hσ_inj hσ_surj (fun _ _ => rfl)
    _ = ∑ s ∈ Finset.range m, ((s : ℝ) / (m : ℝ) + f / (m : ℝ)) := by
        refine Finset.sum_congr rfl fun s _ => add_div _ _ _
    _ = (∑ s ∈ Finset.range m, (s : ℝ) / (m : ℝ)) + (m : ℝ) * (f / (m : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (∑ s ∈ Finset.range m, (s : ℝ) / (m : ℝ)) + f := by
        congr 1; field_simp [ne_of_gt hm_r]

lemma sum_fDiff_shift {g m : ℕ} (hg : 0 < g) (hm : 0 < m) (H u : ℝ) :
    ∑ r ∈ Finset.range m, fDiff (g * m) H ((r : ℝ) * (g : ℝ) + u) =
    Int.fract (u / (g : ℝ)) - Int.fract ((u + H) / (g : ℝ)) := by
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : ∀ r ∈ Finset.range m,
      fDiff (g * m) H ((r : ℝ) * (g : ℝ) + u) =
      Int.fract (((r : ℝ) + u / (g : ℝ)) / (m : ℝ)) -
      Int.fract (((r : ℝ) + (u + H) / (g : ℝ)) / (m : ℝ)) := by
    intro r _
    unfold fDiff
    rw [Nat.cast_mul]
    have ha : ((r : ℝ) * (g : ℝ) + u) / ((g : ℝ) * (m : ℝ)) = ((r : ℝ) + u / (g : ℝ)) / (m : ℝ) := by
      field_simp [ne_of_gt hg_r, ne_of_gt hm_r]
    have hb : ((r : ℝ) * (g : ℝ) + u + H) / ((g : ℝ) * (m : ℝ)) =
        ((r : ℝ) + (u + H) / (g : ℝ)) / (m : ℝ) := by
      field_simp [ne_of_gt hg_r, ne_of_gt hm_r]; ring
    rw [ha, hb]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
      sum_fract_div_eq hm (u / (g : ℝ)), sum_fract_div_eq hm ((u + H) / (g : ℝ))]
  ring

lemma integral_fract_diff_sq (u : ℝ) :
    ∫ s in (0 : ℝ)..1, (Int.fract s - Int.fract (s + u)) ^ 2 =
    Int.fract u * (1 - Int.fract u) := by
  set t : ℝ := Int.fract u
  have ht0 : 0 ≤ t := Int.fract_nonneg u
  have ht1 : t < 1 := Int.fract_lt_one u
  have hrew : ∀ s : ℝ, Int.fract (s + u) = Int.fract (s + t) := by
    intro s
    have hu : s + u = (s + t) + ((⌊u⌋ : ℤ) : ℝ) := by
      dsimp [t]; linarith [Int.fract_add_floor u]
    rw [hu, fract_add_int_eq]
  simp_rw [hrew]
  have hint : IntervalIntegrable (fun s => (Int.fract s - Int.fract (s + t)) ^ 2) volume 0 1 := by
    have hmeas : Measurable (fun s : ℝ => (Int.fract s - Int.fract (s + t)) ^ 2) :=
      (measurable_int_fract.sub (measurable_int_fract.comp (measurable_id.add_const t))).pow_const 2
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      hmeas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := Int.fract_nonneg s
    have h2 := Int.fract_lt_one s
    have h3 := Int.fract_nonneg (s + t)
    have h4 := Int.fract_lt_one (s + t)
    have habs : |Int.fract s - Int.fract (s + t)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs (Int.fract s - Int.fract (s + t)), abs_nonneg (Int.fract s - Int.fract (s + t))]
  have hsub1 : Set.uIcc (0 : ℝ) (1 - t) ⊆ Set.uIcc 0 1 :=
    Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> linarith)
  have hsub2 : Set.uIcc (1 - t) (1 : ℝ) ⊆ Set.uIcc 0 1 :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> linarith) (by simp)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2)
  rw [← hsplit]
  have hleft : ∫ s in (0 : ℝ)..(1 - t), (Int.fract s - Int.fract (s + t)) ^ 2 = (1 - t) * t ^ 2 := by
    have hcongr : ∫ s in (0 : ℝ)..(1 - t), (Int.fract s - Int.fract (s + t)) ^ 2 =
        ∫ _s in (0 : ℝ)..(1 - t), t ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_real (1 - t)] with s hne hs
      rw [Set.uIoc_of_le (by linarith)] at hs
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hslt : s < 1 - t := lt_of_le_of_ne hs.2 hne
      have hs1 : s < 1 := by linarith
      rw [Int.fract_eq_self.mpr ⟨hs0, hs1⟩, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hright : ∫ s in (1 - t)..(1 : ℝ), (Int.fract s - Int.fract (s + t)) ^ 2 =
      t * (1 - t) ^ 2 := by
    have hcongr : ∫ s in (1 - t)..(1 : ℝ), (Int.fract s - Int.fract (s + t)) ^ 2 =
        ∫ _s in (1 - t)..(1 : ℝ), (1 - t) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_real (1 : ℝ)] with s hne hs
      rw [Set.uIoc_of_le (by linarith)] at hs
      have hlo : 1 - t < s := hs.1
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 hne
      have hst : Int.fract (s + t) = s + t - 1 := by
        have heq : s + t = (s + t - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [heq, fract_add_int_eq]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [Int.fract_eq_self.mpr ⟨hs0, hs1⟩, hst]
      ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hleft, hright]
  ring

lemma intervalIntegrable_finset_sum_local {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum_local {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    have hrest : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_local s f a b hrest), ih hrest]

lemma integral_split_nat_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (g : ℝ) (q : ℕ)
    (hint : ∀ k < q, IntervalIntegrable f volume ((k : ℝ) * g) (((k + 1 : ℕ) : ℝ) * g)) :
    ∫ x in (0 : ℝ)..((q : ℝ) * g), f x =
    ∫ u in (0 : ℝ)..g, ∑ k ∈ Finset.range q, f ((k : ℝ) * g + u) := by
  induction q with
  | zero => simp
  | succ n ih =>
    have hint_n : ∀ k < n, IntervalIntegrable f volume ((k : ℝ) * g) (((k + 1 : ℕ) : ℝ) * g) :=
      fun k hk => hint k (Nat.lt_succ_of_lt hk)
    have hint_last : IntervalIntegrable f volume ((n : ℝ) * g) (((n + 1 : ℕ) : ℝ) * g) :=
      hint n (Nat.lt_succ_self n)
    have hint_0n : IntervalIntegrable f volume 0 ((n : ℝ) * g) := by
      clear ih hint_last hint
      induction n with
      | zero => simp
      | succ m ihm =>
        have h1 := ihm (fun k hk => hint_n k (Nat.lt_succ_of_lt hk))
        have h2 := hint_n m (Nat.lt_succ_self m)
        exact h1.trans h2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0n hint_last
    rw [Nat.cast_succ] at hsplit ⊢
    rw [← hsplit, ih hint_n]
    have hshift : ∫ x in ((n : ℝ) * g)..(((n : ℝ) + 1) * g), f x =
        ∫ u in (0 : ℝ)..g, f ((n : ℝ) * g + u) := by
      have h := intervalIntegral.integral_comp_add_left f ((n : ℝ) * g) (a := (0 : ℝ)) (b := g)
      have ha : (n : ℝ) * g + 0 = (n : ℝ) * g := by ring
      have hb : (n : ℝ) * g + g = ((n : ℝ) + 1) * g := by ring
      rw [ha, hb] at h
      exact h.symm
    rw [hshift]
    have hint_sum : IntervalIntegrable (fun u => ∑ k ∈ Finset.range n, f ((k : ℝ) * g + u))
        volume 0 g := by
      refine intervalIntegrable_finset_sum_local (Finset.range n) _ 0 g fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have h := (hint_n k hkn).comp_add_left ((k : ℝ) * g)
      have h1 : (k : ℝ) * g - (k : ℝ) * g = 0 := sub_self _
      have h2 : ((k + 1 : ℕ) : ℝ) * g - (k : ℝ) * g = g := by push_cast; ring
      rwa [h1, h2] at h
    have hint_last_u : IntervalIntegrable (fun u => f ((n : ℝ) * g + u)) volume 0 g := by
      have h := hint_last.comp_add_left ((n : ℝ) * g)
      have h1 : (n : ℝ) * g - (n : ℝ) * g = 0 := sub_self _
      have h2 : ((n + 1 : ℕ) : ℝ) * g - (n : ℝ) * g = g := by push_cast; ring
      rwa [h1, h2] at h
    rw [← intervalIntegral.integral_add hint_sum hint_last_u]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Finset.sum_range_succ]

lemma integral_periodic_nat_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (T : ℝ) (hper : Function.Periodic f T) (q : ℕ)
    (hint : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    ∫ x in (0 : ℝ)..((q : ℝ) * T), f x = (q : ℝ) • ∫ x in (0 : ℝ)..T, f x := by
  rw [integral_split_nat_mul f T q (fun k _ => hint _ _)]
  have hcongr : ∀ u : ℝ, ∑ k ∈ Finset.range q, f ((k : ℝ) * T + u) = (q : ℝ) • f u := by
    intro u
    have hterm : ∀ k ∈ Finset.range q, f ((k : ℝ) * T + u) = f u := by
      intro k _
      rw [add_comm]
      exact hper.nat_mul k u
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_smul]

lemma avg_integral_fDiff_mul {A B L : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAL : A ∣ L) (hBL : B ∣ L) (hL : 0 < L) (H : ℝ) :
    (1 / (L : ℝ)) * ∫ x in (0 : ℝ)..(L : ℝ), fDiff A H x * fDiff B H x = JFn A B H := by
  set g := Nat.gcd A B
  set a' := A / g
  set b' := B / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hA_eq : A = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)).symm
  have hB_eq : B = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)).symm
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left A B)) hg
  have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right A B)) hg
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg
  set M := g * (a' * b')
  have hM_pos : 0 < M := Nat.mul_pos hg (Nat.mul_pos ha' hb')
  have hML : M ∣ L := by
    have hAg : a' ∣ L / g := by
      rcases hAL with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : L = g * (a' * k) := by rw [hk, hA_eq]; ring
      rw [this, Nat.mul_div_cancel_left _ hg]
    have hBg : b' ∣ L / g := by
      rcases hBL with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : L = g * (b' * k) := by rw [hk, hB_eq]; ring
      rw [this, Nat.mul_div_cancel_left _ hg]
    have hab : a' * b' ∣ L / g := hcop.mul_dvd_of_dvd_of_dvd hAg hBg
    have hgL : g ∣ L := dvd_trans (Nat.gcd_dvd_left A B) hAL
    rcases hab with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc
      L = g * (L / g) := (Nat.mul_div_cancel' hgL).symm
      _ = g * (a' * b' * q) := by rw [hq]
      _ = M * q := by dsimp [M]; ring
  rcases hML with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hper : Function.Periodic (fun x => fDiff A H x * fDiff B H x) (M : ℝ) := by
    intro x
    have hAM : A ∣ M := ⟨b', by dsimp [M]; rw [hA_eq]; ring⟩
    have hBM : B ∣ M := ⟨a', by dsimp [M]; rw [hB_eq]; ring⟩
    have h1 : fDiff A H (x + (M : ℝ)) = fDiff A H x := by
      rcases hAM with ⟨k, hk⟩
      have hcast : (M : ℝ) = (k : ℝ) * (A : ℝ) := by exact_mod_cast (by linarith : M = k * A)
      rw [hcast]
      exact (fDiff_periodic A H).nat_mul k x
    have h2 : fDiff B H (x + (M : ℝ)) = fDiff B H x := by
      rcases hBM with ⟨k, hk⟩
      have hcast : (M : ℝ) = (k : ℝ) * (B : ℝ) := by exact_mod_cast (by linarith : M = k * B)
      rw [hcast]
      exact (fDiff_periodic B H).nat_mul k x
    change fDiff A H (x + (M : ℝ)) * fDiff B H (x + (M : ℝ)) = fDiff A H x * fDiff B H x
    rw [h1, h2]
  have hL_cast : (L : ℝ) = (q : ℝ) * (M : ℝ) := by
    have : L = q * M := by rw [hq, mul_comm]
    exact_mod_cast this
  have hred : (1 / (L : ℝ)) * ∫ x in (0 : ℝ)..(L : ℝ), fDiff A H x * fDiff B H x =
      (1 / (M : ℝ)) * ∫ x in (0 : ℝ)..(M : ℝ), fDiff A H x * fDiff B H x := by
    rw [hL_cast, integral_periodic_nat_mul _ (M : ℝ) hper q (fun a b => intervalIntegrable_fDiff_mul A B H a b),
        smul_eq_mul]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
    field_simp [hq_ne, hM_ne]
  rw [hred]
  have hM_cast : (M : ℝ) = ((a' * b' : ℕ) : ℝ) * (g : ℝ) := by
    have : M = (a' * b') * g := by dsimp [M]; ring
    exact_mod_cast this
  rw [show ∫ x in (0 : ℝ)..(M : ℝ), fDiff A H x * fDiff B H x =
      ∫ u in (0 : ℝ)..(g : ℝ), ∑ m ∈ Finset.range (a' * b'),
        fDiff A H ((m : ℝ) * (g : ℝ) + u) * fDiff B H ((m : ℝ) * (g : ℝ) + u) by
    rw [hM_cast]
    exact integral_split_nat_mul _ (g : ℝ) (a' * b') (fun _ _ => intervalIntegrable_fDiff_mul A B H _ _)]
  have hcrt : ∀ u : ℝ,
      ∑ m ∈ Finset.range (a' * b'),
        fDiff A H ((m : ℝ) * (g : ℝ) + u) * fDiff B H ((m : ℝ) * (g : ℝ) + u) =
      (Int.fract (u / (g : ℝ)) - Int.fract ((u + H) / (g : ℝ))) ^ 2 := by
    intro u
    let φ : ℕ → ℕ × ℕ := fun m => (m % a', m % b')
    have hφ_maps : ∀ m ∈ Finset.range (a' * b'), φ m ∈ Finset.range a' ×ˢ Finset.range b' := by
      intro m _
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m ha'),
        Finset.mem_range.mpr (Nat.mod_lt m hb')⟩
    have hφ_inj : Set.InjOn φ ↑(Finset.range (a' * b')) := by
      intro m1 hm1 m2 hm2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hm1 hm2
      simp only [φ, Prod.mk.injEq] at heq
      wlog hle : m1 ≤ m2 generalizing m1 m2
      · exact (this hm2 hm1 ⟨heq.1.symm, heq.2.symm⟩ (le_of_not_ge hle)).symm
      have hd1 : a' ∣ (m2 - m1) := (Nat.modEq_iff_dvd' hle).mp heq.1
      have hd2 : b' ∣ (m2 - m1) := (Nat.modEq_iff_dvd' hle).mp heq.2
      have hdab : a' * b' ∣ (m2 - m1) := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
      have hlt : m2 - m1 < a' * b' := by omega
      have h0 : m2 - m1 = 0 := Nat.eq_zero_of_dvd_of_lt hdab hlt
      omega
    have hφ_img : (Finset.range (a' * b')).image φ = Finset.range a' ×ˢ Finset.range b' := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
        exact hφ_maps m hm
      · rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product,
            Finset.card_range, Finset.card_range, Finset.card_range]
    have hmodA : ∀ m : ℕ, fDiff A H ((m : ℝ) * (g : ℝ) + u) =
        fDiff A H (((m % a' : ℕ) : ℝ) * (g : ℝ) + u) := by
      intro m
      have hm_eq : m = (m / a') * a' + m % a' := by
        have := Nat.div_add_mod m a'; linarith
      have harg : (m : ℝ) * (g : ℝ) + u =
          (((m % a' : ℕ) : ℝ) * (g : ℝ) + u) + ((m / a' : ℕ) : ℝ) * (A : ℝ) := by
        have h1 : (m : ℝ) = ((m / a' : ℕ) : ℝ) * (a' : ℝ) + ((m % a' : ℕ) : ℝ) := by
          exact_mod_cast hm_eq
        have h2 : (A : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast hA_eq
        rw [h1, h2]; ring
      rw [harg]
      exact (fDiff_periodic A H).nat_mul (m / a') _
    have hmodB : ∀ m : ℕ, fDiff B H ((m : ℝ) * (g : ℝ) + u) =
        fDiff B H (((m % b' : ℕ) : ℝ) * (g : ℝ) + u) := by
      intro m
      have hm_eq : m = (m / b') * b' + m % b' := by
        have := Nat.div_add_mod m b'; linarith
      have harg : (m : ℝ) * (g : ℝ) + u =
          (((m % b' : ℕ) : ℝ) * (g : ℝ) + u) + ((m / b' : ℕ) : ℝ) * (B : ℝ) := by
        have h1 : (m : ℝ) = ((m / b' : ℕ) : ℝ) * (b' : ℝ) + ((m % b' : ℕ) : ℝ) := by
          exact_mod_cast hm_eq
        have h2 : (B : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hB_eq
        rw [h1, h2]; ring
      rw [harg]
      exact (fDiff_periodic B H).nat_mul (m / b') _
    have hsum_eq :
        ∑ m ∈ Finset.range (a' * b'),
          fDiff A H ((m : ℝ) * (g : ℝ) + u) * fDiff B H ((m : ℝ) * (g : ℝ) + u) =
        ∑ p ∈ Finset.range a' ×ˢ Finset.range b',
          fDiff A H ((p.1 : ℝ) * (g : ℝ) + u) * fDiff B H ((p.2 : ℝ) * (g : ℝ) + u) := by
      rw [← hφ_img, Finset.sum_image (f := fun p : ℕ × ℕ =>
          fDiff A H ((p.1 : ℝ) * (g : ℝ) + u) * fDiff B H ((p.2 : ℝ) * (g : ℝ) + u))
        (fun x hx y hy h => hφ_inj hx hy h)]
      refine Finset.sum_congr rfl fun m _ => by dsimp [φ]; rw [hmodA m, hmodB m]
    rw [hsum_eq, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    conv_lhs => rw [hA_eq, hB_eq]
    rw [sum_fDiff_shift hg ha' H u, sum_fDiff_shift hg hb' H u, sq]
  simp_rw [hcrt]
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hchg : ∫ u in (0 : ℝ)..(g : ℝ), (Int.fract (u / (g : ℝ)) - Int.fract ((u + H) / (g : ℝ))) ^ 2 =
      (g : ℝ) * ∫ s in (0 : ℝ)..1, (Int.fract s - Int.fract (s + H / (g : ℝ))) ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun u => (Int.fract (u / (g : ℝ)) - Int.fract ((u + H) / (g : ℝ))) ^ 2)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (ne_of_gt hg_r)
    rw [mul_zero, mul_one, smul_eq_mul] at h
    have hinv : ∫ s in (0 : ℝ)..1, (Int.fract (((g : ℝ) * s) / (g : ℝ)) -
          Int.fract (((g : ℝ) * s + H) / (g : ℝ))) ^ 2 =
        ∫ s in (0 : ℝ)..1, (Int.fract s - Int.fract (s + H / (g : ℝ))) ^ 2 := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      have h1 : (g : ℝ) * s / (g : ℝ) = s := mul_div_cancel_left₀ s (ne_of_gt hg_r)
      have h2 : ((g : ℝ) * s + H) / (g : ℝ) = s + H / (g : ℝ) := by
        field_simp [ne_of_gt hg_r]
      rw [h1, h2]
    rw [hinv] at h
    have hmul : (g : ℝ) * ((g : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(g : ℝ),
        (Int.fract (u / (g : ℝ)) - Int.fract ((u + H) / (g : ℝ))) ^ 2) =
        (g : ℝ) * ∫ s in (0 : ℝ)..1, (Int.fract s - Int.fract (s + H / (g : ℝ))) ^ 2 :=
      congrArg (fun x => (g : ℝ) * x) h.symm
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hg_r), one_mul] at hmul
    exact hmul
  rw [hchg, integral_fract_diff_sq (H / (g : ℝ))]
  unfold JFn
  have hA_r : (A : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast hA_eq
  have hB_r : (B : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hB_eq
  have hM_r : (M : ℝ) = (g : ℝ) * (a' : ℝ) * (b' : ℝ) := by
    have : M = g * a' * b' := by ring
    exact_mod_cast this
  have ha'_ne : (a' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha')
  have hb'_ne : (b' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb')
  change 1 / (M : ℝ) * ((g : ℝ) * (Int.fract (H / (g : ℝ)) * (1 - Int.fract (H / (g : ℝ))))) =
    (g : ℝ) ^ 2 / ((A : ℝ) * (B : ℝ)) * Int.fract (H / (g : ℝ)) * (1 - Int.fract (H / (g : ℝ)))
  rw [hM_r, hA_r, hB_r]
  field_simp [ne_of_gt hg_r, ha'_ne, hb'_ne]

lemma intervalIntegrable_fract_exp (A : ℕ) (c : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((Int.fract (x / (A : ℝ)) : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ)))
      volume a b := by
  have hmeas : Measurable (fun x : ℝ => ((Int.fract (x / (A : ℝ)) : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ))) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_int_fract.comp (measurable_id.div_const _))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable))
  have hcont : Continuous (fun x : ℝ => ‖Complex.exp (-c * (x : ℂ))‖) :=
    continuous_norm.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine IntervalIntegrable.mono_fun' (g := fun x : ℝ => ‖Complex.exp (-c * (x : ℂ))‖)
    (hcont.intervalIntegrable a b) hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
  have hlt : Int.fract (x / (A : ℝ)) ≤ 1 := le_of_lt (Int.fract_lt_one _)
  nlinarith [norm_nonneg (Complex.exp (-c * (x : ℂ)))]

lemma intervalIntegrable_fDiff_exp (A : ℕ) (H : ℝ) (c : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((fDiff A H x : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ)))
      volume a b := by
  have hmeas : Measurable (fun x : ℝ => ((fDiff A H x : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ))) :=
    (Complex.continuous_ofReal.measurable.comp (fDiff_measurable A H)).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable))
  have hcont : Continuous (fun x : ℝ => ‖Complex.exp (-c * (x : ℂ))‖) :=
    continuous_norm.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine IntervalIntegrable.mono_fun' (g := fun x : ℝ => ‖Complex.exp (-c * (x : ℂ))‖)
    (hcont.intervalIntegrable a b) hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hle := fDiff_abs_le_one A H x
  nlinarith [norm_nonneg (Complex.exp (-c * (x : ℂ)))]

lemma exp_neg_two_pi_I_nat (m : ℕ) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-m : ℤ)

lemma integral_u_exp_neg_c {A : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hexp : Complex.exp (-c * (A : ℂ)) = 1) :
    ∫ u in (0 : ℝ)..(A : ℝ), (u : ℂ) * Complex.exp (-c * (u : ℂ)) = -(A : ℂ) / c := by
  let G : ℝ → ℂ := fun u => (-(u : ℂ) / c - 1 / c ^ 2) * Complex.exp (-c * (u : ℂ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (A : ℝ),
      HasDerivAt G ((u : ℂ) * Complex.exp (-c * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => -(x : ℂ) / c - 1 / c ^ 2) (-1 / c) u := by
      have ha : HasDerivAt (fun x : ℝ => -(x : ℂ)) (-1) u := h1.neg
      have hb : HasDerivAt (fun x : ℝ => -(x : ℂ) / c) (-1 / c) u := ha.div_const c
      simpa using hb.sub_const (1 / c ^ 2)
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp (-c * (x : ℂ)))
        (Complex.exp (-c * (u : ℂ)) * (-c)) u := by
      have hm : HasDerivAt (fun x : ℝ => -c * (x : ℂ)) (-c * 1) u := h1.const_mul (-c)
      simpa using hm.cexp
    have hmul := h2.mul h3
    convert hmul using 1
    field_simp [hc]
    ring
  have hcont : Continuous (fun u : ℝ => (u : ℂ) * Complex.exp (-c * (u : ℂ))) :=
    Complex.continuous_ofReal.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (A : ℝ))]
  dsimp [G]
  rw [hexp]
  simp only [mul_zero, Complex.exp_zero, neg_zero, zero_div, zero_sub]
  ring

lemma fourier_coeff_fDiff {A l L : ℕ} (hA : 0 < A) (hl : 0 < l)
    (hAL : A ∣ L) (hlL : l ^ 2 ∣ L) (hL : 0 < L) (H : ℝ) :
    (1 / (L : ℂ)) * ∫ x in (0 : ℝ)..(L : ℝ),
      ((fDiff A H x : ℝ) : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2)) =
    if l ^ 2 ∣ A then
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / ((l : ℂ) ^ 2))) *
        (Complex.I * ((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ) * (A : ℂ)))
    else 0 := by
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I / ((l : ℂ) ^ 2)
  have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero)
      (pow_ne_zero 2 hl_ne)
  have hexp_rew : ∀ x : ℝ,
      -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2) = -c * (x : ℂ) := by
    intro x; dsimp [c]; ring
  simp_rw [hexp_rew]
  have hexp_L : Complex.exp (-c * (L : ℂ)) = 1 := by
    rcases hlL with ⟨m, hm⟩
    have hm_c : (L : ℂ) = (l : ℂ) ^ 2 * (m : ℂ) := by exact_mod_cast hm
    have harg : -c * (L : ℂ) = -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
      dsimp [c]; rw [hm_c]; field_simp [hl_ne]
    rw [harg]
    exact exp_neg_two_pi_I_nat m
  let g : ℝ → ℂ := fun x => ((Int.fract (x / (A : ℝ)) : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ))
  have hg_per : Function.Periodic g (L : ℝ) := by
    intro x
    dsimp [g]
    rcases hAL with ⟨k, hk⟩
    have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA)
    have hfr : Int.fract ((x + (L : ℝ)) / (A : ℝ)) = Int.fract (x / (A : ℝ)) := by
      have hL_r : (L : ℝ) = (A : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hdiv : (x + (L : ℝ)) / (A : ℝ) = x / (A : ℝ) + ((k : ℤ) : ℝ) := by
        rw [hL_r]; push_cast; field_simp [hA_ne]
      rw [hdiv, fract_add_int_eq]
    rw [hfr, Complex.ofReal_add, Complex.ofReal_natCast, mul_add, Complex.exp_add, hexp_L, mul_one]
  have hsplit_sub : ∫ x in (0 : ℝ)..(L : ℝ), ((fDiff A H x : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ)) =
      (1 - Complex.exp (c * (H : ℂ))) * ∫ x in (0 : ℝ)..(L : ℝ), g x := by
    have h1 : ∀ x : ℝ, ((fDiff A H x : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ)) =
        g x - Complex.exp (c * (H : ℂ)) * g (x + H) := by
      intro x
      dsimp [fDiff, g]
      rw [Complex.ofReal_sub, sub_mul]
      congr 1
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      have hcancel : Complex.exp (c * (H : ℂ)) * Complex.exp (-c * (H : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : c * (H : ℂ) + -c * (H : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      calc
        ((Int.fract ((x + H) / (A : ℝ)) : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ))
          = ((Int.fract ((x + H) / (A : ℝ)) : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ)) *
              (Complex.exp (c * (H : ℂ)) * Complex.exp (-c * (H : ℂ))) := by rw [hcancel, mul_one]
        _ = Complex.exp (c * (H : ℂ)) *
              (((Int.fract ((x + H) / (A : ℝ)) : ℝ) : ℂ) *
               (Complex.exp (-c * (x : ℂ)) * Complex.exp (-c * (H : ℂ)))) := by ring
    simp_rw [h1]
    have hint1 : IntervalIntegrable g volume 0 (L : ℝ) := intervalIntegrable_fract_exp A c 0 (L : ℝ)
    have hint2 : IntervalIntegrable (fun x => Complex.exp (c * (H : ℂ)) * g (x + H)) volume 0 (L : ℝ) := by
      have hs := (intervalIntegrable_fract_exp A c (0 + H) ((L : ℝ) + H)).comp_add_right H
      rw [add_sub_cancel_right, add_sub_cancel_right] at hs
      exact hs.const_mul (Complex.exp (c * (H : ℂ)))
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    have hshift : ∫ x in (0 : ℝ)..(L : ℝ), g (x + H) = ∫ x in (0 : ℝ)..(L : ℝ), g x := by
      rw [intervalIntegral.integral_comp_add_right g H, zero_add, add_comm (L : ℝ) H]
      have hper := hg_per.intervalIntegral_add_eq H 0
      rwa [zero_add] at hper
    rw [hshift]
    ring
  rw [hsplit_sub]
  rcases hAL with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h0; have : q = 0 := by omega
    rw [this, mul_zero] at hq; omega
  have hL_cast : (L : ℝ) = (q : ℝ) * (A : ℝ) := by
    have : L = q * A := by rw [hq, mul_comm]
    exact_mod_cast this
  have hgeo_int : ∫ x in (0 : ℝ)..(L : ℝ), g x =
      (∑ k ∈ Finset.range q, Complex.exp (-c * (A : ℂ)) ^ k) *
      ((1 / (A : ℂ)) * ∫ u in (0 : ℝ)..(A : ℝ), (u : ℂ) * Complex.exp (-c * (u : ℂ))) := by
    rw [hL_cast, integral_split_nat_mul g (A : ℝ) q (fun _ _ => intervalIntegrable_fract_exp A c _ _)]
    have hcongr : ∫ u in (0 : ℝ)..(A : ℝ), ∑ k ∈ Finset.range q, g ((k : ℝ) * (A : ℝ) + u) =
        ∫ u in (0 : ℝ)..(A : ℝ),
          (∑ k ∈ Finset.range q, Complex.exp (-c * (A : ℂ)) ^ k) *
          ((1 / (A : ℂ)) * ((u : ℂ) * Complex.exp (-c * (u : ℂ)))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_real (A : ℝ)] with u hne hu
      rw [Set.uIoc_of_le (Nat.cast_nonneg A)] at hu
      have hu0 : 0 ≤ u := le_of_lt hu.1
      have huA : u < (A : ℝ) := lt_of_le_of_ne hu.2 hne
      have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      have hterm : ∀ k ∈ Finset.range q,
          g ((k : ℝ) * (A : ℝ) + u) =
          Complex.exp (-c * (A : ℂ)) ^ k * ((1 / (A : ℂ)) * ((u : ℂ) * Complex.exp (-c * (u : ℂ)))) := by
        intro k _
        dsimp [g]
        have hfr : Int.fract (((k : ℝ) * (A : ℝ) + u) / (A : ℝ)) = u / (A : ℝ) := by
          have hdiv : ((k : ℝ) * (A : ℝ) + u) / (A : ℝ) = u / (A : ℝ) + ((k : ℤ) : ℝ) := by
            push_cast; field_simp [ne_of_gt hA_r]; ring
          rw [hdiv, fract_add_int_eq]
          exact Int.fract_eq_self.mpr ⟨div_nonneg hu0 (le_of_lt hA_r), (div_lt_one hA_r).mpr huA⟩
        rw [hfr, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_add, Complex.exp_add]
        have hpow : Complex.exp (-c * ((k : ℂ) * (A : ℂ))) = Complex.exp (-c * (A : ℂ)) ^ k := by
          rw [← Complex.exp_nat_mul]
          congr 1; ring
        rw [hpow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hgeo_int]
  set z : ℂ := Complex.exp (-c * (A : ℂ))
  by_cases hdvd : l ^ 2 ∣ A
  · simp only [hdvd, ↓reduceIte]
    have hz1 : z = 1 := by
      rcases hdvd with ⟨m, hm⟩
      have hm_c : (A : ℂ) = (l : ℂ) ^ 2 * (m : ℂ) := by exact_mod_cast hm
      have harg : -c * (A : ℂ) = -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
        dsimp [c]; rw [hm_c]; field_simp [hl_ne]
      dsimp [z]; rw [harg]; exact exp_neg_two_pi_I_nat m
    have hsum_q : ∑ k ∈ Finset.range q, z ^ k = (q : ℂ) := by
      simp [hz1]
    rw [hsum_q, integral_u_exp_neg_c hc_ne hz1]
    have hL_c : (L : ℂ) = (q : ℂ) * (A : ℂ) := by
      have : L = q * A := by rw [hq, mul_comm]
      exact_mod_cast this
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    have hA_ne : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA)
    have hc_H : c * (H : ℂ) = 2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / ((l : ℂ) ^ 2) := by
      dsimp [c]; ring
    rw [hc_H, hL_c]
    have hneg_inv_c : -(1 : ℂ) / (A : ℂ) / c = Complex.I * ((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ) * (A : ℂ)) := by
      dsimp [c]
      have h1 : -(1 : ℂ) / (A : ℂ) / (2 * (Real.pi : ℂ) * Complex.I / (l : ℂ) ^ 2) =
          -((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ) * (A : ℂ) * Complex.I) := by
        field_simp [hA_ne, hl_ne, hpi_ne, Complex.I_ne_zero]
      rw [h1]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hA_ne) Complex.I_ne_zero)
          (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hA_ne)]
      have hI2 : Complex.I * Complex.I = -1 := by simp
      calc
        -((l : ℂ) ^ 2) * (2 * (Real.pi : ℂ) * (A : ℂ))
          = (l : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * (A : ℂ)) * (-1) := by ring
        _ = (l : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * (A : ℂ)) * (Complex.I * Complex.I) := by rw [hI2]
        _ = Complex.I * (l : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * (A : ℂ) * Complex.I) := by ring
    calc
      1 / ((q : ℂ) * (A : ℂ)) *
          ((1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / (l : ℂ) ^ 2)) *
            ((q : ℂ) * (1 / (A : ℂ) * (-(A : ℂ) / c))))
        = (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / (l : ℂ) ^ 2)) *
            (-(1 : ℂ) / (A : ℂ) / c) := by
          field_simp [hq_ne, hA_ne, hc_ne]
      _ = (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / (l : ℂ) ^ 2)) *
            (Complex.I * ((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ) * (A : ℂ))) := by rw [hneg_inv_c]
  · simp only [hdvd, ↓reduceIte]
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have harg : -c * (A : ℂ) = (-(A : ℂ) / ((l : ℂ) ^ 2)) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]; ring
      rw [harg] at hk
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero
      have hdiv : -(A : ℂ) / ((l : ℂ) ^ 2) = (k : ℂ) := mul_right_cancel₀ h2pi hk
      have hmul : -(A : ℂ) = (k : ℂ) * ((l : ℂ) ^ 2) := (div_eq_iff (pow_ne_zero 2 hl_ne)).mp hdiv
      have hmul_int : (-(A : ℤ) : ℂ) = ((k * ((l : ℤ) ^ 2) : ℤ) : ℂ) := by
        push_cast; exact hmul
      have hzi : -(A : ℤ) = k * ((l : ℤ) ^ 2) := Int.cast_injective hmul_int
      have hdvd_z : ((l ^ 2 : ℕ) : ℤ) ∣ (A : ℤ) := by
        refine ⟨-k, ?_⟩
        push_cast
        linarith
      exact hdvd (Int.natCast_dvd_natCast.mp hdvd_z)
    have hzq : z ^ q = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have hL_c : (L : ℂ) = (q : ℂ) * (A : ℂ) := by
        have : L = q * A := by rw [hq, mul_comm]
        exact_mod_cast this
      have harg : (q : ℂ) * (-c * (A : ℂ)) = -c * (L : ℂ) := by rw [hL_c]; ring
      rw [harg]
      exact hexp_L
    have hsum0 : ∑ k ∈ Finset.range q, z ^ k = 0 := by
      have hmul := geom_sum_mul z q
      rw [hzq, sub_self] at hmul
      have hne0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
      exact (mul_eq_zero.mp hmul).resolve_right hne0
    rw [hsum0, zero_mul, mul_zero, mul_zero]

lemma norm_one_sub_exp_two_pi_I (θ : ℝ) :
    ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))‖ ^ 2 =
    4 * (Real.sin (Real.pi * θ)) ^ 2 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
    Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.mul_im, zero_add, zero_sub]
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
    have := Real.cos_two_mul (Real.pi * θ)
    have h2 : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
    linarith
  have hsin : Real.sin (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
    have := Real.sin_two_mul (Real.pi * θ)
    have h2 : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
    rwa [h2] at this
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
  rw [hcos, hsin]
  nlinarith

lemma integral_exp_int_period {L : ℕ} (hL : 0 < L) (m : ℤ) :
    (1 / (L : ℂ)) * ∫ x in (0 : ℝ)..(L : ℝ),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ)) =
    if m = 0 then 1 else 0 := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  by_cases hm : m = 0
  · subst hm
    simp [hL_ne]
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (L : ℂ)
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero) hm_ne) hL_ne
    have hrew : ∀ x : ℝ,
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ) = c * (x : ℂ) := by
      intro x; dsimp [c]; ring
    simp_rw [hrew]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (L : ℝ),
        HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) (c * 1) x := h1.const_mul c
      have h3 : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)))
          (Complex.exp (c * (x : ℂ)) * (c * 1)) x := h2.cexp
      have h4 := h3.div_const c
      convert h4 using 1
      field_simp [hc_ne]
    have hcont : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (L : ℝ))]
    have hexpL : Complex.exp (c * (L : ℂ)) = 1 := by
      have harg : c * (L : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]; field_simp [hL_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [Complex.ofReal_natCast, hexpL]
    simp

lemma norm_sq_real_sub_sum (a : ℝ) (M : Finset ℤ) (u : ℤ → ℂ) :
    ‖(a : ℂ) - ∑ m ∈ M, u m‖ ^ 2 =
    a ^ 2 - 2 * (∑ m ∈ M, (a : ℂ) * u m).re +
      (∑ m ∈ M, ∑ n ∈ M, u m * starRingEnd ℂ (u n)).re := by
  set s : ℂ := ∑ m ∈ M, u m
  have hnorm : ‖(a : ℂ) - s‖ ^ 2 = (((a : ℂ) - s) * starRingEnd ℂ ((a : ℂ) - s)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm, map_sub, Complex.conj_ofReal]
  have hexp : ((a : ℂ) - s) * ((a : ℂ) - starRingEnd ℂ s) =
      ((a ^ 2 : ℝ) : ℂ) - ((a : ℂ) * s + (a : ℂ) * starRingEnd ℂ s) + s * starRingEnd ℂ s := by
    push_cast; ring
  rw [hexp, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.add_re]
  have hconj_re : ((a : ℂ) * starRingEnd ℂ s).re = ((a : ℂ) * s).re := by
    have h1 : starRingEnd ℂ ((a : ℂ) * s) = (a : ℂ) * starRingEnd ℂ s := by
      rw [map_mul, Complex.conj_ofReal]
    rw [← h1, Complex.conj_re]
  have hmul_sum : (a : ℂ) * s = ∑ m ∈ M, (a : ℂ) * u m := Finset.mul_sum M u (a : ℂ)
  have hprod : s * starRingEnd ℂ s = ∑ m ∈ M, ∑ n ∈ M, u m * starRingEnd ℂ (u n) := by
    dsimp [s]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.mul_sum M _ (u m)
  rw [hconj_re, hmul_sum, hprod]
  ring

noncomputable def expMode (L : ℕ) (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))

noncomputable def coeffMode (L : ℕ) (F : ℝ → ℝ) (m : ℤ) : ℂ :=
  (1 / (L : ℂ)) * ∫ x in (0 : ℝ)..(L : ℝ), (F x : ℂ) * expMode L (-m) x

lemma expMode_star (L : ℕ) (m : ℤ) (x : ℝ) :
    starRingEnd ℂ (expMode L m x) = expMode L (-m) x := by
  unfold expMode
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

lemma expMode_mul (L : ℕ) (m n : ℤ) (x : ℝ) :
    expMode L m x * expMode L (-n) x = expMode L (m - n) x := by
  unfold expMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma intervalIntegrable_expMode (L : ℕ) (m : ℤ) (a b : ℝ) :
    IntervalIntegrable (expMode L m) volume a b := by
  have hcont : Continuous (expMode L m) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).div_const _)
  exact hcont.intervalIntegrable a b

lemma intervalIntegrable_re_comp {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => (f x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩

lemma bessel_mid_integral {L : ℕ} (hL : 0 < L) (F : ℝ → ℝ)
    (hint_Fe : ∀ m : ℤ, IntervalIntegrable (fun x => (F x : ℂ) * expMode L m x) volume 0 (L : ℝ))
    (M : Finset ℤ) :
    ∫ x in (0 : ℝ)..(L : ℝ), 2 * (∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)).re =
    2 * (L : ℝ) * ∑ m ∈ M, ‖coeffMode L F m‖ ^ 2 := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hint_mid_c : IntervalIntegrable
      (fun x => ∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)) volume 0 (L : ℝ) :=
    intervalIntegrable_finset_sum_local M _ 0 (L : ℝ) fun m _ =>
      (hint_Fe m).const_mul (coeffMode L F m)
  rw [intervalIntegral.integral_const_mul]
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint_mid_c
  change 2 * ∫ x in (0 : ℝ)..(L : ℝ),
    Complex.reCLM (∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)) = _
  rw [hre]
  change 2 * (∫ x in (0 : ℝ)..(L : ℝ),
    ∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)).re = _
  rw [integral_finset_sum_local M _ 0 (L : ℝ) (fun m _ => (hint_Fe m).const_mul (coeffMode L F m)),
      Complex.re_sum, mul_assoc]
  refine congrArg (fun v : ℝ => 2 * v) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hint_neg : ∫ x in (0 : ℝ)..(L : ℝ), (F x : ℂ) * expMode L (-m) x =
      (L : ℂ) * coeffMode L F m := by
    unfold coeffMode
    field_simp [hL_ne]
  have hint_pos : ∫ x in (0 : ℝ)..(L : ℝ), (F x : ℂ) * expMode L m x =
      (L : ℂ) * starRingEnd ℂ (coeffMode L F m) := by
    have hconj := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hint_Fe (-m))
    have hfun : (fun x => (F x : ℂ) * expMode L m x) =
        fun x => Complex.conjCLE.toContinuousLinearMap ((F x : ℂ) * expMode L (-m) x) := by
      ext x
      change (F x : ℂ) * expMode L m x = starRingEnd ℂ ((F x : ℂ) * expMode L (-m) x)
      rw [map_mul, Complex.conj_ofReal, expMode_star, neg_neg]
    rw [hfun, hconj]
    change starRingEnd ℂ (∫ x in (0 : ℝ)..(L : ℝ), (F x : ℂ) * expMode L (-m) x) = _
    rw [hint_neg, map_mul, map_natCast]
  rw [hint_pos]
  have hmul : coeffMode L F m * ((L : ℂ) * starRingEnd ℂ (coeffMode L F m)) =
      (((L : ℝ) * ‖coeffMode L F m‖ ^ 2 : ℝ) : ℂ) := by
    calc
      coeffMode L F m * ((L : ℂ) * starRingEnd ℂ (coeffMode L F m))
        = (L : ℂ) * (coeffMode L F m * starRingEnd ℂ (coeffMode L F m)) := by ring
      _ = (L : ℂ) * (((‖coeffMode L F m‖ ^ 2 : ℝ) : ℂ)) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
      _ = (((L : ℝ) * ‖coeffMode L F m‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, Complex.ofReal_re]

lemma bessel_dbl_integral {L : ℕ} (hL : 0 < L) (F : ℝ → ℝ) (M : Finset ℤ) :
    ∫ x in (0 : ℝ)..(L : ℝ),
      (∑ m ∈ M, ∑ n ∈ M, coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x).re =
    (L : ℝ) * ∑ m ∈ M, ‖coeffMode L F m‖ ^ 2 := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hint_dbl_c : IntervalIntegrable
      (fun x => ∑ m ∈ M, ∑ n ∈ M,
        coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x) volume 0 (L : ℝ) :=
    intervalIntegrable_finset_sum_local M _ 0 (L : ℝ) fun m _ =>
      intervalIntegrable_finset_sum_local M _ 0 (L : ℝ) fun n _ =>
        (intervalIntegrable_expMode L (m - n) 0 (L : ℝ)).const_mul _
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint_dbl_c
  change ∫ x in (0 : ℝ)..(L : ℝ), Complex.reCLM
    (∑ m ∈ M, ∑ n ∈ M, coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x) = _
  rw [hre]
  change (∫ x in (0 : ℝ)..(L : ℝ),
    ∑ m ∈ M, ∑ n ∈ M, coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x).re = _
  rw [integral_finset_sum_local M _ 0 (L : ℝ) (fun m _ =>
    intervalIntegrable_finset_sum_local M _ 0 (L : ℝ) fun n _ =>
      (intervalIntegrable_expMode L (m - n) 0 (L : ℝ)).const_mul _)]
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finset_sum_local M _ 0 (L : ℝ) (fun n _ =>
    (intervalIntegrable_expMode L (m - n) 0 (L : ℝ)).const_mul _)]
  have hinner : ∑ n ∈ M, ∫ x in (0 : ℝ)..(L : ℝ),
      coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x =
      (((L : ℝ) * ‖coeffMode L F m‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ n ∈ M,
        ∫ x in (0 : ℝ)..(L : ℝ),
          coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x =
        if n = m then (((L : ℝ) * ‖coeffMode L F m‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul]
      have hint_mn := integral_exp_int_period hL (m - n)
      have hint_e_val : ∫ x in (0 : ℝ)..(L : ℝ), expMode L (m - n) x =
          if m - n = 0 then (L : ℂ) else 0 := by
        unfold expMode
        have hmul := congrArg (fun v => (L : ℂ) * v) hint_mn
        rw [← mul_assoc, mul_one_div_cancel hL_ne, one_mul] at hmul
        rw [hmul]
        split_ifs <;> ring
      rw [hint_e_val]
      by_cases hnm : n = m
      · subst hnm
        simp only [sub_self, ↓reduceIte]
        calc
          coeffMode L F n * starRingEnd ℂ (coeffMode L F n) * (L : ℂ)
            = (((‖coeffMode L F n‖ ^ 2 : ℝ) : ℂ)) * (L : ℂ) := by
                rw [Complex.mul_conj', Complex.ofReal_pow]
          _ = (((L : ℝ) * ‖coeffMode L F n‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
        simp [hnm, hsub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' M m]
    simp only [hm, ↓reduceIte]
  rw [hinner, Complex.ofReal_re]

lemma bessel_ineq_real {L : ℕ} (hL : 0 < L) (F : ℝ → ℝ)
    (hF2_int : IntervalIntegrable (fun x => (F x) ^ 2) volume 0 (L : ℝ))
    (hF_exp : ∀ m : ℤ, IntervalIntegrable
      (fun x => (F x : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ)))
      volume 0 (L : ℝ))
    (M : Finset ℤ) :
    ∑ m ∈ M, ‖coeffMode L F m‖ ^ 2 ≤ (1 / (L : ℝ)) * ∫ x in (0 : ℝ)..(L : ℝ), (F x) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hint_Fe : ∀ m : ℤ, IntervalIntegrable (fun x => (F x : ℂ) * expMode L m x) volume 0 (L : ℝ) := fun m => by
    have heq : (fun x => (F x : ℂ) * expMode L m x) =
        (fun x => (F x : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (L : ℂ))) := by
      ext x; unfold expMode; congr 2; push_cast; ring
    rw [heq]
    exact hF_exp (-m)
  have hint_mid_c : IntervalIntegrable
      (fun x => ∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)) volume 0 (L : ℝ) :=
    intervalIntegrable_finset_sum_local M _ 0 (L : ℝ) fun m _ =>
      (hint_Fe m).const_mul (coeffMode L F m)
  have hint_mid : IntervalIntegrable
      (fun x => 2 * (∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)).re) volume 0 (L : ℝ) :=
    (intervalIntegrable_re_comp hint_mid_c).const_mul 2
  have hint_dbl_c : IntervalIntegrable
      (fun x => ∑ m ∈ M, ∑ n ∈ M,
        coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x) volume 0 (L : ℝ) :=
    intervalIntegrable_finset_sum_local M _ 0 (L : ℝ) fun m _ =>
      intervalIntegrable_finset_sum_local M _ 0 (L : ℝ) fun n _ =>
        (intervalIntegrable_expMode L (m - n) 0 (L : ℝ)).const_mul _
  have hint_dbl : IntervalIntegrable
      (fun x => (∑ m ∈ M, ∑ n ∈ M,
        coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x).re) volume 0 (L : ℝ) :=
    intervalIntegrable_re_comp hint_dbl_c
  have hG_expand : ∀ x : ℝ,
      ‖(F x : ℂ) - ∑ m ∈ M, coeffMode L F m * expMode L m x‖ ^ 2 =
      (F x) ^ 2 - 2 * (∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)).re +
      (∑ m ∈ M, ∑ n ∈ M,
        coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x).re := by
    intro x
    have hbase := norm_sq_real_sub_sum (F x) M (fun m => coeffMode L F m * expMode L m x)
    have h1 : (∑ m ∈ M, (F x : ℂ) * (coeffMode L F m * expMode L m x)) =
        ∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x) :=
      Finset.sum_congr rfl fun m _ => by ring
    have h2 : (∑ m ∈ M, ∑ n ∈ M, (coeffMode L F m * expMode L m x) *
          starRingEnd ℂ (coeffMode L F n * expMode L n x)) =
        ∑ m ∈ M, ∑ n ∈ M, coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x :=
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
        rw [map_mul, expMode_star, ← expMode_mul]; ring
    rw [h1, h2] at hbase
    exact hbase
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..(L : ℝ), ‖(F x : ℂ) - ∑ m ∈ M, coeffMode L F m * expMode L m x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (le_of_lt hL_pos) fun x _ => sq_nonneg _
  have hint_eq : ∫ x in (0 : ℝ)..(L : ℝ), ‖(F x : ℂ) - ∑ m ∈ M, coeffMode L F m * expMode L m x‖ ^ 2 =
      (∫ x in (0 : ℝ)..(L : ℝ), (F x) ^ 2) -
      (∫ x in (0 : ℝ)..(L : ℝ), 2 * (∑ m ∈ M, coeffMode L F m * ((F x : ℂ) * expMode L m x)).re) +
      (∫ x in (0 : ℝ)..(L : ℝ),
        (∑ m ∈ M, ∑ n ∈ M,
          coeffMode L F m * starRingEnd ℂ (coeffMode L F n) * expMode L (m - n) x).re) := by
    rw [intervalIntegral.integral_congr (fun x _ => hG_expand x)]
    rw [intervalIntegral.integral_add (hF2_int.sub hint_mid) hint_dbl,
        intervalIntegral.integral_sub hF2_int hint_mid]
  rw [hint_eq, bessel_mid_integral hL F hint_Fe M, bessel_dbl_integral hL F M] at hnonneg
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hL_pos]
  linarith

lemma coeffMode_F_eq {a L l : ℕ} (I R : Finset ℕ) (H : ℝ)
    (hL_pos : 0 < L) (hl_pos : 0 < l) (hlL : l ^ 2 ∣ L)
    (hI_pos : ∀ d ∈ I, 0 < d) (hR_pos : ∀ r ∈ R, 0 < r)
    (hL_dvd_dr : ∀ d ∈ I, ∀ r ∈ R, d * r ^ 2 ∣ L) :
    let F : ℝ → ℝ := fun x => ∑ d ∈ I, ∑ r ∈ R, cFn a d * muFn r * fDiff (d * r ^ 2) H x
    let P : ℝ := ∑ d ∈ I, ∑ r ∈ R, if l ^ 2 ∣ d * r ^ 2 then cFn a d * muFn r / ((d : ℝ) * r ^ 2) else 0
    coeffMode L F ((L / l ^ 2 : ℕ) : ℤ) =
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / ((l : ℂ) ^ 2))) *
      (Complex.I * ((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ))) * (P : ℂ) := by
  intro F P
  have hL_eq : ((L / l ^ 2 : ℕ) : ℂ) / (L : ℂ) = 1 / ((l : ℂ) ^ 2) := by
    have hmul : (l : ℂ) ^ 2 * ((L / l ^ 2 : ℕ) : ℂ) = (L : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hlL
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)
    have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl_pos)
    rw [div_eq_div_iff hL_ne (pow_ne_zero 2 hl_ne), one_mul, mul_comm, hmul]
  unfold coeffMode expMode
  dsimp only [F]
  have hrew_int : ∀ x : ℝ,
      ((∑ d ∈ I, ∑ r ∈ R, cFn a d * muFn r * fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-((L / l ^ 2 : ℕ) : ℤ) : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)) =
      ∑ d ∈ I, ∑ r ∈ R, ((cFn a d * muFn r : ℝ) : ℂ) *
        (((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
         Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2))) := by
    intro x
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-((L / l ^ 2 : ℕ) : ℤ) : ℤ) : ℂ) * (x : ℂ) / (L : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2) := by
      rw [Int.cast_neg, Int.cast_natCast]
      calc
        2 * (Real.pi : ℂ) * Complex.I * -((L / l ^ 2 : ℕ) : ℂ) * (x : ℂ) / (L : ℂ)
          = -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (((L / l ^ 2 : ℕ) : ℂ) / (L : ℂ)) := by ring
        _ = -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (1 / ((l : ℂ) ^ 2)) := by rw [hL_eq]
        _ = -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2) := by ring
    rw [harg, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hrew_int x)]
  have hint_term : ∀ d ∈ I, ∀ r ∈ R,
      IntervalIntegrable (fun x : ℝ => ((cFn a d * muFn r : ℝ) : ℂ) *
        (((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
         Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2)))) volume 0 (L : ℝ) := by
    intro d _ r _
    have h := (intervalIntegrable_fDiff_exp (d * r ^ 2) H
      (2 * (Real.pi : ℂ) * Complex.I / ((l : ℂ) ^ 2)) 0 (L : ℝ)).const_mul
      ((cFn a d * muFn r : ℝ) : ℂ)
    have hfun : (fun x : ℝ => ((cFn a d * muFn r : ℝ) : ℂ) *
        (((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
         Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2)))) =
        (fun x : ℝ => ((cFn a d * muFn r : ℝ) : ℂ) *
          (((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
           Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / ((l : ℂ) ^ 2)) * (x : ℂ)))) := by
      ext x; congr 3; ring
    rw [hfun]; exact h
  rw [integral_finset_sum_local I _ 0 (L : ℝ) (fun d hd =>
    intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun r hr => hint_term d hd r hr)]
  rw [Finset.mul_sum]
  have hterm_eq : ∀ d ∈ I,
      1 / (L : ℂ) * ∫ x in (0 : ℝ)..(L : ℝ),
        ∑ r ∈ R, ((cFn a d * muFn r : ℝ) : ℂ) *
          (((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
           Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2))) =
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / ((l : ℂ) ^ 2))) *
      (Complex.I * ((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ))) *
      ∑ r ∈ R, if l ^ 2 ∣ d * r ^ 2 then
        ((cFn a d * muFn r / ((d : ℝ) * r ^ 2) : ℝ) : ℂ) else 0 := by
    intro d hd
    rw [integral_finset_sum_local R _ 0 (L : ℝ) (fun r hr => hint_term d hd r hr)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [intervalIntegral.integral_const_mul]
    have hdr_pos : 0 < d * r ^ 2 := Nat.mul_pos (hI_pos d hd) (pow_pos (hR_pos r hr) 2)
    have hfc := fourier_coeff_fDiff hdr_pos hl_pos (hL_dvd_dr d hd r hr) hlL hL_pos H
    have hre : 1 / (L : ℂ) * (((cFn a d * muFn r : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(L : ℝ), ((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2))) =
        ((cFn a d * muFn r : ℝ) : ℂ) *
        (1 / (L : ℂ) * ∫ x in (0 : ℝ)..(L : ℝ), ((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((l : ℂ) ^ 2))) := by ring
    rw [hre, hfc]
    split_ifs with hdiv
    · push_cast; ring
    · ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  refine congrArg (fun v => (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / ((l : ℂ) ^ 2))) *
      (Complex.I * ((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ))) * v) ?_
  dsimp only [P]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

lemma fa2_lower_bound_from_bessel {a D : ℕ} {H : ℝ} (_hD : 1 ≤ D) (hH : 2 ≤ H) :
    let I := Finset.Icc 1 D
    let R := Finset.Icc 1 ⌊H ^ 2⌋₊
    let S := (Finset.Icc ⌈Real.sqrt (2 * H)⌉₊ ⌊Real.sqrt (3 * H)⌋₊).filter
      (fun l => Squarefree l ∧ Nat.Coprime l a)
    let P := fun l : ℕ =>
      ∑ d ∈ I, ∑ r ∈ R, if l ^ 2 ∣ d * r ^ 2 then cFn a d * muFn r / ((d : ℝ) * r ^ 2) else 0
    2 * ∑ l ∈ S, (P l * (l : ℝ) ^ 2 * Real.sin (Real.pi * H / (l : ℝ) ^ 2) / Real.pi) ^ 2 ≤
    ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H := by
  intro I R S P
  set L1 : ℕ := (I ×ˢ R).lcm (fun p => p.1 * p.2 ^ 2)
  set L2 : ℕ := S.lcm (fun l => l ^ 2)
  set L : ℕ := Nat.lcm L1 L2
  have hL1_pos : 0 < L1 := by
    have hpos_all : ∀ p ∈ I ×ˢ R, 0 < p.1 * p.2 ^ 2 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
      have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
      exact Nat.mul_pos (by omega) (pow_pos (by omega) 2)
    have hne0 : L1 ≠ 0 := by
      dsimp [L1]
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨p, hp, hp0⟩
      exact Nat.ne_of_gt (hpos_all p hp) hp0
    omega
  have hS_pos : ∀ l ∈ S, 0 < l := by
    intro l hl
    have h1 : ⌈Real.sqrt (2 * H)⌉₊ ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
    have hsq : 1 ≤ Real.sqrt (2 * H) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hceil : 1 ≤ ⌈Real.sqrt (2 * H)⌉₊ := by
      by_contra h0
      have hz : ⌈Real.sqrt (2 * H)⌉₊ = 0 := by omega
      have hle0 : Real.sqrt (2 * H) ≤ (0 : ℝ) := by
        have := Nat.le_ceil (Real.sqrt (2 * H))
        rw [hz, Nat.cast_zero] at this
        exact this
      linarith
    omega
  have hL2_pos : 0 < L2 := by
    have hne0 : L2 ≠ 0 := by
      dsimp [L2]
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨l, hl, hl0⟩
      exact pow_ne_zero 2 (Nat.ne_of_gt (hS_pos l hl)) hl0
    omega
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hL1_pos) (Nat.ne_of_gt hL2_pos))
  have hL_dvd_dr : ∀ d ∈ I, ∀ r ∈ R, d * r ^ 2 ∣ L := fun d hd r hr => by
    have hmem : (d, r) ∈ I ×ˢ R := Finset.mem_product.mpr ⟨hd, hr⟩
    have hd1 : (d, r).1 * (d, r).2 ^ 2 ∣ L1 :=
      Finset.dvd_lcm (f := fun p : ℕ × ℕ => p.1 * p.2 ^ 2) hmem
    exact dvd_trans hd1 (Nat.dvd_lcm_left L1 L2)
  have hL_dvd_l : ∀ l ∈ S, l ^ 2 ∣ L := fun l hl =>
    dvd_trans (Finset.dvd_lcm (f := fun m : ℕ => m ^ 2) hl) (Nat.dvd_lcm_right L1 L2)
  let F : ℝ → ℝ := fun x => ∑ d ∈ I, ∑ r ∈ R, cFn a d * muFn r * fDiff (d * r ^ 2) H x
  have hF2_eq : ∀ x : ℝ, (F x) ^ 2 =
      ∑ d ∈ I, ∑ e ∈ I, ∑ r ∈ R, ∑ s ∈ R,
        (cFn a d * cFn a e * (muFn r * muFn s)) *
        (fDiff (d * r ^ 2) H x * fDiff (e * s ^ 2) H x) := by
    intro x
    dsimp [F]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hF2_int : IntervalIntegrable (fun x => (F x) ^ 2) volume 0 (L : ℝ) := by
    simp_rw [hF2_eq]
    exact intervalIntegrable_finset_sum_local I _ 0 (L : ℝ) fun d _ =>
      intervalIntegrable_finset_sum_local I _ 0 (L : ℝ) fun e _ =>
        intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun r _ =>
          intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun s _ =>
            (intervalIntegrable_fDiff_mul (d * r ^ 2) (e * s ^ 2) H 0 (L : ℝ)).const_mul _
  have hF2_avg : (1 / (L : ℝ)) * ∫ x in (0 : ℝ)..(L : ℝ), (F x) ^ 2 =
      ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H := by
    rw [intervalIntegral.integral_congr (fun x _ => hF2_eq x)]
    rw [integral_finset_sum_local I _ 0 (L : ℝ) (fun d _ =>
      intervalIntegrable_finset_sum_local I _ 0 (L : ℝ) fun e _ =>
        intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun r _ =>
          intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun s _ =>
            (intervalIntegrable_fDiff_mul (d * r ^ 2) (e * s ^ 2) H 0 (L : ℝ)).const_mul _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [integral_finset_sum_local I _ 0 (L : ℝ) (fun e _ =>
      intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun r _ =>
        intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun s _ =>
          (intervalIntegrable_fDiff_mul (d * r ^ 2) (e * s ^ 2) H 0 (L : ℝ)).const_mul _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [integral_finset_sum_local R _ 0 (L : ℝ) (fun r _ =>
      intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun s _ =>
        (intervalIntegrable_fDiff_mul (d * r ^ 2) (e * s ^ 2) H 0 (L : ℝ)).const_mul _)]
    unfold KFn
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [integral_finset_sum_local R _ 0 (L : ℝ) (fun s _ =>
      (intervalIntegrable_fDiff_mul (d * r ^ 2) (e * s ^ 2) H 0 (L : ℝ)).const_mul _)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [intervalIntegral.integral_const_mul]
    have hdr_pos : 0 < d * r ^ 2 :=
      Nat.mul_pos (by have := (Finset.mem_Icc.mp hd).1; omega)
        (pow_pos (by have := (Finset.mem_Icc.mp hr).1; omega) 2)
    have hes_pos : 0 < e * s ^ 2 :=
      Nat.mul_pos (by have := (Finset.mem_Icc.mp he).1; omega)
        (pow_pos (by have := (Finset.mem_Icc.mp hs).1; omega) 2)
    have havg := avg_integral_fDiff_mul hdr_pos hes_pos (hL_dvd_dr d hd r hr)
      (hL_dvd_dr e he s hs) hL_pos H
    calc
      1 / (L : ℝ) * (cFn a d * cFn a e * (muFn r * muFn s) *
          ∫ x in (0 : ℝ)..(L : ℝ), fDiff (d * r ^ 2) H x * fDiff (e * s ^ 2) H x)
        = cFn a d * cFn a e * (muFn r * muFn s) *
          (1 / (L : ℝ) * ∫ x in (0 : ℝ)..(L : ℝ), fDiff (d * r ^ 2) H x * fDiff (e * s ^ 2) H x) := by
            ring
      _ = cFn a d * cFn a e * (muFn r * muFn s) * JFn (d * r ^ 2) (e * s ^ 2) H := by rw [havg]
      _ = cFn a d * cFn a e * (muFn r * muFn s * JFn (d * r ^ 2) (e * s ^ 2) H) := by ring
  have hF_exp : ∀ m : ℤ, IntervalIntegrable
      (fun x => (F x : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ)))
      volume 0 (L : ℝ) := fun m => by
    have hrew : ∀ x : ℝ, (F x : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ)) =
        ∑ d ∈ I, ∑ r ∈ R, ((cFn a d * muFn r : ℝ) : ℂ) *
          (((fDiff (d * r ^ 2) H x : ℝ) : ℂ) *
           Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (L : ℂ)) * (x : ℂ))) := by
      intro x
      dsimp [F]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ) =
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (L : ℂ)) * (x : ℂ) := by ring
      rw [harg]; ring
    simp_rw [hrew]
    exact intervalIntegrable_finset_sum_local I _ 0 (L : ℝ) fun d _ =>
      intervalIntegrable_finset_sum_local R _ 0 (L : ℝ) fun r _ =>
        (intervalIntegrable_fDiff_exp (d * r ^ 2) H _ 0 (L : ℝ)).const_mul _
  set Mpos : Finset ℤ := S.image (fun l => ((L / l ^ 2 : ℕ) : ℤ))
  set Mneg : Finset ℤ := S.image (fun l => -((L / l ^ 2 : ℕ) : ℤ))
  have hdisj : Disjoint Mpos Mneg := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨l1, hl1, rfl⟩
    rcases Finset.mem_image.mp hm2 with ⟨l2, hl2, h2⟩
    have hpos1 : 0 < L / l1 ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd hL_pos (hL_dvd_l l1 hl1)) (pow_pos (hS_pos l1 hl1) 2)
    have hpos2 : 0 < L / l2 ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd hL_pos (hL_dvd_l l2 hl2)) (pow_pos (hS_pos l2 hl2) 2)
    omega
  have hinj_pos : Set.InjOn (fun l : ℕ => ((L / l ^ 2 : ℕ) : ℤ)) S := by
    intro l1 hl1 l2 hl2 heq
    have hnat : L / l1 ^ 2 = L / l2 ^ 2 := Int.ofNat.inj heq
    have h1 := Nat.mul_div_cancel' (hL_dvd_l l1 hl1)
    have h2 := Nat.mul_div_cancel' (hL_dvd_l l2 hl2)
    have hq_pos : 0 < L / l1 ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd hL_pos (hL_dvd_l l1 hl1)) (pow_pos (hS_pos l1 hl1) 2)
    have hsq_eq : l1 ^ 2 = l2 ^ 2 := by
      have : l1 ^ 2 * (L / l1 ^ 2) = l2 ^ 2 * (L / l1 ^ 2) := by
        rw [h1, hnat, h2]
      exact Nat.eq_of_mul_eq_mul_right hq_pos this
    nlinarith
  have hinj_neg : Set.InjOn (fun l : ℕ => -((L / l ^ 2 : ℕ) : ℤ)) S := by
    intro l1 hl1 l2 hl2 heq
    exact hinj_pos hl1 hl2 (neg_inj.mp heq)
  have hbessel := bessel_ineq_real hL_pos F hF2_int hF_exp (Mpos ∪ Mneg)
  rw [hF2_avg, Finset.sum_union hdisj] at hbessel
  have hcoeff_sym : ∀ m : ℤ, ‖coeffMode L F (-m)‖ = ‖coeffMode L F m‖ := by
    intro m
    have hconj : starRingEnd ℂ (coeffMode L F m) = coeffMode L F (-m) := by
      unfold coeffMode
      rw [map_mul, map_div₀, map_one, map_natCast]
      refine congrArg (fun v => (1 / (L : ℂ)) * v) ?_
      have hfun1 : (fun x : ℝ => (F x : ℂ) * expMode L (-m) x) =
          (fun x : ℝ => (F x : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))) := by
        ext x; unfold expMode; congr 2; push_cast; ring
      have hfun2 : (fun x : ℝ => Complex.conjCLE.toContinuousLinearMap ((F x : ℂ) * expMode L (-m) x)) =
          (fun x : ℝ => (F x : ℂ) * expMode L (- -m) x) := by
        ext x
        change starRingEnd ℂ ((F x : ℂ) * expMode L (-m) x) = _
        rw [map_mul, Complex.conj_ofReal, expMode_star]
      have hint_m : IntervalIntegrable (fun x : ℝ => (F x : ℂ) * expMode L (-m) x) volume 0 (L : ℝ) := by
        rw [hfun1]; exact hF_exp m
      have h1 := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_m
      change Complex.conjCLE.toContinuousLinearMap (∫ x in (0 : ℝ)..(L : ℝ), (F x : ℂ) * expMode L (-m) x) = _
      rw [← h1, hfun2]
    rw [← hconj, Complex.norm_conj]
  have hsum_pos : ∑ m ∈ Mpos, ‖coeffMode L F m‖ ^ 2 =
      ∑ l ∈ S, (P l * (l : ℝ) ^ 2 * Real.sin (Real.pi * H / (l : ℝ) ^ 2) / Real.pi) ^ 2 := by
    rw [Finset.sum_image (f := fun m : ℤ => ‖coeffMode L F m‖ ^ 2) (fun x hx y hy h => hinj_pos hx hy h)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_pos : 0 < l := hS_pos l hl
    have hcoeff_val := coeffMode_F_eq (a := a) I R H hL_pos hl_pos (hL_dvd_l l hl)
      (fun d hd => by have := (Finset.mem_Icc.mp hd).1; omega)
      (fun r hr => by have := (Finset.mem_Icc.mp hr).1; omega)
      hL_dvd_dr
    dsimp only at hcoeff_val
    change ‖coeffMode L F ((L / l ^ 2 : ℕ) : ℤ)‖ ^ 2 = _
    rw [hcoeff_val, norm_mul, norm_mul, mul_pow, mul_pow]
    have hnorm1 : ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / ((l : ℂ) ^ 2))‖ ^ 2 =
        4 * (Real.sin (Real.pi * H / ((l : ℝ) ^ 2))) ^ 2 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (H : ℂ) / ((l : ℂ) ^ 2) =
          2 * (Real.pi : ℂ) * Complex.I * ((H / ((l : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      have hmul_div : Real.pi * (H / (l : ℝ) ^ 2) = Real.pi * H / (l : ℝ) ^ 2 := by ring
      rw [harg, norm_one_sub_exp_two_pi_I (H / ((l : ℝ) ^ 2)), hmul_div]
    have hnorm2 : ‖Complex.I * ((l : ℂ) ^ 2) / (2 * (Real.pi : ℂ))‖ ^ 2 =
        (((l : ℝ) ^ 2) / (2 * Real.pi)) ^ 2 := by
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_natCast,
          norm_mul, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hnorm3 : ‖(P l : ℂ)‖ ^ 2 = (P l) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm1, hnorm2, hnorm3]
    ring
  have hsum_neg : ∑ m ∈ Mneg, ‖coeffMode L F m‖ ^ 2 =
      ∑ l ∈ S, (P l * (l : ℝ) ^ 2 * Real.sin (Real.pi * H / (l : ℝ) ^ 2) / Real.pi) ^ 2 := by
    rw [Finset.sum_image (f := fun m : ℤ => ‖coeffMode L F m‖ ^ 2) (fun x hx y hy h => hinj_neg hx hy h)]
    have hcongr : ∑ l ∈ S, ‖coeffMode L F (-((L / l ^ 2 : ℕ) : ℤ))‖ ^ 2 =
        ∑ l ∈ S, ‖coeffMode L F ((L / l ^ 2 : ℕ) : ℤ)‖ ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [hcoeff_sym]
    rw [hcongr, ← Finset.sum_image (f := fun m : ℤ => ‖coeffMode L F m‖ ^ 2) (fun x hx y hy h => hinj_pos hx hy h)]
    exact hsum_pos
  have h2 : ∑ m ∈ Mpos, ‖coeffMode L F m‖ ^ 2 + ∑ m ∈ Mneg, ‖coeffMode L F m‖ ^ 2 =
      2 * ∑ l ∈ S, (P l * (l : ℝ) ^ 2 * Real.sin (Real.pi * H / (l : ℝ) ^ 2) / Real.pi) ^ 2 := by
    rw [hsum_pos, hsum_neg]; ring
  linarith [hbessel, h2]

end Conjectures.TriangleLogSaving.Fa2
