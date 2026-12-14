import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqBound.RelaxedDispersion
import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqBound.BoxHelpers

open Finset Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace Goldbach.Dyadic2k.HighModulus.RemFreq
noncomputable section

abbrev RemSlots (j : ℕ) := RemainingFreqReduction.Task3.Boxes.slots j

/-! ### Complete multiplicativity of `r3S` and smooth/rough grid helpers -/

theorem r3S_mul {H a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    r3S H (a * b) = r3S H a * r3S H b := by
  have hfa := r3_factors H ha
  have hfb := r3_factors H hb
  have hsm : smoothMask (r3Primes H : Set ℕ) (r3S H a * r3S H b) = 1 := by
    have hsa := hfa.2.2.2.2.1
    have hsb := hfb.2.2.2.2.1
    rw [smoothMask_apply] at hsa hsb ⊢
    split_ifs at hsa with ha'
    · split_ifs at hsb with hb'
      · rw [ite_eq_left]
        refine ⟨mul_ne_zero ha'.1 hb'.1, fun p hp hpd => ?_⟩
        rcases hp.dvd_mul.mp hpd with h1 | h2
        · exact ha'.2 p hp h1
        · exact hb'.2 p hp h2
      · norm_num at hsb
    · norm_num at hsa
  have hrm : roughMask (r3Primes H : Set ℕ) (r3T H a * r3T H b) = 1 := by
    have hta := hfa.2.2.2.2.2
    have htb := hfb.2.2.2.2.2
    rw [roughMask_apply] at hta htb ⊢
    split_ifs at hta with ha'
    · split_ifs at htb with hb'
      · rw [ite_eq_left]
        refine ⟨mul_ne_zero ha'.1 hb'.1, fun p hp hpd hpm => ?_⟩
        rcases hp.dvd_mul.mp hpd with h1 | h2
        · exact ha'.2 p hp h1 hpm
        · exact hb'.2 p hp h2 hpm
      · norm_num at htb
    · norm_num at hta
  have hu := (r3_factor_unique hsm hrm).1
  have hprod : r3S H a * r3S H b * (r3T H a * r3T H b) = a * b := by
    calc
      _ = (r3S H a * r3T H a) * (r3S H b * r3T H b) := by ring
      _ = a * b := by rw [hfa.2.2.2.1, hfb.2.2.2.1]
  rwa [hprod] at hu

def remSmooth (H P W i : ℕ) (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ r3Fiber H W i ∧ n.Coprime P then
    smoothMask (r3Primes H : Set ℕ) n * f n else 0, by simp⟩

theorem remSmooth_eval (H P W i : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    remSmooth H P W i f n = if n ∈ r3Fiber H W i ∧ n.Coprime P then
      smoothMask (r3Primes H : Set ℕ) n * f n else 0 := rfl

theorem remSmooth_band {H : ℕ} (hH : 1 < H) (P W i : ℕ) (f : ℕ → ℝ) :
    R3Band H W 1 (r3Base H W i) (remSmooth H P W i f) := by
  refine ⟨r3_base_ge H W i, fun n hn => ?_⟩
  rw [remSmooth_eval] at hn
  split_ifs at hn with h
  · have hmem := h.1
    have hg := r3_grid_point hH W n (mem_filter.mp hmem).1
    rw [(mem_filter.mp hmem).2] at hg
    simpa only [pow_one] using ⟨hg.2.2.1, hg.2.2.2⟩
  · exact absurd rfl hn

theorem remSmooth_supp {H P W i : ℕ} {f : ℕ → ℝ} {n : ℕ} (hn : remSmooth H P W i f n ≠ 0) :
    smoothMask (r3Primes H : Set ℕ) n = 1 := by
  rw [remSmooth_eval] at hn
  split_ifs at hn with h
  · have hne := left_ne_zero_of_mul hn
    rw [smoothMask_apply] at hne ⊢
    split_ifs at hne ⊢ <;> tauto
  · exact absurd rfl hn

theorem prod_smooth_supp {ι : Type*} {H : ℕ} (s : Finset ι) (A : ι → ArithmeticFunction ℝ)
    (hA : ∀ i ∈ s, ∀ m, A i m ≠ 0 → smoothMask (r3Primes H : Set ℕ) m = 1) :
    ∀ m, (∏ i ∈ s, A i) m ≠ 0 → smoothMask (r3Primes H : Set ℕ) m = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, ArithmeticFunction.one_apply] at hm
    split_ifs at hm with hm1
    · subst hm1; rw [smoothMask_apply]; simp [Nat.not_prime_one]
    · exact absurd rfl hm
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha] at hm
    obtain ⟨u, v, rfl, hu, hv⟩ := r3_mul_ne hm
    have h1 := hA a (mem_insert_self a s) u hu
    have h2 := ih (fun i hi => hA i (mem_insert_of_mem hi)) v hv
    rw [smoothMask_apply] at h1 h2 ⊢
    split_ifs at h1 with hu'
    · split_ifs at h2 with hv'
      · rw [ite_eq_left]
        refine ⟨mul_ne_zero hu'.1 hv'.1, fun p hp hpd => ?_⟩
        rcases hp.dvd_mul.mp hpd with h3 | h4
        · exact hu'.2 p hp h3
        · exact hv'.2 p hp h4
      · norm_num at h2
    · norm_num at h1

theorem shortSide_rough_supp {ι : Type*} (H W : ℕ) (p : ι → ℕ × ℕ) (t : Finset ι)
    (g : ι → ℕ → ℝ) (m : ℕ) (hm : r3ShortSide H W p t g m ≠ 0) :
    roughMask (r3Primes H : Set ℕ) m = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [roughMask_apply, ite_eq_left]
  exact ⟨hm0, fun q _ hq hmem => r4_short_rough H W p t g hm hmem hq⟩

def remSep (H P W : ℕ) (q : ℕ × ℕ) (f g : ℕ → ℝ) : ArithmeticFunction ℝ :=
  remSmooth H P W q.1 f * r3Rough H W q.2 g

theorem remSep_eval {k W : ℕ} (hk : 2 ≤ k) (q : ℕ × ℕ) (f g : ℕ → ℝ)
    {n : ℕ} (hn : n ∈ Ioc 0 (2 ^ k)) :
    remSep (2 ^ k) (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W q f g n =
      if r3Key (2 ^ k) W n = q ∧ n.Coprime (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
      then f (r3S (2 ^ k) n) * g (r3T (2 ^ k) n) else 0 := by
  set H := 2 ^ k
  set P := RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k
  obtain ⟨h0, hh⟩ := mem_Ioc.mp hn
  obtain ⟨hd, hs, ht, he, hsm, htm⟩ := r3_factors H h0
  have ht_cop : (r3T H n).Coprime P := by
    refine rough_coprime_smallPrimeProduct hk fun p hp hpd => ?_
    rw [roughMask_apply] at htm
    split_ifs at htm with h
    · exact h.2 p (Nat.mem_primesLE.mp hp).2 hpd hp
    · norm_num at htm
  have hcop_iff : (r3S H n).Coprime P ↔ n.Coprime P := by
    conv_rhs => rw [← he]
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => ⟨h, ht_cop⟩, fun h => h.1⟩
  unfold remSep
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (r3S H n, r3T H n)]
  · have hs' := mem_Ioc.mpr ⟨hs, (Nat.le_of_dvd h0 hd).trans hh⟩
    have ht' := mem_Ioc.mpr ⟨ht, (Nat.le_of_dvd h0 (Nat.div_dvd_of_dvd hd)).trans hh⟩
    simp only [remSmooth_eval, r3Rough_eval, r3Fiber, mem_filter, hs', ht', true_and, hsm, htm,
      one_mul, hcop_iff, ite_mul, mul_ite, zero_mul, mul_zero]
    rcases q with ⟨i, l⟩
    unfold r3Key
    simp only [Prod.mk.injEq]
    split_ifs <;> tauto
  · rintro ⟨s, t⟩ hp hne
    have hst : s * t = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    simp only [remSmooth_eval, r3Rough_eval]
    split_ifs <;> try simp only [zero_mul, mul_zero]
    by_contra hw
    have hm (a : ℝ) (ha : a = 1 ∨ a = 0) (h : a ≠ 0) := ha.resolve_right h
    have h1 := hm _ (show smoothMask (r3Primes H : Set ℕ) s = 1 ∨
        smoothMask (r3Primes H : Set ℕ) s = 0 by rw [smoothMask_apply]; split <;> simp)
        (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
    have h2 := hm _ (show roughMask (r3Primes H : Set ℕ) t = 1 ∨
        roughMask (r3Primes H : Set ℕ) t = 0 by rw [roughMask_apply]; split <;> simp)
        (left_ne_zero_of_mul (right_ne_zero_of_mul hw))
    obtain ⟨h1, h2⟩ := r3_factor_unique h1 h2
    rw [hst] at h1 h2
    exact hne (Prod.ext h1.symm h2.symm)
  · exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr ⟨he, h0.ne'⟩))

/-! ### Exact cell partition of `sift P (box y j k d)` -/

def slotCell (k j W : ℕ) (d : RemSlots j → Fin (k + 1)) (i : RemSlots j) (q : ℕ × ℕ) :
    ArithmeticFunction ℝ :=
  let H := 2 ^ k
  let y := RemainingFreqReduction.Task3HB.cutoff H 4
  let P := RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k
  ⟨fun n => if n ∈ Ioc 0 H ∧ r3Key H W n = q then
    RemainingFreqReduction.Task3.Boxes.sift P
      (RemainingFreqReduction.Task3.Boxes.slice (RemainingFreqReduction.Task3.Boxes.word y j i) (d i).val) n
    else 0, by simp⟩

def boxCell (k j W : ℕ) (d : RemSlots j → Fin (k + 1)) (p : RemSlots j → ℕ × ℕ) :
    ArithmeticFunction ℝ :=
  ∏ i : RemSlots j, slotCell k j W d i (p i)

def gridCells (H W j : ℕ) : Finset (RemSlots j → ℕ × ℕ) :=
  Fintype.piFinset (fun _ : RemSlots j => (range (r3Count H W)) ×ˢ (range (r3Count H W)))

theorem gridCells_card_le {H W j : ℕ} (hj : j ≤ 3) (hL : 3 ≤ Real.log H) :
    ((gridCells H W j).card : ℝ) ≤ (Real.log H) ^ (16 * (W + 2)) := by
  have h1 : (gridCells H W j).card = (r3Count H W * r3Count H W) ^ (2 * j + 2) := by
    unfold gridCells
    rw [Fintype.card_piFinset]
    simp only [Finset.card_product, Finset.card_range, Finset.prod_const, Finset.card_univ]
    congr 1
    simp [RemSlots, RemainingFreqReduction.Task3.Boxes.slots]
    omega
  rw [h1, Nat.cast_pow, Nat.cast_mul, ← sq, ← pow_mul]
  have hc := r3_count_le hL W
  have hL1 : 1 ≤ Real.log H := by linarith
  calc
    (r3Count H W : ℝ) ^ (2 * (2 * j + 2))
      ≤ ((Real.log H) ^ (W + 2)) ^ (2 * (2 * j + 2)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
    _ = (Real.log H) ^ ((W + 2) * (2 * (2 * j + 2))) := (pow_mul _ _ _).symm
    _ ≤ (Real.log H) ^ (16 * (W + 2)) := pow_le_pow_right₀ hL1 (by nlinarith)

theorem sum_slotCell_eq {k j W : ℕ} (d : RemSlots j → Fin (k + 1)) (i : RemSlots j)
    {n : ℕ} (hn : n ≤ 2 ^ k) :
    (∑ q ∈ (range (r3Count (2 ^ k) W)) ×ˢ (range (r3Count (2 ^ k) W)), slotCell k j W d i q) n =
      RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
        (RemainingFreqReduction.Task3.Boxes.slice
          (RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j i)
          (d i).val) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hmem : n ∈ Ioc 0 (2 ^ k) := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, hn⟩
  have hfac := r3_factors (2 ^ k) (Nat.pos_of_ne_zero hn0)
  have hSmem : r3S (2 ^ k) n ∈ Ioc 0 (2 ^ k) :=
    mem_Ioc.mpr ⟨hfac.2.1, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hfac.1).trans hn⟩
  have hTmem : r3T (2 ^ k) n ∈ Ioc 0 (2 ^ k) :=
    mem_Ioc.mpr ⟨hfac.2.2.1, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.div_dvd_of_dvd hfac.1)).trans hn⟩
  have hkey : r3Key (2 ^ k) W n ∈ (range (r3Count (2 ^ k) W)) ×ˢ (range (r3Count (2 ^ k) W)) :=
    mem_product.mpr ⟨mem_range.mpr (r3_bin_lt W hSmem), mem_range.mpr (r3_bin_lt W hTmem)⟩
  rw [RemainingFreqReduction.Task3.Boxes.eval_sum, Finset.sum_eq_single (r3Key (2 ^ k) W n)]
  · simp [slotCell, mem_Ioc.mp hmem]
  · intro q _ hne
    simp [slotCell, hne.symm]
  · intro hnot; exact absurd hkey hnot

theorem sift_box_eq_sum_cells (k j W : ℕ) (d : RemSlots j → Fin (k + 1))
    {n : ℕ} (hn : n ≤ 2 ^ k) :
    RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
      (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j k d) n =
      ∑ p ∈ gridCells (2 ^ k) W j, boxCell k j W d p n := by
  have hsift : RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
      (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j k d) =
      ∏ i : RemSlots j, RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
        (RemainingFreqReduction.Task3.Boxes.slice
          (RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j i) (d i).val) := by
    unfold RemainingFreqReduction.Task3.Boxes.box
    exact RemainingFreqReduction.Task3.Boxes.sift_prod _ _ _
  rw [hsift]
  have hag := RemainingFreqReduction.Task3.Boxes.agrees_prod (univ : Finset (RemSlots j))
    (fun i => RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
      (RemainingFreqReduction.Task3.Boxes.slice
        (RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j i) (d i).val))
    (fun i => ∑ q ∈ (range (r3Count (2 ^ k) W)) ×ˢ (range (r3Count (2 ^ k) W)), slotCell k j W d i q)
    (fun i m hm => (sum_slotCell_eq d i hm).symm) n hn
  rw [hag, Finset.prod_univ_sum, RemainingFreqReduction.Task3.Boxes.eval_sum]
  rfl

theorem abs_sum_subcells_le {k j W : ℕ} (hj : j ≤ 3) (hL : 1 ≤ Real.log ((2 ^ k : ℕ) : ℝ))
    (d : RemSlots j → Fin (k + 1)) (B : Finset (RemSlots j → ℕ × ℕ))
    (hB : B ⊆ gridCells (2 ^ k) W j) {n : ℕ} (_hn : n ≤ 2 ^ k) :
    |∑ p ∈ B, boxCell k j W d p n| ≤ Real.log ((2 ^ k : ℕ) : ℝ) * (n.divisors.card : ℝ) ^ 4 := by
  set H := 2 ^ k
  let absSlot : RemSlots j → (ℕ × ℕ) → ArithmeticFunction ℝ :=
    fun i q => ⟨fun m => |slotCell k j W d i q m|, by simp⟩
  have habs_prod : ∀ p : RemSlots j → ℕ × ℕ, ∀ m,
      |boxCell k j W d p m| ≤ (∏ i : RemSlots j, absSlot i (p i)) m := by
    intro p
    have hgen : ∀ s : Finset (RemSlots j), ∀ m,
        |(∏ i ∈ s, slotCell k j W d i (p i)) m| ≤ (∏ i ∈ s, absSlot i (p i)) m := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro m; simp [ArithmeticFunction.one_apply]; split_ifs <;> norm_num
      | @insert a s ha ih =>
        intro m
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [abs_mul]
        exact mul_le_mul le_rfl (ih u.2) (abs_nonneg _) (abs_nonneg _)
    exact hgen univ
  have hsum_le : |∑ p ∈ B, boxCell k j W d p n| ≤
      (∏ i : RemSlots j, ∑ q ∈ (range (r3Count H W)) ×ˢ (range (r3Count H W)), absSlot i q) n := by
    calc
      |∑ p ∈ B, boxCell k j W d p n| ≤ ∑ p ∈ B, |boxCell k j W d p n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ B, (∏ i : RemSlots j, absSlot i (p i)) n := sum_le_sum fun p _ => habs_prod p n
      _ ≤ ∑ p ∈ gridCells H W j, (∏ i : RemSlots j, absSlot i (p i)) n :=
        sum_le_sum_of_subset_of_nonneg hB fun p _ _ => (abs_nonneg _).trans (habs_prod p n)
      _ = _ := by
        rw [Finset.prod_univ_sum, RemainingFreqReduction.Task3.Boxes.eval_sum]; rfl
  refine (hsum_le.trans (le_abs_self _)).trans ?_
  refine slot_prod_le_log_tau4 hj hL univ _ ?_ n
  intro i _ m
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [RemainingFreqReduction.Task3.Boxes.eval_sum, sum_eq_zero (fun _ _ => by simp [absSlot]), abs_zero]
    rcases i with _ | _ | _ <;> simp [sqfreeNat]
  by_cases hmH : m ≤ H
  · have hsum_eq : (∑ q ∈ (range (r3Count H W)) ×ˢ (range (r3Count H W)), absSlot i q) m =
        |RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
          (RemainingFreqReduction.Task3.Boxes.slice
            (RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff H 4) j i)
            (d i).val) m| := by
      have hmem : m ∈ Ioc 0 H := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hm0, hmH⟩
      have hfac := r3_factors H (Nat.pos_of_ne_zero hm0)
      have hkey : r3Key H W m ∈ (range (r3Count H W)) ×ˢ (range (r3Count H W)) :=
        mem_product.mpr ⟨mem_range.mpr (r3_bin_lt W (mem_Ioc.mpr ⟨hfac.2.1,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hfac.1).trans hmH⟩)),
          mem_range.mpr (r3_bin_lt W (mem_Ioc.mpr ⟨hfac.2.2.1,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.div_dvd_of_dvd hfac.1)).trans hmH⟩))⟩
      rw [RemainingFreqReduction.Task3.Boxes.eval_sum, Finset.sum_eq_single (r3Key H W m)]
      · simp [absSlot, slotCell, H, mem_Ioc.mp hmem]
      · intro q _ hne; simp [absSlot, slotCell, H, hne.symm]
      · intro hnot; exact absurd hkey hnot
    rw [hsum_eq, abs_abs]
    rcases i with ⟨⟩ | a | b
    · have hword : RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff H 4) j
          (Sum.inl ()) = ArithmeticFunction.log := rfl
      simp only [RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
        hword, ArithmeticFunction.coe_mk, ArithmeticFunction.zeta_apply, hm0, ite_false, Nat.cast_one, mul_one]
      split_ifs
      · rw [ArithmeticFunction.log_apply, abs_of_nonneg (Real.log_natCast_nonneg m)]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hmH)
      · rw [abs_zero]; linarith
      · rw [abs_zero]; linarith
    · have hword : RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff H 4) j
          (Sum.inr (Sum.inl a)) = RemainingFreqReduction.Task3HB.shortMobius (RemainingFreqReduction.Task3HB.cutoff H 4) := rfl
      simp only [RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
        hword, RemainingFreqReduction.Task3HB.shortMobius, ArithmeticFunction.coe_mk, one_mul]
      split_ifs
      · by_cases hsf : Squarefree m
        · simp only [sqfreeNat, ArithmeticFunction.coe_mk, hsf, ite_true, Nat.cast_one]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        · simp [sqfreeNat, hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
    · have hword : RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff H 4) j
          (Sum.inr (Sum.inr b)) = (ζ : ArithmeticFunction ℝ) := rfl
      simp only [RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
        hword, ArithmeticFunction.coe_mk, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        hm0, ite_false, Nat.cast_one, mul_one]
      split_ifs <;> norm_num
  · have hzero : (∑ q ∈ (range (r3Count H W)) ×ˢ (range (r3Count H W)), absSlot i q) m = 0 := by
      rw [RemainingFreqReduction.Task3.Boxes.eval_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hnot : ¬ (0 < m ∧ m ≤ H) := fun hm => hmH hm.2
      simp [absSlot, slotCell, H, hnot]
    rw [hzero, abs_zero]
    rcases i with _ | _ | _ <;> positivity

/-! ### Good cells vs bad cells -/

def isGoodCell (k j W : ℕ) (d : RemSlots j → Fin (k + 1)) (p : RemSlots j → ℕ × ℕ) : Prop :=
  let H := 2 ^ k
  let y := RemainingFreqReduction.Task3HB.cutoff H 4
  let ρ := r3Rho H W
  (∏ i : RemSlots j, r3Base H W (p i).1) ≤ (H : ℝ) ^ (1 / 100000000 : ℝ) ∧
  (1 + ρ) ^ 16 * (∏ i : RemSlots j, r3Base H W (p i).1) * (∏ i : RemSlots j, r3Base H W (p i).2) < (H : ℝ) ∧
  (∀ i : RemSlots j,
    (∃ s ∈ r3Fiber H W (p i).1, ∃ t ∈ r3Fiber H W (p i).2, True) ∧
    (∀ s ∈ r3Fiber H W (p i).1, ∀ t ∈ r3Fiber H W (p i).2,
      Nat.log 2 (s * t) = (d i).val ∧ (¬ RemainingFreqReduction.Task3.R2Boxes.smoothSlot i → s * t ≤ y)))

def slotF {j : ℕ} (σ : Bool) : RemSlots j → (ℕ → ℝ)
  | .inl _ => if σ then r3U else r3Log
  | .inr (.inl _) => r3Mu
  | .inr (.inr _) => r3U

def slotG {j : ℕ} (σ : Bool) : RemSlots j → (ℕ → ℝ)
  | .inl _ => if σ then r3Log else r3U
  | .inr (.inl _) => r3Mu
  | .inr (.inr _) => r3U

theorem slotF_kind {j : ℕ} (σ : Bool) (i : RemSlots j) : R4Kind (slotF σ i) := by
  rcases i with ⟨⟩ | _ | _
  · cases σ <;> simp [slotF, R4Kind]
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

theorem slotG_kind {j : ℕ} (σ : Bool) (i : RemSlots j) : R4Kind (slotG σ i) := by
  rcases i with ⟨⟩ | _ | _
  · cases σ <;> simp [slotG, R4Kind]
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

def remLongSide (k j W : ℕ) (p : RemSlots j → ℕ × ℕ) (t : Finset (RemSlots j)) (σ : Bool) :
    ArithmeticFunction ℝ :=
  (∏ i : RemSlots j, remSmooth (2 ^ k) (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W (p i).1 (slotF σ i)) *
    r3ShortSide (2 ^ k) W p tᶜ (slotG σ)

theorem slotCell_eq_remSep_of_good {k j W : ℕ} (hk : 2 ≤ k) (d : RemSlots j → Fin (k + 1))
    {p : RemSlots j → ℕ × ℕ} (hgood : isGoodCell k j W d p)
    (i : RemSlots j) {n : ℕ} (hn : n ≤ 2 ^ k) :
    slotCell k j W d i (p i) n =
      match i with
      | .inl _ =>
        (remSep (2 ^ k) (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W (p i) r3Log r3U +
         remSep (2 ^ k) (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W (p i) r3U r3Log) n
      | .inr (.inl _) =>
        remSep (2 ^ k) (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W (p i) r3Mu r3Mu n
      | .inr (.inr _) =>
        remSep (2 ^ k) (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W (p i) r3U r3U n := by
  set H := 2 ^ k
  set P := RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k
  set y := RemainingFreqReduction.Task3HB.cutoff H 4
  rcases eq_or_ne n 0 with rfl | hn0
  · rcases i with ⟨⟩ | _ | _ <;> simp
  have hmem : n ∈ Ioc 0 H := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, hn⟩
  have hfac := r3_factors H (Nat.pos_of_ne_zero hn0)
  have hSmem : r3S H n ∈ Ioc 0 H := mem_Ioc.mpr ⟨hfac.2.1, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hfac.1).trans hn⟩
  have hTmem : r3T H n ∈ Ioc 0 H := mem_Ioc.mpr ⟨hfac.2.2.1, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.div_dvd_of_dvd hfac.1)).trans hn⟩
  have hslot := (hgood.2.2 i).2
  by_cases hkey : r3Key H W n = p i
  · have hSfib : r3S H n ∈ r3Fiber H W (p i).1 := mem_filter.mpr ⟨hSmem, congrArg Prod.fst hkey⟩
    have hTfib : r3T H n ∈ r3Fiber H W (p i).2 := mem_filter.mpr ⟨hTmem, congrArg Prod.snd hkey⟩
    have hlogd : Nat.log 2 n = (d i).val := by
      rw [← hfac.2.2.2.1]; exact (hslot _ hSfib _ hTfib).1
    have hyle : ¬ RemainingFreqReduction.Task3.R2Boxes.smoothSlot i → n ≤ y := by
      intro hns; rw [← hfac.2.2.2.1]; exact (hslot _ hSfib _ hTfib).2 hns
    rcases i with ⟨⟩ | a | b
    · rw [add_apply, remSep_eval hk _ _ _ hmem, remSep_eval hk _ _ _ hmem]
      have hSpos : (r3S (2 ^ k) n : ℝ) ≠ 0 := by exact_mod_cast hfac.2.1.ne'
      have hTpos : (r3T (2 ^ k) n : ℝ) ≠ 0 := by exact_mod_cast hfac.2.2.1.ne'
      have hl := Real.log_mul hSpos hTpos
      rw [← Nat.cast_mul, hfac.2.2.2.1] at hl
      have hmem' : n ∈ Ioc 0 (2 ^ k) := hmem
      have hkey' : r3Key (2 ^ k) W n = p (Sum.inl ()) := hkey
      have hword : RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j
          (Sum.inl ()) = ArithmeticFunction.log := rfl
      simp only [slotCell, hword, RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
        ArithmeticFunction.coe_mk, hmem', hkey', true_and, hlogd, ite_true, r3U, mul_one, one_mul, r3Log]
      split_ifs
      · rw [ArithmeticFunction.log_apply]; exact hl
      · rw [add_zero]
    · rw [remSep_eval hk _ _ _ hmem]
      have hny : n ≤ RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4 :=
        hyle (by simp [RemainingFreqReduction.Task3.R2Boxes.smoothSlot])
      have hmem' : n ∈ Ioc 0 (2 ^ k) := hmem
      have hkey' : r3Key (2 ^ k) W n = p (Sum.inr (Sum.inl a)) := hkey
      have hword : RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j
          (Sum.inr (Sum.inl a)) = RemainingFreqReduction.Task3HB.shortMobius (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) := rfl
      simp only [slotCell, hword, RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
        RemainingFreqReduction.Task3HB.shortMobius, ArithmeticFunction.coe_mk, hmem', hkey', true_and, hlogd, hny,
        ite_true, r3Mu]
      split_ifs
      · have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          (r3_factor_coprime (2 ^ k) (Nat.pos_of_ne_zero hn0))
        rw [hfac.2.2.2.1] at hμ
        rw [hμ]; push_cast; rfl
      · rfl
    · rw [remSep_eval hk (p (Sum.inr (Sum.inr b))) r3U r3U hmem]
      have hmem' : n ∈ Ioc 0 (2 ^ k) := hmem
      have hkey' : r3Key (2 ^ k) W n = p (Sum.inr (Sum.inr b)) := hkey
      have hword : RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j
          (Sum.inr (Sum.inr b)) = (ζ : ArithmeticFunction ℝ) := rfl
      simp only [slotCell, hword, RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
        ArithmeticFunction.coe_mk, hmem', hkey', true_and, hlogd, ite_true,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn0, ite_false, Nat.cast_one, r3U, mul_one]
  · have hkey' : r3Key (2 ^ k) W n ≠ p i := hkey
    rcases i with ⟨⟩ | a | b
    · rw [add_apply, remSep_eval hk _ _ _ hmem, remSep_eval hk _ _ _ hmem]
      simp [slotCell, hkey']
    · rw [remSep_eval hk _ _ _ hmem]
      simp [slotCell, hkey']
    · rw [remSep_eval hk (p (Sum.inr (Sum.inr b))) r3U r3U hmem]
      simp [slotCell, hkey']

theorem agrees_prod_on {ι : Type*} (s : Finset ι) {H : ℕ}
    (f g : ι → ArithmeticFunction ℝ)
    (h : ∀ i ∈ s, RemainingFreqReduction.Task3.Boxes.agrees H (f i) (g i)) :
    RemainingFreqReduction.Task3.Boxes.agrees H (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => intro n _; rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact RemainingFreqReduction.Task3.Boxes.agrees_mul
      (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem boxCell_eq_two_sides {k j W : ℕ} (hk : 2 ≤ k) (d : RemSlots j → Fin (k + 1))
    {p : RemSlots j → ℕ × ℕ} (hgood : isGoodCell k j W d p)
    (t : Finset (RemSlots j)) {n : ℕ} (hn : n ≤ 2 ^ k) :
    boxCell k j W d p n =
      (remLongSide k j W p t false * r3ShortSide (2 ^ k) W p t (slotG false)) n +
      (remLongSide k j W p t true * r3ShortSide (2 ^ k) W p t (slotG true)) n := by
  let H := 2 ^ k
  let P := RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k
  let i0 : RemSlots j := Sum.inl ()
  let rest : Finset (RemSlots j) := (univ : Finset (RemSlots j)).erase i0
  have hsplit : boxCell k j W d p = slotCell k j W d i0 (p i0) *
      ∏ i ∈ rest, slotCell k j W d i (p i) :=
    (Finset.mul_prod_erase univ (fun i => slotCell k j W d i (p i)) (mem_univ i0)).symm
  have hi0_ag : RemainingFreqReduction.Task3.Boxes.agrees H
      (slotCell k j W d i0 (p i0))
      (remSep H P W (p i0) (slotF false i0) (slotG false i0) +
       remSep H P W (p i0) (slotF true i0) (slotG true i0)) := by
    intro m hm
    exact slotCell_eq_remSep_of_good hk d hgood i0 hm
  have hrest_ag : RemainingFreqReduction.Task3.Boxes.agrees H
      (∏ i ∈ rest, slotCell k j W d i (p i))
      (∏ i ∈ rest, remSep H P W (p i) (slotF false i) (slotG false i)) := by
    refine agrees_prod_on rest _ _ fun i hi m hm => ?_
    have hne : i ≠ i0 := (mem_erase.mp hi).1
    have h := slotCell_eq_remSep_of_good hk d hgood i hm
    rcases i with ⟨⟩ | a | b
    · exact absurd rfl hne
    · exact h
    · exact h
  have hrest_eq :
      (∏ i ∈ rest, remSep H P W (p i) (slotF false i) (slotG false i)) =
      (∏ i ∈ rest, remSep H P W (p i) (slotF true i) (slotG true i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i0 := (mem_erase.mp hi).1
    rcases i with ⟨⟩ | a | b
    · exact absurd rfl hne
    · rfl
    · rfl
  have hprod_factor : ∀ σ : Bool,
      (∏ i : RemSlots j, remSep H P W (p i) (slotF σ i) (slotG σ i)) =
        remLongSide k j W p t σ * r3ShortSide H W p t (slotG σ) := by
    intro σ
    unfold remLongSide r3ShortSide remSep
    rw [Finset.prod_mul_distrib, mul_assoc]
    congr 1
    rw [mul_comm]
    exact (Finset.prod_mul_prod_compl t (fun i => r3Rough H W (p i).2 (slotG σ i))).symm
  have hmul := RemainingFreqReduction.Task3.Boxes.agrees_mul hi0_ag hrest_ag n hn
  rw [← hsplit] at hmul
  have hterm1 : remSep H P W (p i0) (slotF false i0) (slotG false i0) *
      (∏ i ∈ rest, remSep H P W (p i) (slotF false i) (slotG false i)) =
      remLongSide k j W p t false * r3ShortSide H W p t (slotG false) := by
    rw [Finset.mul_prod_erase univ (fun i => remSep H P W (p i) (slotF false i) (slotG false i)) (mem_univ i0)]
    exact hprod_factor false
  have hterm2 : remSep H P W (p i0) (slotF true i0) (slotG true i0) *
      (∏ i ∈ rest, remSep H P W (p i) (slotF false i) (slotG false i)) =
      remLongSide k j W p t true * r3ShortSide H W p t (slotG true) := by
    rw [hrest_eq,
      Finset.mul_prod_erase univ (fun i => remSep H P W (p i) (slotF true i) (slotG true i)) (mem_univ i0)]
    exact hprod_factor true
  rw [hmul, add_mul, hterm1, hterm2, add_apply]

/-! ### Bad-cell membership in exceptional sets -/

theorem badCell_support_subset {k j W : ℕ} (hk : 2 ≤ k) (hρ4 : r3Rho (2 ^ k) W ≤ 1 / 4)
    (d : RemSlots j → Fin (k + 1)) {p : RemSlots j → ℕ × ℕ}
    (hbad : ¬ isGoodCell k j W d p) {n : ℕ} (hn1 : 1 ≤ n) (hnH : n < 2 ^ k)
    (hne : boxCell k j W d p n ≠ 0) :
    n ∈ (Ico 1 (2 ^ k)).filter (fun m => ((2 ^ k : ℕ) : ℝ) ^ (1 / 100000000 : ℝ) < (r3S (2 ^ k) m : ℝ)) ∪
        (Ico 1 (2 ^ k)).filter (fun m => ((2 ^ k : ℕ) : ℝ) / (1 + r3Rho (2 ^ k) W) ^ 16 ≤ (m : ℝ)) ∪
        (univ : Finset (RemSlots j)).biUnion (fun i =>
          straddlingSet (2 ^ k) (r3Rho (2 ^ k) W) (2 ^ (d i).val) ∪
          straddlingSet (2 ^ k) (r3Rho (2 ^ k) W) (2 ^ ((d i).val + 1)) ∪
          straddlingSet (2 ^ k) (r3Rho (2 ^ k) W) (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4 + 1)) := by
  set H := 2 ^ k
  set y := RemainingFreqReduction.Task3HB.cutoff H 4
  set ρ := r3Rho H W
  have hHgt1 : 1 < H := by
    have : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega); omega
  have hρpos : 0 < ρ := r3_rho_pos hHgt1 W
  -- By induction on Finset (RemSlots j), extract lower bounds on r3S, n, and each factor m_i | n.
  have hextract : ∀ s : Finset (RemSlots j), ∀ m : ℕ,
      (∏ i ∈ s, slotCell k j W d i (p i)) m ≠ 0 →
      0 < m ∧
      (∏ i ∈ s, r3Base H W (p i).1) ≤ (r3S H m : ℝ) ∧
      (∏ i ∈ s, r3Base H W (p i).1) * (∏ i ∈ s, r3Base H W (p i).2) ≤ (m : ℝ) ∧
      (∀ i ∈ s, ∃ a : ℕ, a ∣ m ∧ slotCell k j W d i (p i) a ≠ 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      rw [Finset.prod_empty, ArithmeticFunction.one_apply] at hm
      split_ifs at hm with hm1
      · subst hm1; simp
        exact_mod_cast (r3_factors H one_pos).2.1
      · exact absurd rfl hm
    | @insert i s hi ih =>
      intro m hm
      rw [Finset.prod_insert hi] at hm
      obtain ⟨a, b, rfl, ha, hb⟩ := r3_mul_ne hm
      obtain ⟨hb0, hbS, hbST, hbFac⟩ := ih b hb
      have ha_info : a ∈ Ioc 0 H ∧ r3Key H W a = p i := by
        unfold slotCell at ha; simp only [ArithmeticFunction.coe_mk] at ha
        split_ifs at ha with hcond
        · exact hcond
        · exact absurd rfl ha
      have ha0 : 0 < a := (mem_Ioc.mp ha_info.1).1
      have haH : a ≤ H := (mem_Ioc.mp ha_info.1).2
      have hfa := r3_factors H ha0
      have hSa_mem : r3S H a ∈ Ioc 0 H := mem_Ioc.mpr ⟨hfa.2.1, (Nat.le_of_dvd ha0 hfa.1).trans haH⟩
      have hTa_mem : r3T H a ∈ Ioc 0 H := mem_Ioc.mpr ⟨hfa.2.2.1, (Nat.le_of_dvd ha0 (Nat.div_dvd_of_dvd hfa.1)).trans haH⟩
      have hSa_lo : r3Base H W (p i).1 ≤ (r3S H a : ℝ) := by
        have hg := (r3_grid_point hHgt1 W _ hSa_mem).2.2.1
        rwa [← congrArg Prod.fst ha_info.2]
      have hTa_lo : r3Base H W (p i).2 ≤ (r3T H a : ℝ) := by
        have hg := (r3_grid_point hHgt1 W _ hTa_mem).2.2.1
        rwa [← congrArg Prod.snd ha_info.2]
      refine ⟨Nat.mul_pos ha0 hb0, ?_, ?_, ?_⟩
      · rw [Finset.prod_insert hi, r3S_mul ha0 hb0, Nat.cast_mul]
        exact mul_le_mul hSa_lo hbS (zero_le_one.trans (Finset.one_le_prod₀ fun z _ => r3_base_ge _ _ _))
          (Nat.cast_nonneg _)
      · rw [Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_mul]
        have hSTa : r3Base H W (p i).1 * r3Base H W (p i).2 ≤ (a : ℝ) := by
          rw [← hfa.2.2.2.1, Nat.cast_mul]
          exact mul_le_mul hSa_lo hTa_lo (zero_le_one.trans (r3_base_ge _ _ _)) (Nat.cast_nonneg _)
        calc
          r3Base H W (p i).1 * (∏ x ∈ s, r3Base H W (p x).1) *
              (r3Base H W (p i).2 * ∏ x ∈ s, r3Base H W (p x).2)
            = (r3Base H W (p i).1 * r3Base H W (p i).2) *
              ((∏ x ∈ s, r3Base H W (p x).1) * ∏ x ∈ s, r3Base H W (p x).2) := by ring
          _ ≤ (a : ℝ) * b := mul_le_mul hSTa hbST
              (mul_nonneg (zero_le_one.trans (Finset.one_le_prod₀ fun _ _ => r3_base_ge _ _ _))
                (zero_le_one.trans (Finset.one_le_prod₀ fun _ _ => r3_base_ge _ _ _)))
              (Nat.cast_nonneg _)
      · intro z hz
        rcases mem_insert.mp hz with rfl | hzs
        · exact ⟨a, dvd_mul_right a b, ha⟩
        · obtain ⟨u, hud, hu⟩ := hbFac z hzs
          exact ⟨u, hud.trans (dvd_mul_left b a), hu⟩
  obtain ⟨_, hS_lo, hST_lo, hFac⟩ := hextract univ n hne
  by_cases h1 : (H : ℝ) ^ (1 / 100000000 : ℝ) < ∏ i : RemSlots j, r3Base H W (p i).1
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn1, hnH⟩, h1.trans_le hS_lo⟩))
  push Not at h1
  by_cases h2 : (H : ℝ) ≤ (1 + ρ) ^ 16 * (∏ i : RemSlots j, r3Base H W (p i).1) *
      (∏ i : RemSlots j, r3Base H W (p i).2)
  · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn1, hnH⟩, ?_⟩))
    rw [div_le_iff₀ (by positivity)]
    have hmul : (∏ i : RemSlots j, r3Base H W (p i).1) * (∏ i : RemSlots j, r3Base H W (p i).2) * (1 + ρ) ^ 16 ≤
        (n : ℝ) * (1 + ρ) ^ 16 := mul_le_mul_of_nonneg_right hST_lo (by positivity)
    linarith
  push Not at h2
  -- Must fail the slot condition for some i!
  have hslot_fail : ¬ ∀ i : RemSlots j,
      (∃ s ∈ r3Fiber H W (p i).1, ∃ t ∈ r3Fiber H W (p i).2, True) ∧
      (∀ s ∈ r3Fiber H W (p i).1, ∀ t ∈ r3Fiber H W (p i).2,
        Nat.log 2 (s * t) = (d i).val ∧ (¬ RemainingFreqReduction.Task3.R2Boxes.smoothSlot i → s * t ≤ y)) :=
    fun h3 => hbad ⟨h1, h2, h3⟩
  push Not at hslot_fail
  obtain ⟨i, hi_fail⟩ := hslot_fail
  obtain ⟨m, hmdvd, hmne⟩ := hFac i (mem_univ i)
  have hm_info : m ∈ Ioc 0 H ∧ r3Key H W m = p i ∧
      Nat.log 2 m = (d i).val ∧ (¬ RemainingFreqReduction.Task3.R2Boxes.smoothSlot i → m ≤ y) := by
    unfold slotCell at hmne
    simp only [ArithmeticFunction.coe_mk] at hmne
    split_ifs at hmne with hcond
    · refine ⟨hcond.1, hcond.2, ?_, ?_⟩
      · simp only [RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
          ArithmeticFunction.coe_mk] at hmne
        split_ifs at hmne with hcop hlog
        · exact hlog
        · exact absurd rfl hmne
        · exact absurd rfl hmne
      · intro hns
        rcases i with _ | a | _
        · simp [RemainingFreqReduction.Task3.R2Boxes.smoothSlot] at hns
        · by_contra hgt
          have hgt' : ¬ m ≤ RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4 := hgt
          have hword : RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j
              (Sum.inr (Sum.inl a)) = RemainingFreqReduction.Task3HB.shortMobius (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) := rfl
          simp only [RemainingFreqReduction.Task3.Boxes.sift, RemainingFreqReduction.Task3.Boxes.slice,
            hword, RemainingFreqReduction.Task3HB.shortMobius, ArithmeticFunction.coe_mk, hgt', ite_false] at hmne
          split_ifs at hmne <;> exact absurd rfl hmne
        · simp [RemainingFreqReduction.Task3.R2Boxes.smoothSlot] at hns
    · exact absurd rfl hmne
  have hm0 : 0 < m := (mem_Ioc.mp hm_info.1).1
  have hmH : m ≤ H := (mem_Ioc.mp hm_info.1).2
  have hfm := r3_factors H hm0
  have hSfib : r3S H m ∈ r3Fiber H W (p i).1 :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hfm.2.1, (Nat.le_of_dvd hm0 hfm.1).trans hmH⟩, congrArg Prod.fst hm_info.2.1⟩
  have hTfib : r3T H m ∈ r3Fiber H W (p i).2 :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hfm.2.2.1, (Nat.le_of_dvd hm0 (Nat.div_dvd_of_dvd hfm.1)).trans hmH⟩,
      congrArg Prod.snd hm_info.2.1⟩
  have hwit : ∃ s ∈ r3Fiber H W (p i).1, ∃ t ∈ r3Fiber H W (p i).2, True := ⟨r3S H m, hSfib, r3T H m, hTfib, trivial⟩
  obtain ⟨s, hs, t, ht, hbadst⟩ := hi_fail hwit
  let L := r3Base H W (p i).1 * r3Base H W (p i).2
  have hLpos : 0 < L := mul_pos (zero_lt_one.trans_le (r3_base_ge _ _ _)) (zero_lt_one.trans_le (r3_base_ge _ _ _))
  have hband_pair : ∀ a ∈ r3Fiber H W (p i).1, ∀ b ∈ r3Fiber H W (p i).2,
      L ≤ ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) < (1 + ρ) ^ 2 * L := by
    intro a ha b hb
    have hga := (r3_bin_eq_iff hHgt1 W (mem_Ioc.mp (mem_filter.mp ha).1).1 (p i).1).mp (mem_filter.mp ha).2
    have hgb := (r3_bin_eq_iff hHgt1 W (mem_Ioc.mp (mem_filter.mp hb).1).1 (p i).2).mp (mem_filter.mp hb).2
    rw [Nat.cast_mul]
    refine ⟨mul_le_mul hga.1 hgb.1 (zero_le_one.trans (r3_base_ge _ _ _)) (Nat.cast_nonneg _), ?_⟩
    have ha_lt : (a : ℝ) < (1 + ρ) * r3Base H W (p i).1 := by
      simpa only [r3Base, pow_succ'] using hga.2
    have hb_lt : (b : ℝ) < (1 + ρ) * r3Base H W (p i).2 := by
      simpa only [r3Base, pow_succ'] using hgb.2
    calc
      (a : ℝ) * b < ((1 + ρ) * r3Base H W (p i).1) * ((1 + ρ) * r3Base H W (p i).2) :=
        mul_lt_mul'' ha_lt hb_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (1 + ρ) ^ 2 * L := by dsimp only [L]; ring
  have hm_bd := hband_pair (r3S H m) hSfib (r3T H m) hTfib
  rw [hfm.2.2.2.1] at hm_bd
  have hst_bd := hband_pair s hs t ht
  have hm_lo2 : 2 ^ (d i).val ≤ m := by
    rw [← hm_info.2.2.1]; exact Nat.pow_log_le_self 2 hm0.ne'
  have hm_hi2 : m < 2 ^ ((d i).val + 1) := by
    rw [← hm_info.2.2.1]; exact Nat.lt_pow_succ_log_self (by decide) m
  have hst_pos : 0 < s * t :=
    Nat.mul_pos (mem_Ioc.mp (mem_filter.mp hs).1).1 (mem_Ioc.mp (mem_filter.mp ht).1).1
  refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩)
  by_cases hlog_eq : Nat.log 2 (s * t) = (d i).val
  · obtain ⟨hns, hst_gt_y⟩ := hbadst hlog_eq
    have hmy : m ≤ y := hm_info.2.2.2 hns
    exact mem_union_right _ (mem_straddlingSet_of_straddle hρpos hρ4 hLpos hn1 hnH hmdvd
      hm_bd.1 hm_bd.2 hm_bd.1 hst_bd.2 (by omega) (by omega))
  · have hcases : s * t < 2 ^ (d i).val ∨ 2 ^ ((d i).val + 1) ≤ s * t := by
      by_contra h
      push Not at h
      have h1 : (d i).val ≤ Nat.log 2 (s * t) := (Nat.le_log_iff_pow_le (by decide) hst_pos.ne').mpr h.1
      have h2 : Nat.log 2 (s * t) < (d i).val + 1 := (Nat.log_lt_iff_lt_pow (by decide) hst_pos.ne').mpr h.2
      omega
    rcases hcases with hlt | hge
    · exact mem_union_left _ (mem_union_left _ (mem_straddlingSet_of_straddle hρpos hρ4 hLpos hn1 hnH hmdvd
        hm_bd.1 hm_bd.2 hst_bd.1 hm_bd.2 hlt hm_lo2))
    · exact mem_union_left _ (mem_union_right _ (mem_straddlingSet_of_straddle hρpos hρ4 hLpos hn1 hnH hmdvd
        hm_bd.1 hm_bd.2 hm_bd.1 hst_bd.2 hm_hi2 hge))

/-! ### Envelopes and physical parameters for good cells -/

theorem remSmooth_slot_bound {H P W q : ℕ} (hL : 1 ≤ Real.log H) {j : ℕ} (σ : Bool)
    (i : RemSlots j) (n : ℕ) :
    |remSmooth H P W q (slotF σ i) n| ≤
      (match i with
       | .inl _ => Real.log H * ((ζ : ArithmeticFunction ℕ) n : ℝ)
       | .inr (.inl _) => 1 * (sqfreeNat n : ℝ)
       | .inr (.inr _) => 1 * ((ζ : ArithmeticFunction ℕ) n : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ArithmeticFunction.map_zero, abs_zero]
    rcases i with _ | _ | _ <;> simp [sqfreeNat]
  rw [remSmooth_eval]
  have hmask : |smoothMask (r3Primes H : Set ℕ) n| ≤ 1 := by
    rw [smoothMask_apply]; split_ifs <;> norm_num
  split_ifs with h
  · have hn1 : 1 ≤ n := (mem_Ioc.mp (mem_filter.mp h.1).1).1
    have hnH : n ≤ H := (mem_Ioc.mp (mem_filter.mp h.1).1).2
    rw [abs_mul]
    rcases i with ⟨⟩ | a | b
    · simp only [ArithmeticFunction.zeta_apply, hn0, ite_false, Nat.cast_one, mul_one]
      refine (mul_le_of_le_one_left (abs_nonneg _) hmask).trans ?_
      cases σ
      · simp only [slotF, Bool.false_eq_true, ite_false, r3Log]
        rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
        exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnH)
      · simp only [slotF, ite_true, r3U, abs_one]; exact hL
    · simp only [one_mul, sqfreeNat, ArithmeticFunction.coe_mk]
      refine (mul_le_of_le_one_left (abs_nonneg _) hmask).trans ?_
      simp only [slotF, r3Mu]
      by_cases hsf : Squarefree n
      · rw [ite_eq_left hsf, Nat.cast_one]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      · rw [ite_eq_right hsf, Nat.cast_zero, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
        simp
    · simp only [ArithmeticFunction.zeta_apply, hn0, ite_false, Nat.cast_one, mul_one, slotF, r3U, abs_one]
      linarith
  · rw [abs_zero]
    rcases i with _ | _ | _ <;> positivity

theorem r3Rough_slot_bound {H W q : ℕ} (hL : 1 ≤ Real.log H) {j : ℕ} (σ : Bool)
    (i : RemSlots j) (n : ℕ) :
    |r3Rough H W q (slotG σ i) n| ≤
      (match i with
       | .inl _ => Real.log H * ((ζ : ArithmeticFunction ℕ) n : ℝ)
       | .inr (.inl _) => 1 * (sqfreeNat n : ℝ)
       | .inr (.inr _) => 1 * ((ζ : ArithmeticFunction ℕ) n : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ArithmeticFunction.map_zero, abs_zero]
    rcases i with _ | _ | _ <;> simp [sqfreeNat]
  rw [r3Rough_eval]
  have hmask : |roughMask (r3Primes H : Set ℕ) n| ≤ 1 := by
    rw [roughMask_apply]; split_ifs <;> norm_num
  split_ifs with h
  · have hn1 : 1 ≤ n := (mem_Ioc.mp (mem_filter.mp h).1).1
    have hnH : n ≤ H := (mem_Ioc.mp (mem_filter.mp h).1).2
    rw [abs_mul]
    rcases i with ⟨⟩ | a | b
    · simp only [ArithmeticFunction.zeta_apply, hn0, ite_false, Nat.cast_one, mul_one]
      refine (mul_le_of_le_one_left (abs_nonneg _) hmask).trans ?_
      cases σ
      · simp only [slotG, Bool.false_eq_true, ite_false, r3U, abs_one]; exact hL
      · simp only [slotG, ite_true, r3Log]
        rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
        exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnH)
    · simp only [one_mul, sqfreeNat, ArithmeticFunction.coe_mk]
      refine (mul_le_of_le_one_left (abs_nonneg _) hmask).trans ?_
      simp only [slotG, r3Mu]
      by_cases hsf : Squarefree n
      · rw [ite_eq_left hsf, Nat.cast_one]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      · rw [ite_eq_right hsf, Nat.cast_zero, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
        simp
    · simp only [ArithmeticFunction.zeta_apply, hn0, ite_false, Nat.cast_one, mul_one, slotG, r3U, abs_one]
      linarith
  · rw [abs_zero]
    rcases i with _ | _ | _ <;> positivity

theorem shortSide_envelope4 {H W j : ℕ} (hj : j ≤ 3) (hL : 1 ≤ Real.log H)
    (p : RemSlots j → ℕ × ℕ) (t : Finset (RemSlots j)) (σ : Bool) :
    R4Envelope H 4 (r3ShortSide H W p t (slotG σ)) := by
  intro n
  have h1 := slot_prod_le_log_tau4 hj hL t (fun i => r3Rough H W (p i).2 (slotG σ i))
    (fun i _ m => r3Rough_slot_bound hL σ i m) n
  refine h1.trans ?_
  rw [mul_pow]
  have hL4 : Real.log H ≤ (Real.log H) ^ 4 := le_self_pow₀ hL (by decide)
  exact mul_le_mul_of_nonneg_right hL4 (by positivity)

theorem remLongSide_envelope7 {k j W : ℕ} (hj : j ≤ 3) (hL : 1 ≤ Real.log ((2 ^ k : ℕ) : ℝ))
    (p : RemSlots j → ℕ × ℕ) (t : Finset (RemSlots j)) (σ : Bool) (m : ℕ) :
    |remLongSide k j W p t σ m| ≤ (Real.log ((2 ^ k : ℕ) : ℝ) * (m.divisors.card : ℝ)) ^ 7 := by
  unfold remLongSide
  refine long_side_coprime_bound hL
    (prod_smooth_supp univ _ fun i _ x hx => remSmooth_supp hx)
    (shortSide_rough_supp (2 ^ k) W p tᶜ (slotG σ))
    (fun x => slot_prod_le_log_tau4 hj hL univ _ (fun i _ y => remSmooth_slot_bound hL σ i y) x)
    (fun x => slot_prod_le_log_tau4 hj hL tᶜ _ (fun i _ y => r3Rough_slot_bound hL σ i y) x) m

theorem goodCell_prod_envelope7 {k j W : ℕ} (hj : j ≤ 3) (hL : 1 ≤ Real.log ((2 ^ k : ℕ) : ℝ))
    (p : RemSlots j → ℕ × ℕ) (t : Finset (RemSlots j)) (σ : Bool) (n : ℕ) :
    |(remLongSide k j W p t σ * r3ShortSide (2 ^ k) W p t (slotG σ)) n| ≤
      (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 7 * (n.divisors.card : ℝ) ^ 7 := by
  have heq : remLongSide k j W p t σ * r3ShortSide (2 ^ k) W p t (slotG σ) =
      (∏ i : RemSlots j, remSmooth (2 ^ k) (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W
        (p i).1 (slotF σ i)) * r3ShortSide (2 ^ k) W p univ (slotG σ) := by
    unfold remLongSide r3ShortSide
    rw [mul_assoc, mul_comm (∏ i ∈ tᶜ, _) (∏ i ∈ t, _), Finset.prod_mul_prod_compl t]
  rw [heq, ← mul_pow]
  refine long_side_coprime_bound hL
    (prod_smooth_supp univ _ fun i _ x hx => remSmooth_supp hx)
    (shortSide_rough_supp (2 ^ k) W p univ (slotG σ))
    (fun x => slot_prod_le_log_tau4 hj hL univ _ (fun i _ y => remSmooth_slot_bound hL σ i y) x)
    (fun x => slot_prod_le_log_tau4 hj hL univ _ (fun i _ y => r3Rough_slot_bound hL σ i y) x) n

def remSProd (H W j : ℕ) (p : RemSlots j → ℕ × ℕ) : ℝ :=
  ∏ i : RemSlots j, r3Base H W (p i).1

def remTProd {j : ℕ} (H W : ℕ) (p : RemSlots j → ℕ × ℕ) (t : Finset (RemSlots j)) : ℝ :=
  r3N₀ t (r3TBase H W p)

def goodCellSide (H W j : ℕ) (p : RemSlots j → ℕ × ℕ) (t₀ : Finset (RemSlots j)) :
    Finset (RemSlots j) :=
  if remTProd H W p t₀ ≤ remSProd H W j p * remTProd H W p t₀ᶜ then t₀ else t₀ᶜ

def goodCellNRaw (H W j : ℕ) (p : RemSlots j → ℕ × ℕ) (t₀ : Finset (RemSlots j)) : ℝ :=
  remTProd H W p (goodCellSide H W j p t₀)

def goodCellMRaw (H W j : ℕ) (p : RemSlots j → ℕ × ℕ) (t₀ : Finset (RemSlots j)) : ℝ :=
  remSProd H W j p * remTProd H W p (goodCellSide H W j p t₀)ᶜ

def goodCellN (H W j : ℕ) (p : RemSlots j → ℕ × ℕ) (t₀ : Finset (RemSlots j)) : ℕ :=
  r3Left (goodCellNRaw H W j p t₀)

def goodCellM (H W j : ℕ) (p : RemSlots j → ℕ × ℕ) (t₀ : Finset (RemSlots j)) : ℕ :=
  r3Left (goodCellMRaw H W j p t₀)

theorem two_pow_eq_rpow_div {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (2 : ℝ) ^ a = (((2 ^ k : ℕ) : ℝ)) ^ (a / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [hk0]

set_option maxHeartbeats 800000 in
theorem goodCell_sides_props {k j W P_small : ℕ} (hk : 100000000 ≤ k) (hj : j ≤ 3)
    (hρ16 : (1 + r3Rho (2 ^ k) W) ^ 16 ≤ (3 / 2 : ℝ))
    (hL : 2 ≤ Real.log ((2 ^ k : ℕ) : ℝ))
    (h2mem : 2 ∈ r3Primes (2 ^ k))
    (d : RemSlots j → Fin (k + 1)) (t₀ : Finset (RemSlots j))
    (hLsum_lo : (1 - 1 / 10000000 : ℝ) * (k : ℝ) ≤ ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ))
    (hPlow : ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ P_small <
      (2 : ℝ) ^ (∑ i : RemSlots j, (d i).val + 8))
    (ht0_lo : (∑ i : RemSlots j, (d i).val) ≤ 3 * (∑ i ∈ t₀, (d i).val))
    (ht0_hi : 2 * (∑ i ∈ t₀, (d i).val) ≤ (∑ i : RemSlots j, (d i).val))
    {p : RemSlots j → ℕ × ℕ} (hgood : isGoodCell k j W d p) :
    let H := 2 ^ k
    let t := goodCellSide H W j p t₀
    let N := goodCellN H W j p t₀
    let M := goodCellM H W j p t₀
    ((H : ℝ) ^ (333 / 1000 : ℝ) ≤ r3N₀ t (r3TBase H W p)) ∧
    (r3N₀ t (r3TBase H W p) ≤ (H : ℝ)) ∧
    (∀ i ∈ t, r3Base H W (p i).2 ≤ (H : ℝ)) ∧
    (|r6Log H N - ((∑ i ∈ t₀, (d i).val : ℕ) : ℝ) / (k : ℝ)| ≤ 1 / 1000000) ∧
    (∀ σ : Bool,
      R4Physical H (P_small + 10) M N (remLongSide k j W p t σ) (r3ShortSide H W p t (slotG σ)) ∧
      R4Envelope H 4 (r3ShortSide H W p t (slotG σ)) ∧
      (∀ r, hbCentered H r (remLongSide k j W p t σ * r3ShortSide H W p t (slotG σ)) =
        r4Rect H M N (remLongSide k j W p t σ) (r3ShortSide H W p t (slotG σ)) r) ∧
      (∀ n, |(remLongSide k j W p t σ * r3ShortSide H W p t (slotG σ)) n| ≤
        (Real.log H) ^ 7 * (n.divisors.card : ℝ) ^ 7)) := by
  set H := 2 ^ k
  set ρ := r3Rho H W
  set t := goodCellSide H W j p t₀
  set Nraw := goodCellNRaw H W j p t₀
  set Mraw := goodCellMRaw H W j p t₀
  set N := goodCellN H W j p t₀
  set M := goodCellM H W j p t₀
  set D_t := ∑ i ∈ t₀, (d i).val
  set D_c := ∑ i ∈ t₀ᶜ, (d i).val
  set Lsum := ∑ i : RemSlots j, (d i).val
  have hHgt1 : 1 < H := by
    have : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega); omega
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hHgt1
  have hHpos : (0 : ℝ) < H := zero_lt_one.trans hH1
  have hLpos : 0 < Real.log H := by linarith
  have hL1 : 1 ≤ Real.log H := by linarith
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hρ0 : 0 ≤ ρ := r3_rho_nonneg H W
  have hρ1 : 1 ≤ 1 + ρ := le_add_of_nonneg_right hρ0
  have hcard_univ : (univ : Finset (RemSlots j)).card ≤ 8 := by
    simp [RemSlots, RemainingFreqReduction.Task3.Boxes.slots]; omega
  have hS_ge1 : ∀ i : RemSlots j, 1 ≤ r3Base H W (p i).1 := fun i => r3_base_ge H W (p i).1
  have hT_ge1 : ∀ i : RemSlots j, 1 ≤ r3Base H W (p i).2 := fun i => r3_base_ge H W (p i).2
  have hSprod_ge1 : 1 ≤ remSProd H W j p := Finset.one_le_prod₀ fun i _ => hS_ge1 i
  have hSprod_le : remSProd H W j p ≤ (H : ℝ) ^ (1 / 100000000 : ℝ) := hgood.1
  have hST_ltH : (1 + ρ) ^ 16 * remSProd H W j p * (∏ i : RemSlots j, r3Base H W (p i).2) < (H : ℝ) :=
    hgood.2.1
  -- Per-slot band comparison with 2^(d i)
  have hslot_band : ∀ i : RemSlots j,
      (2 : ℝ) ^ (d i).val ≤ (1 + ρ) ^ 2 * (r3Base H W (p i).1 * r3Base H W (p i).2) ∧
      r3Base H W (p i).1 * r3Base H W (p i).2 ≤ 2 * (2 : ℝ) ^ (d i).val := by
    intro i
    obtain ⟨⟨s, hs, t_el, ht_el, _⟩, hslot⟩ := hgood.2.2 i
    have hlog := (hslot s hs t_el ht_el).1
    have hs0 : 0 < s := (mem_Ioc.mp (mem_filter.mp hs).1).1
    have ht0 : 0 < t_el := (mem_Ioc.mp (mem_filter.mp ht_el).1).1
    have hst0 : 0 < s * t_el := Nat.mul_pos hs0 ht0
    have hgs := (r3_bin_eq_iff hHgt1 W hs0 (p i).1).mp (mem_filter.mp hs).2
    have hgt := (r3_bin_eq_iff hHgt1 W ht0 (p i).2).mp (mem_filter.mp ht_el).2
    have hs_lt : (s : ℝ) < (1 + ρ) * r3Base H W (p i).1 := by simpa only [r3Base, pow_succ'] using hgs.2
    have ht_lt : (t_el : ℝ) < (1 + ρ) * r3Base H W (p i).2 := by simpa only [r3Base, pow_succ'] using hgt.2
    have hlo2 : (2 : ℝ) ^ (d i).val ≤ ((s * t_el : ℕ) : ℝ) := by
      rw [← hlog]; exact_mod_cast Nat.pow_log_le_self 2 hst0.ne'
    have hhi2 : ((s * t_el : ℕ) : ℝ) < 2 * (2 : ℝ) ^ (d i).val := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s * t_el)
      rw [hlog, pow_succ'] at this
      exact_mod_cast this
    rw [Nat.cast_mul] at hlo2 hhi2
    constructor
    · have hmul : (s : ℝ) * t_el < ((1 + ρ) * r3Base H W (p i).1) * ((1 + ρ) * r3Base H W (p i).2) :=
        mul_lt_mul'' hs_lt ht_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have heq : ((1 + ρ) * r3Base H W (p i).1) * ((1 + ρ) * r3Base H W (p i).2) =
          (1 + ρ) ^ 2 * (r3Base H W (p i).1 * r3Base H W (p i).2) := by ring
      linarith
    · have hmul : r3Base H W (p i).1 * r3Base H W (p i).2 ≤ (s : ℝ) * t_el :=
        mul_le_mul hgs.1 hgt.1 (zero_le_one.trans (hT_ge1 i)) (Nat.cast_nonneg _)
      linarith
  -- Subset product bounds
  have hsub_lo : ∀ u : Finset (RemSlots j),
      (2 : ℝ) ^ (∑ i ∈ u, (d i).val) ≤
        (1 + ρ) ^ 16 * (∏ i ∈ u, r3Base H W (p i).1) * remTProd H W p u := by
    intro u
    have hucard : 2 * u.card ≤ 16 := by
      have := Finset.card_le_card (Finset.subset_univ u); omega
    calc
      (2 : ℝ) ^ (∑ i ∈ u, (d i).val) = ∏ i ∈ u, (2 : ℝ) ^ (d i).val := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i ∈ u, ((1 + ρ) ^ 2 * (r3Base H W (p i).1 * r3Base H W (p i).2)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hslot_band i).1)
      _ = ((1 + ρ) ^ 2) ^ u.card * ((∏ i ∈ u, r3Base H W (p i).1) * remTProd H W p u) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib]; rfl
      _ = (1 + ρ) ^ (2 * u.card) * (∏ i ∈ u, r3Base H W (p i).1) * remTProd H W p u := by
        rw [← pow_mul, mul_assoc]
      _ ≤ (1 + ρ) ^ 16 * (∏ i ∈ u, r3Base H W (p i).1) * remTProd H W p u := by
        have h1 : (1 + ρ) ^ (2 * u.card) ≤ (1 + ρ) ^ 16 := pow_le_pow_right₀ hρ1 hucard
        have hnn : 0 ≤ (∏ i ∈ u, r3Base H W (p i).1) * remTProd H W p u :=
          mul_nonneg (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hS_ge1 i))
            (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hT_ge1 i))
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 hnn
  have hsub_hi : ∀ u : Finset (RemSlots j),
      remTProd H W p u ≤ (2 : ℝ) ^ ((∑ i ∈ u, (d i).val) + 8) := by
    intro u
    have hucard : u.card ≤ 8 := (Finset.card_le_card (Finset.subset_univ u)).trans hcard_univ
    calc
      remTProd H W p u ≤ (∏ i ∈ u, r3Base H W (p i).1) * remTProd H W p u :=
        le_mul_of_one_le_left (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hT_ge1 i))
          (Finset.one_le_prod₀ fun i _ => hS_ge1 i)
      _ = ∏ i ∈ u, (r3Base H W (p i).1 * r3Base H W (p i).2) := by
        rw [Finset.prod_mul_distrib]; rfl
      _ ≤ ∏ i ∈ u, (2 * (2 : ℝ) ^ (d i).val) :=
        Finset.prod_le_prod₀ (fun i _ => mul_nonneg (zero_le_one.trans (hS_ge1 i))
          (zero_le_one.trans (hT_ge1 i))) (fun i _ => (hslot_band i).2)
      _ = (2 : ℝ) ^ u.card * (2 : ℝ) ^ (∑ i ∈ u, (d i).val) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ (∑ i ∈ u, (d i).val) := by
        gcongr; norm_num
      _ = (2 : ℝ) ^ ((∑ i ∈ u, (d i).val) + 8) := by rw [pow_add, mul_comm]
  have hSsub_le : ∀ u : Finset (RemSlots j), ∏ i ∈ u, r3Base H W (p i).1 ≤ remSProd H W j p := by
    intro u
    unfold remSProd
    rw [← Finset.prod_mul_prod_compl u]
    exact le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hS_ge1 i))
      (Finset.one_le_prod₀ fun i _ => hS_ge1 i)
  have hDt_le_Dc : D_t ≤ D_c := by
    have hadd : D_t + D_c = Lsum := Finset.sum_add_sum_compl t₀ (fun i => (d i).val)
    omega
  -- Establish Nraw <= Mraw, Nraw * Mraw = S_prod * T_prod, and bounds on Nraw
  have hNM_prod : Nraw * Mraw = remSProd H W j p * (∏ i : RemSlots j, r3Base H W (p i).2) := by
    dsimp only [Nraw, Mraw, goodCellNRaw, goodCellMRaw, remTProd, r3N₀, r3TBase]
    rw [mul_left_comm, Finset.prod_mul_prod_compl t]
  have hN_le_M_raw : Nraw ≤ Mraw := by
    dsimp only [Nraw, Mraw, goodCellNRaw, goodCellMRaw, goodCellSide]
    split_ifs with hcmp
    · exact hcmp
    · push Not at hcmp
      rw [compl_compl]
      have h1 : remTProd H W p t₀ᶜ ≤ remSProd H W j p * remTProd H W p t₀ᶜ :=
        le_mul_of_one_le_left (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hT_ge1 i)) hSprod_ge1
      have h2 : remTProd H W p t₀ ≤ remSProd H W j p * remTProd H W p t₀ :=
        le_mul_of_one_le_left (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hT_ge1 i)) hSprod_ge1
      linarith
  have hNraw_hi : Nraw ≤ (2 : ℝ) ^ (D_t + 8) := by
    dsimp only [Nraw, goodCellNRaw, goodCellSide]
    split_ifs with hcmp
    · exact hsub_hi t₀
    · push Not at hcmp
      have h1 : remTProd H W p t₀ᶜ ≤ remSProd H W j p * remTProd H W p t₀ᶜ :=
        le_mul_of_one_le_left (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hT_ge1 i)) hSprod_ge1
      exact (h1.trans hcmp.le).trans (hsub_hi t₀)
  have hNraw_lo_dt : (2 : ℝ) ^ D_t ≤ (3 / 2 : ℝ) * (H : ℝ) ^ (1 / 100000000 : ℝ) * Nraw := by
    have hgen : ∀ u : Finset (RemSlots j), D_t ≤ ∑ i ∈ u, (d i).val →
        (2 : ℝ) ^ D_t ≤ (3 / 2 : ℝ) * (H : ℝ) ^ (1 / 100000000 : ℝ) * remTProd H W p u := by
      intro u hu
      have hpow : (2 : ℝ) ^ D_t ≤ (2 : ℝ) ^ (∑ i ∈ u, (d i).val) := pow_le_pow_right₀ (by norm_num) hu
      refine hpow.trans ((hsub_lo u).trans ?_)
      have hTnn : 0 ≤ remTProd H W p u := zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hT_ge1 i)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hρ16 ((hSsub_le u).trans hSprod_le)
          (zero_le_one.trans (Finset.one_le_prod₀ fun i _ => hS_ge1 i)) (by norm_num)) hTnn
    dsimp only [Nraw, goodCellNRaw, goodCellSide]
    split_ifs with hcmp
    · exact hgen t₀ le_rfl
    · exact hgen t₀ᶜ hDt_le_Dc
  -- Compare (2 : ℝ)^D_t with H^(D_t / k)
  have h2Dt_eq : (2 : ℝ) ^ D_t = (H : ℝ) ^ ((D_t : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact two_pow_eq_rpow_div hkpos (D_t : ℝ)
  have hDt_div_lo : (1 / 3 - 1 / 30000000 : ℝ) ≤ (D_t : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkR]
    have h1 : (Lsum : ℝ) ≤ 3 * (D_t : ℝ) := by exact_mod_cast ht0_lo
    linarith
  have hNraw_ge_rpow : (H : ℝ) ^ (333 / 1000 : ℝ) ≤ Nraw := by
    have hexp_gap : (3 / 2 : ℝ) ≤ (H : ℝ) ^ (333 / 1000000 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((333 / 1000000 : ℝ) * (k : ℝ)) := by
        conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hk' : (100000000 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have h2 : (2 : ℝ) ^ ((333 / 1000000 : ℝ) * (k : ℝ)) = (H : ℝ) ^ (333 / 1000000 : ℝ) := by
        rw [two_pow_eq_rpow_div hkpos]
        congr 1; field_simp [hkR.ne']
      linarith
    have hmul : (3 / 2 : ℝ) * (H : ℝ) ^ (1 / 100000000 : ℝ) * (H : ℝ) ^ (333 / 1000 : ℝ) ≤
        (H : ℝ) ^ ((D_t : ℝ) / (k : ℝ)) := by
      calc
        (3 / 2 : ℝ) * (H : ℝ) ^ (1 / 100000000 : ℝ) * (H : ℝ) ^ (333 / 1000 : ℝ)
          ≤ (H : ℝ) ^ (333 / 1000000 : ℝ) * (H : ℝ) ^ (1 / 100000000 : ℝ) * (H : ℝ) ^ (333 / 1000 : ℝ) := by
            gcongr
        _ = (H : ℝ) ^ (333 / 1000000 + 1 / 100000000 + 333 / 1000 : ℝ) := by
            rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
        _ ≤ (H : ℝ) ^ ((D_t : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hH1.le (by linarith)
    rw [← h2Dt_eq] at hmul
    exact le_of_mul_le_mul_left (hmul.trans hNraw_lo_dt) (by positivity)
  have hNraw_ge16 : (16 : ℝ) ≤ Nraw := by
    have h1 : (16 : ℝ) ≤ (H : ℝ) ^ (333 / 1000 : ℝ) := by
      have h2 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h2, two_pow_eq_rpow_div hkpos]
      refine Real.rpow_le_rpow_of_exponent_le hH1.le ?_
      rw [div_le_iff₀ hkR]
      have hk' : (100000000 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact h1.trans hNraw_ge_rpow
  have hMraw_ge16 : (16 : ℝ) ≤ Mraw := hNraw_ge16.trans hN_le_M_raw
  have hN_lt : (N : ℝ) < Nraw := r3_left_lt (by linarith)
  have hM_lt : (M : ℝ) < Mraw := r3_left_lt (by linarith)
  have hN_ge_34 : (3 / 4 : ℝ) * Nraw ≤ (N : ℝ) := by
    have := r3_le_left_add_one Nraw
    change Nraw ≤ (N : ℝ) + 1 at this
    linarith
  have hM_ge_34 : (3 / 4 : ℝ) * Mraw ≤ (M : ℝ) := by
    have := r3_le_left_add_one Mraw
    change Mraw ≤ (M : ℝ) + 1 at this
    linarith
  have hN_ge4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_le_M : N ≤ M := by
    unfold N M goodCellN goodCellM r3Left
    exact Nat.sub_le_sub_right (Nat.ceil_mono hN_le_M_raw) 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- N * M < H
  have hNM_ltH : (N : ℝ) * (M : ℝ) < (H : ℝ) := by
    have h1 : (N : ℝ) * (M : ℝ) < Nraw * Mraw :=
      mul_lt_mul'' hN_lt hM_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : Nraw * Mraw ≤ (1 + ρ) ^ 16 * (Nraw * Mraw) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hρ1)
    rw [hNM_prod] at h2
    linarith [hST_ltH]
  have hMN_le_H : M * N ≤ H := by
    have : ((M * N : ℕ) : ℝ) < (H : ℝ) := by rw [Nat.cast_mul, mul_comm]; exact hNM_ltH
    exact (Nat.cast_lt.mp this).le
  have hN_raw_le_H : Nraw ≤ (H : ℝ) := by
    have h1 : Nraw ≤ Nraw * Mraw := le_mul_of_one_le_right (by linarith) (by linarith)
    have h2 : Nraw * Mraw ≤ (1 + ρ) ^ 16 * (Nraw * Mraw) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hρ1)
    rw [hNM_prod] at h2
    linarith [hST_ltH]
  have hTi_le_H : ∀ i ∈ t, r3Base H W (p i).2 ≤ (H : ℝ) := by
    intro i hi
    have h1 : r3Base H W (p i).2 ≤ Nraw := by
      change r3Base H W (p i).2 ≤ ∏ z ∈ t, r3Base H W (p z).2
      rw [← Finset.mul_prod_erase t (fun z => r3Base H W (p z).2) hi]
      exact le_mul_of_one_le_right (zero_le_one.trans (hT_ge1 i))
        (Finset.one_le_prod₀ fun z _ => hT_ge1 z)
    exact h1.trans hN_raw_le_H
  -- |r6Log H N - D_t / k| <= 1 / 1000000
  have hlog_near : |r6Log H N - (D_t : ℝ) / (k : ℝ)| ≤ 1 / 1000000 := by
    rw [abs_le]
    have hlogH_pos : 0 < Real.log (H : ℝ) := hLpos
    constructor
    · -- Lower bound: (N : ℝ) >= H^(D_t/k - 1/100000000 - 2/k)
      have hN_lo : (H : ℝ) ^ ((D_t : ℝ) / (k : ℝ) - 1 / 100000000 - 2 / (k : ℝ)) ≤ (N : ℝ) := by
        have h1 : (2 : ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) := by norm_num
        have h2 : (H : ℝ) ^ (-(2 : ℝ) / (k : ℝ)) = (1 / 4 : ℝ) := by
          rw [← h1, two_pow_eq_rpow_div hkpos (-2 : ℝ)]
        calc
          (H : ℝ) ^ ((D_t : ℝ) / (k : ℝ) - 1 / 100000000 - 2 / (k : ℝ))
            = (H : ℝ) ^ (-(2 : ℝ) / (k : ℝ)) * ((H : ℝ) ^ ((D_t : ℝ) / (k : ℝ)) / (H : ℝ) ^ (1 / 100000000 : ℝ)) := by
              rw [← Real.rpow_sub hHpos, ← Real.rpow_add hHpos]
              congr 1; ring
          _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ D_t / (H : ℝ) ^ (1 / 100000000 : ℝ)) := by rw [h2, h2Dt_eq]
          _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ D_t / ((3 / 2 : ℝ) * (H : ℝ) ^ (1 / 100000000 : ℝ))) := by
              have hnn : 0 ≤ (2 : ℝ) ^ D_t / (H : ℝ) ^ (1 / 100000000 : ℝ) := by positivity
              have heq : (1 / 2 : ℝ) * ((2 : ℝ) ^ D_t / ((3 / 2 : ℝ) * (H : ℝ) ^ (1 / 100000000 : ℝ))) =
                  (1 / 3 : ℝ) * ((2 : ℝ) ^ D_t / (H : ℝ) ^ (1 / 100000000 : ℝ)) := by ring
              rw [heq]; linarith
          _ ≤ (1 / 2 : ℝ) * Nraw := by
              gcongr
              rw [div_le_iff₀ (by positivity)]
              linarith [hNraw_lo_dt]
          _ ≤ (N : ℝ) := by linarith
      have hlg := Real.log_le_log (Real.rpow_pos_of_pos hHpos _) hN_lo
      rw [Real.log_rpow hHpos] at hlg
      have hdiv := (le_div_iff₀ hlogH_pos).mpr hlg
      change (D_t : ℝ) / (k : ℝ) - 1 / 100000000 - 2 / (k : ℝ) ≤ r6Log H N at hdiv
      have hk' : (100000000 : ℝ) ≤ k := by exact_mod_cast hk
      have h2k : (2 : ℝ) / (k : ℝ) ≤ 2 / 100000000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk'
      linarith
    · -- Upper bound: (N : ℝ) <= 2^(D_t + 8) = H^((D_t + 8) / k)
      have hN_hi : (N : ℝ) ≤ (H : ℝ) ^ (((D_t : ℝ) + 8) / (k : ℝ)) := by
        have h1 : (2 : ℝ) ^ (D_t + 8) = (H : ℝ) ^ (((D_t : ℝ) + 8) / (k : ℝ)) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat]
          exact two_pow_eq_rpow_div hkpos ((D_t : ℝ) + 8)
        linarith
      have hlg := Real.log_le_log hNpos hN_hi
      rw [Real.log_rpow hHpos] at hlg
      have hdiv := (div_le_iff₀ hlogH_pos).mpr hlg
      change r6Log H N ≤ ((D_t : ℝ) + 8) / (k : ℝ) at hdiv
      have hk' : (100000000 : ℝ) ≤ k := by exact_mod_cast hk
      have h8k : (8 : ℝ) / (k : ℝ) ≤ 8 / 100000000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk'
      rw [add_div] at hdiv
      linarith
  -- Exponent and half bounds for R4Physical
  have hN_half : (N : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (N : ℝ) ^ 2 ≤ (H : ℝ) := by
      have h1 : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN_le_M
      nlinarith [hNM_ltH]
    calc
      (N : ℝ) = Real.sqrt ((N : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg N)).symm
      _ ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt hsq
      _ = (H : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (H : ℝ)
  have hexp : 333 / 1000 ≤ Real.log (N : ℝ) / Real.log (H : ℝ) ∧
      Real.log (N : ℝ) / Real.log (H : ℝ) ≤ 1 / 2 := by
    constructor
    · have hlo := (abs_le.mp hlog_near).1
      change -(1 / 1000000 : ℝ) ≤ Real.log (N : ℝ) / Real.log (H : ℝ) - (D_t : ℝ) / (k : ℝ) at hlo
      linarith
    · rw [div_le_iff₀ hLpos]
      have hlg := Real.log_le_log hNpos hN_half
      rw [Real.log_rpow hHpos] at hlg
      linarith
  -- Lower bound: (H : ℝ) <= 4 * M * N * (Real.log H)^(P_small + 10)
  have hlower : (H : ℝ) ≤ 4 * (M : ℝ) * (N : ℝ) * (Real.log (H : ℝ)) ^ (P_small + 10) := by
    have h2L : (2 : ℝ) ^ Lsum ≤ (3 / 2 : ℝ) * (Nraw * Mraw) := by
      have hu := hsub_lo univ
      rw [mul_assoc] at hu
      have hprod_eq : (∏ i : RemSlots j, r3Base H W (p i).1) * remTProd H W p univ = Nraw * Mraw := by
        rw [hNM_prod]; rfl
      rw [hprod_eq] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right hρ16 (by positivity))
    have hNM_raw_le : Nraw * Mraw ≤ 4 * (M : ℝ) * (N : ℝ) := by
      have h1 : Nraw ≤ 2 * (N : ℝ) := by linarith only [hN_ge_34, hNraw_ge16]
      have h2 : Mraw ≤ 2 * (M : ℝ) := by linarith only [hM_ge_34, hMraw_ge16]
      calc
        Nraw * Mraw ≤ (2 * (N : ℝ)) * (2 * (M : ℝ)) :=
          mul_le_mul h1 h2 (by linarith only [hMraw_ge16]) (by positivity)
        _ = 4 * (M : ℝ) * (N : ℝ) := by ring
    have hpow8 : (2 : ℝ) ^ (Lsum + 8) = 256 * (2 : ℝ) ^ Lsum := by rw [pow_add]; ring
    have hH_div : (H : ℝ) / (Real.log (H : ℝ)) ^ P_small ≤ 1536 * (M : ℝ) * (N : ℝ) := by
      calc
        (H : ℝ) / (Real.log (H : ℝ)) ^ P_small ≤ (2 : ℝ) ^ (Lsum + 8) := hPlow.le
        _ = 256 * (2 : ℝ) ^ Lsum := hpow8
        _ ≤ 256 * ((3 / 2 : ℝ) * (Nraw * Mraw)) := by gcongr
        _ ≤ 256 * ((3 / 2 : ℝ) * (4 * (M : ℝ) * (N : ℝ))) := by gcongr
        _ = 1536 * (M : ℝ) * (N : ℝ) := by ring
    have hL10 : (1536 : ℝ) ≤ 4 * (Real.log (H : ℝ)) ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ (Real.log (H : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) hL 10
      norm_num at this
      linarith
    rw [div_le_iff₀ (by positivity)] at hH_div
    rw [pow_add]
    calc
      (H : ℝ) ≤ 1536 * (M : ℝ) * (N : ℝ) * (Real.log (H : ℝ)) ^ P_small := hH_div
      _ ≤ (4 * (Real.log (H : ℝ)) ^ 10) * (M : ℝ) * (N : ℝ) * (Real.log (H : ℝ)) ^ P_small := by gcongr
      _ = 4 * (M : ℝ) * (N : ℝ) * ((Real.log (H : ℝ)) ^ P_small * (Real.log (H : ℝ)) ^ 10) := by ring
  refine ⟨hNraw_ge_rpow, hN_raw_le_H, hTi_le_H, hlog_near, fun σ => ?_⟩
  -- Band properties for remLongSide and r3ShortSide
  have hBband : R3Band H W ((univ : Finset (RemSlots j)).card + tᶜ.card) Mraw (remLongSide k j W p t σ) := by
    unfold remLongSide
    have h1 := r3_band_prod (H := H) (W := W) (x := fun i => r3Base H W (p i).1)
      (A := fun i => remSmooth H (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) W (p i).1 (slotF σ i))
      univ (fun i _ => remSmooth_band hHgt1 _ _ _ _)
    have h2 := r3_band_prod (H := H) (W := W) (x := fun i => r3Base H W (p i).2)
      (A := fun i => r3Rough H W (p i).2 (slotG σ i))
      tᶜ (fun i _ => r3_rough_band hHgt1 _ _ _)
    exact h1.mul h2
  have hAband : R3Band H W t.card Nraw (r3ShortSide H W p t (slotG σ)) :=
    r3_band_prod (H := H) (W := W) (x := fun i => r3Base H W (p i).2)
      (A := fun i => r3Rough H W (p i).2 (slotG σ i))
      t (fun i _ => r3_rough_band hHgt1 _ _ _)
  have hBleft : ∀ m, remLongSide k j W p t σ m ≠ 0 → m ∈ Ioc M (2 * M) := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := hBband.2 m hm
    have hdeg : (univ : Finset (RemSlots j)).card + tᶜ.card ≤ 16 := by
      have := Finset.card_le_card (Finset.subset_univ tᶜ); omega
    have hpow : (1 + ρ) ^ ((univ : Finset (RemSlots j)).card + tᶜ.card) ≤ (3 / 2 : ℝ) :=
      (pow_le_pow_right₀ hρ1 hdeg).trans hρ16
    have hm_gt : (M : ℝ) < (m : ℝ) := hM_lt.trans_le hlo
    have hm_le : (m : ℝ) ≤ 2 * (M : ℝ) := by
      calc
        (m : ℝ) ≤ (1 + ρ) ^ ((univ : Finset (RemSlots j)).card + tᶜ.card) * Mraw := hhi
        _ ≤ (3 / 2 : ℝ) * Mraw := mul_le_mul_of_nonneg_right hpow (by linarith)
        _ ≤ 2 * (M : ℝ) := by linarith
    exact mem_Ioc.mpr ⟨by exact_mod_cast hm_gt, by exact_mod_cast hm_le⟩
  have hAright : ∀ n, r3ShortSide H W p t (slotG σ) n ≠ 0 → n ∈ Ioc N (2 * N) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hAband.2 n hn
    have hdeg : t.card ≤ 16 := by
      have := Finset.card_le_card (Finset.subset_univ t); omega
    have hpow : (1 + ρ) ^ t.card ≤ (3 / 2 : ℝ) := (pow_le_pow_right₀ hρ1 hdeg).trans hρ16
    have hn_gt : (N : ℝ) < (n : ℝ) := hN_lt.trans_le hlo
    have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) := by
      calc
        (n : ℝ) ≤ (1 + ρ) ^ t.card * Nraw := hhi
        _ ≤ (3 / 2 : ℝ) * Nraw := mul_le_mul_of_nonneg_right hpow (by linarith)
        _ ≤ 2 * (N : ℝ) := by linarith
    exact mem_Ioc.mpr ⟨by exact_mod_cast hn_gt, by exact_mod_cast hn_le⟩
  have hinside : ∀ n m, r3ShortSide H W p t (slotG σ) n ≠ 0 → remLongSide k j W p t σ m ≠ 0 → m * n < H := by
    intro n m hn hm
    have hm_hi := (hBband.2 m hm).2
    have hn_hi := (hAband.2 n hn).2
    have hdeg : ((univ : Finset (RemSlots j)).card + tᶜ.card) + t.card ≤ 16 := by
      have hcompl : tᶜ.card + t.card = (univ : Finset (RemSlots j)).card := by
        rw [add_comm]; exact Finset.card_add_card_compl t
      omega
    have hmul : ((m * n : ℕ) : ℝ) < (H : ℝ) := by
      rw [Nat.cast_mul]
      calc
        (m : ℝ) * (n : ℝ) ≤ ((1 + ρ) ^ ((univ : Finset (RemSlots j)).card + tᶜ.card) * Mraw) *
            ((1 + ρ) ^ t.card * Nraw) :=
          mul_le_mul hm_hi hn_hi (Nat.cast_nonneg _) (by positivity)
        _ = (1 + ρ) ^ (((univ : Finset (RemSlots j)).card + tᶜ.card) + t.card) * (Nraw * Mraw) := by
          rw [pow_add]; ring
        _ ≤ (1 + ρ) ^ 16 * (Nraw * Mraw) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ1 hdeg) (by positivity)
        _ < (H : ℝ) := by rw [hNM_prod, ← mul_assoc]; exact hST_ltH
    exact_mod_cast hmul
  have henv4 : R4Envelope H 4 (r3ShortSide H W p t (slotG σ)) :=
    shortSide_envelope4 hj hL1 p t σ
  have hphys : R4Physical H (P_small + 10) M N (remLongSide k j W p t σ) (r3ShortSide H W p t (slotG σ)) :=
    ⟨hN_ge4, hN_le_M, hlower, hMN_le_H, hexp, hN_half, hBleft, hAright, hinside,
      fun _ hn _ hq => r4_short_rough H W p t (slotG σ) hn hq,
      remLongSide_envelope7 hj hL1 p t σ, henv4⟩
  have h2M : 2 * M ≤ H := (Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans ((Nat.mul_comm _ _).trans_le hMN_le_H)
  have h2N : 2 * N ≤ H := (Nat.mul_le_mul_right N (show 2 ≤ M by omega)).trans hMN_le_H
  refine ⟨hphys, henv4, fun r => r4_rect_eq h2M h2N hAright hBleft
    (fun _ hn => r4_short_odd h2mem W p t (slotG σ) hn) hinside r,
    goodCell_prod_envelope7 hj hL1 p t σ⟩

/-! ### Bad-cell weighted error bound -/

def remCellW (J A : ℕ) : ℕ := 2 * (r3Loss (2 * J + 1) 4 + A + 2)

theorem one_add_pow16_le {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 32) :
    (1 + ρ) ^ 16 ≤ 1 + 40 * ρ := by
  have h2 : (1 + ρ) ^ 2 ≤ 1 + 3 * ρ := by nlinarith only [h0, hρ]
  have h4 : (1 + ρ) ^ 4 ≤ 1 + 7 * ρ := by
    have hsq : ((1 + ρ) ^ 2) ^ 2 ≤ (1 + 3 * ρ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have heq : (1 + ρ) ^ 4 = ((1 + ρ) ^ 2) ^ 2 := by ring
    rw [heq]; nlinarith only [hsq, h0, hρ]
  have h8 : (1 + ρ) ^ 8 ≤ 1 + 16 * ρ := by
    have hsq : ((1 + ρ) ^ 4) ^ 2 ≤ (1 + 7 * ρ) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have heq : (1 + ρ) ^ 8 = ((1 + ρ) ^ 4) ^ 2 := by ring
    rw [heq]; nlinarith only [hsq, h0, hρ]
  have hsq : ((1 + ρ) ^ 8) ^ 2 ≤ (1 + 16 * ρ) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
  have heq : (1 + ρ) ^ 16 = ((1 + ρ) ^ 8) ^ 2 := by ring
  rw [heq]; nlinarith only [hsq, h0, hρ]

theorem badCells_weightedError_bound (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let W : ℕ := remCellW J A
      let S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
      ∀ (j : ℕ) (_hj : j ≤ 3) (d : RemSlots j → Fin (k + 1)) (c : ℕ → ℝ),
        (∀ r ∈ S, |c r| ≤ (((2 * J + 1 : ℕ) : ℝ) + 1) * (r.divisors.card : ℝ) ^ (2 * J + 1)) →
        |weightedError S c (fun r => hbCentered H r
          (∑ p ∈ (gridCells H W j).filter (fun p => ¬ isGoodCell k j W d p), boxCell k j W d p))| ≤
          ((H : ℝ) / (Real.log (H : ℝ)) ^ A) / 2 := by
  let J' : ℕ := 2 * J + 1
  let W : ℕ := remCellW J A
  let Cconst : ℝ := 8 * ((J' : ℝ) + 1) * 21 * (2 : ℝ) ^ r3Loss J' 4 + 1
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hR : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hlog : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR
  filter_upwards [eventually_ge_atTop 4,
    ht.eventually (high_smooth_card_bound W),
    hlog.eventually_ge_atTop (max 32 Cconst),
    hR.eventually (abl_eventually_logPower_mul_le_rpow W (C := 1) (η := (1 : ℝ))
      (by norm_num) (by norm_num))]
    with k hk4 hhigh hLmax hlogWleH
  dsimp only
  set H := 2 ^ k
  set ρ := r3Rho H W
  set S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
  intro j hj d c hc
  have hL : 32 ≤ Real.log H := (le_max_left _ _).trans hLmax
  have hLC : Cconst ≤ Real.log H := (le_max_right _ _).trans hLmax
  have hL1 : 1 ≤ Real.log H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have hHpos : 0 < H := pow_pos (by decide) k
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hWge1 : 1 ≤ W := by dsimp only [W, remCellW]; omega
  have hρ_eq : ρ = (Real.log H) ^ (-(W : ℤ)) := by
    unfold ρ r3Rho; simp [zpow_neg, zpow_natCast]
  have hρ_inv : ρ = ((Real.log H) ^ W)⁻¹ := rfl
  have hρpos : 0 < ρ := by rw [hρ_inv]; positivity
  have hρ32 : ρ ≤ 1 / 32 := by
    rw [hρ_inv, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    calc
      (32 : ℝ) ≤ Real.log H := hL
      _ ≤ (Real.log H) ^ W := le_self_pow₀ hL1 (by omega)
  have hρ4 : ρ ≤ 1 / 4 := hρ32.trans (by norm_num)
  have h1leρH : (1 : ℝ) ≤ ρ * (H : ℝ) := by
    rw [hρ_inv, inv_mul_eq_div, one_le_div (by positivity)]
    simpa only [one_mul, Real.rpow_one] using hlogWleH
  -- Define bad cells and exceptional set E
  let Bad := (gridCells H W j).filter (fun p => ¬ isGoodCell k j W d p)
  let F : ArithmeticFunction ℝ := ∑ p ∈ Bad, boxCell k j W d p
  let E1 : Finset ℕ := (Ico 1 H).filter (fun m : ℕ => (H : ℝ) ^ (1 / 100000000 : ℝ) < (r3S H m : ℝ))
  let E2 : Finset ℕ := (Ico 1 H).filter (fun m : ℕ => (H : ℝ) / (1 + ρ) ^ 16 ≤ (m : ℝ))
  let E3 : Finset ℕ := (univ : Finset (RemSlots j)).biUnion (fun i =>
    straddlingSet H ρ (2 ^ (d i).val) ∪
    straddlingSet H ρ (2 ^ ((d i).val + 1)) ∪
    straddlingSet H ρ (RemainingFreqReduction.Task3HB.cutoff H 4 + 1))
  let E := E1 ∪ E2 ∪ E3
  let V := ((Ico 1 H).filter Odd).filter (fun n => n ∈ E)
  -- Show hbCentered H r F = ∑ n ∈ V, F n * hbKernel H r n
  have hcenter_eq : ∀ r, hbCentered H r F = ∑ n ∈ V, F n * hbKernel H r n := by
    intro r
    unfold hbCentered
    symm
    refine Finset.sum_subset (filter_subset _ _) fun n hn hnotV => ?_
    have hnotE : n ∉ E := fun hE => hnotV (mem_filter.mpr ⟨hn, hE⟩)
    have hF0 : F n = 0 := by
      rw [RemainingFreqReduction.Task3.Boxes.eval_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      by_contra hne
      have hmem := badCell_support_subset (by omega) hρ4 d (mem_filter.mp hp).2
        (mem_Ico.mp (mem_filter.mp hn).1).1 (mem_Ico.mp (mem_filter.mp hn).1).2 hne
      exact hnotE hmem
    rw [hF0, zero_mul]
  -- Cardinality bounds on E1, E2, E3
  have hE1 : (E1.card : ℝ) ≤ ρ * (H : ℝ) := by
    rw [hρ_inv, inv_mul_eq_div]
    exact hhigh
  have hE2 : (E2.card : ℝ) ≤ 41 * ρ * (H : ℝ) := by
    let a : ℕ := ⌊(H : ℝ) / (1 + ρ) ^ 16⌋₊
    have hsub : E2 ⊆ Ico a H := by
      intro m hm
      obtain ⟨hmI, hmlo⟩ := mem_filter.mp hm
      exact mem_Ico.mpr ⟨Nat.floor_le_of_le hmlo, (mem_Ico.mp hmI).2⟩
    have hcard : E2.card ≤ H - a := by
      have := card_le_card hsub
      rwa [Nat.card_Ico] at this
    have ha_le_H : a ≤ H := by
      refine Nat.floor_le_of_le ?_
      exact div_le_self hHR.le (one_le_pow₀ (by linarith))
    have ha_gt : (H : ℝ) / (1 + ρ) ^ 16 - 1 ≤ (a : ℝ) := by
      have := Nat.lt_floor_add_one ((H : ℝ) / (1 + ρ) ^ 16)
      change (H : ℝ) / (1 + ρ) ^ 16 < (a : ℝ) + 1 at this
      linarith
    have hpow16 := one_add_pow16_le hρpos.le hρ32
    have hdiff : (H : ℝ) - (H : ℝ) / (1 + ρ) ^ 16 ≤ 40 * ρ * (H : ℝ) := by
      have h1 : (H : ℝ) - (H : ℝ) / (1 + ρ) ^ 16 = (H : ℝ) * (((1 + ρ) ^ 16 - 1) / (1 + ρ) ^ 16) := by
        field_simp [show (1 + ρ) ^ 16 ≠ 0 by positivity]
      rw [h1]
      have h2 : ((1 + ρ) ^ 16 - 1) / (1 + ρ) ^ 16 ≤ 40 * ρ := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : 40 * ρ ≤ 40 * ρ * (1 + ρ) ^ 16 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
        linarith
      nlinarith
    calc
      (E2.card : ℝ) ≤ ((H - a : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (H : ℝ) - (a : ℝ) := Nat.cast_sub ha_le_H
      _ ≤ (H : ℝ) - ((H : ℝ) / (1 + ρ) ^ 16 - 1) := by linarith
      _ = ((H : ℝ) - (H : ℝ) / (1 + ρ) ^ 16) + 1 := by ring
      _ ≤ 40 * ρ * (H : ℝ) + ρ * (H : ℝ) := add_le_add hdiff h1leρH
      _ = 41 * ρ * (H : ℝ) := by ring
  have hE3 : (E3.card : ℝ) ≤ 384 * ρ * (H : ℝ) := by
    have hslot_card : ∀ i : RemSlots j,
        ((straddlingSet H ρ (2 ^ (d i).val) ∪
          straddlingSet H ρ (2 ^ ((d i).val + 1)) ∪
          straddlingSet H ρ (RemainingFreqReduction.Task3HB.cutoff H 4 + 1)).card : ℝ) ≤
        48 * ρ * (H : ℝ) := by
      intro i
      have h1 : (straddlingSet H ρ (2 ^ (d i).val)).card ≤
          (straddlingSet H ρ (2 ^ (d i).val)).card := le_rfl
      have hu1 := card_union_le (straddlingSet H ρ (2 ^ (d i).val) ∪
          straddlingSet H ρ (2 ^ ((d i).val + 1)))
          (straddlingSet H ρ (RemainingFreqReduction.Task3HB.cutoff H 4 + 1))
      have hu2 := card_union_le (straddlingSet H ρ (2 ^ (d i).val))
          (straddlingSet H ρ (2 ^ ((d i).val + 1)))
      have hc1 := straddlingSet_card_le (H := H) hρpos hρ4 (X := 2 ^ (d i).val)
        (Nat.one_le_two_pow)
      have hc2 := straddlingSet_card_le (H := H) hρpos hρ4 (X := 2 ^ ((d i).val + 1))
        (Nat.one_le_two_pow)
      have hc3 := straddlingSet_card_le (H := H) hρpos hρ4 (X := RemainingFreqReduction.Task3HB.cutoff H 4 + 1)
        (Nat.succ_pos _)
      have hcast : ((straddlingSet H ρ (2 ^ (d i).val) ∪
          straddlingSet H ρ (2 ^ ((d i).val + 1)) ∪
          straddlingSet H ρ (RemainingFreqReduction.Task3HB.cutoff H 4 + 1)).card : ℝ) ≤
          (straddlingSet H ρ (2 ^ (d i).val)).card +
          (straddlingSet H ρ (2 ^ ((d i).val + 1))).card +
          (straddlingSet H ρ (RemainingFreqReduction.Task3HB.cutoff H 4 + 1)).card := by
        exact_mod_cast hu1.trans (Nat.add_le_add_right hu2 _)
      linarith
    have hbi : (E3.card : ℝ) ≤ ∑ i : RemSlots j,
        ((straddlingSet H ρ (2 ^ (d i).val) ∪
          straddlingSet H ρ (2 ^ ((d i).val + 1)) ∪
          straddlingSet H ρ (RemainingFreqReduction.Task3HB.cutoff H 4 + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ((Finset.sum_le_sum fun i _ => hslot_card i).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_u : ((univ : Finset (RemSlots j)).card : ℝ) ≤ 8 := by
      have : (univ : Finset (RemSlots j)).card ≤ 8 := by
        simp [RemSlots, RemainingFreqReduction.Task3.Boxes.slots]; omega
      exact_mod_cast this
    nlinarith [mul_nonneg hρpos.le hHR.le]
  have hVcard : (V.card : ℝ) ≤ 441 * ρ * (H : ℝ) := by
    have hVsub : V ⊆ E := fun n hn => (mem_filter.mp hn).2
    have h1 : (V.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast card_le_card hVsub
    have h2 : (E.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
      have hu1 := card_union_le (E1 ∪ E2) E3
      have hu2 := card_union_le E1 E2
      exact_mod_cast hu1.trans (Nat.add_le_add_right hu2 _)
    nlinarith [mul_nonneg hρpos.le hHR.le]
  -- Apply r3_sparse_finite
  have hSsub : S ⊆ Ioc 0 H := by
    intro r hr
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hlo, hhi.trans (r3_hbD_le k)⟩
  have hVsubI : V ⊆ Ico 1 H := (filter_subset _ _).trans (filter_subset _ _)
  have hFbd : ∀ n ∈ V, |F n| ≤ Real.log H * (n.divisors.card : ℝ) ^ 4 := by
    intro n hn
    have hnH : n ≤ H := (mem_Ico.mp (hVsubI hn)).2.le
    rw [RemainingFreqReduction.Task3.Boxes.eval_sum]
    exact abs_sum_subcells_le hj hL1 d Bad (filter_subset _ _) hnH
  have hsp := r3_sparse_finite (J := J') (b := 4) hHpos hSsub hVsubI hc hL0.le hFbd
  have hweq : weightedError S c (fun r => hbCentered H r F) =
      weightedError S c (fun r => ∑ n ∈ V, F n * hbKernel H r n) := by
    unfold weightedError
    exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [hcenter_eq r]
  rw [hweq]
  refine hsp.trans ?_
  have hsqrt : Real.sqrt ((V.card : ℝ) * H) ≤ 21 * (H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2) := by
    have hprod : (V.card : ℝ) * H ≤ (21 * (H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2)) ^ 2 := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm (r3Loss J' 4 + A + 2) 2]
      have hsq : (21 : ℝ) ^ 2 = 441 := by norm_num
      rw [hsq]
      change (V.card : ℝ) * H ≤ 441 * (H : ℝ) ^ 2 / (Real.log H) ^ W
      calc
        (V.card : ℝ) * H ≤ (441 * ρ * (H : ℝ)) * H := mul_le_mul_of_nonneg_right hVcard hHR.le
        _ = 441 * (H : ℝ) ^ 2 / (Real.log H) ^ W := by rw [hρ_inv]; ring
    calc
      Real.sqrt ((V.card : ℝ) * H)
        ≤ Real.sqrt ((21 * (H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 21 * (H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2) := Real.sqrt_sq (by positivity)
  have h1log : (1 + Real.log H) ^ r3Loss J' 4 ≤ (2 * Real.log H) ^ r3Loss J' 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    4 * ((J' : ℝ) + 1) * Real.log H * Real.sqrt ((V.card : ℝ) * H) * (1 + Real.log H) ^ r3Loss J' 4
      ≤ 4 * ((J' : ℝ) + 1) * Real.log H * (21 * (H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2)) *
          (2 * Real.log H) ^ r3Loss J' 4 := by gcongr
    _ = ((8 * ((J' : ℝ) + 1) * 21 * (2 : ℝ) ^ r3Loss J' 4) / Real.log H) *
          (((H : ℝ) / (Real.log H) ^ A) / 2) := by
        rw [mul_pow, pow_add, pow_add, show (Real.log H) ^ 2 = Real.log H * Real.log H by ring]
        field_simp [hL0.ne']
        ring
    _ ≤ 1 * (((H : ℝ) / (Real.log H) ^ A) / 2) := by
        gcongr
        rw [div_le_one hL0]
        dsimp only [Cconst] at hLC
        linarith
    _ = ((H : ℝ) / (Real.log H) ^ A) / 2 := one_mul _

end
end Goldbach.Dyadic2k.HighModulus.RemFreq
