import Mathlib
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Tools

namespace R06Edits

open Finset Filter Ref06Max
open Ref06Edges (d d_shift shifted Signed)
open scoped Classical

noncomputable section

theorem transfer {x y U D : ℝ} (h : |x - y| ≤ D) (hy : |y| ≤ U) : |x| ≤ U + D := by
  linarith only [abs_sub_abs_le_abs_sub x y, h, hy]

theorem linear_error {ι : Type*} [Fintype ι] (w : ι → Bool) (σ v : ι → ℝ) {K B : ℝ}
    (hm : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K) (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    |(∑ i, σ i * v i) - ∑ i, Ref06Proj.sign w i * v i| ≤ K * B := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |σ i - Ref06Proj.sign w i| * B := by
      apply sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ ≤ K * B := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm hB

variable {W V : Finset ℕ} {B K K' L : ℝ}

def liftSign {W : Finset ℕ} (σ : ↥W → ℝ) (m : ℕ) : ℝ :=
  if h : m ∈ W then σ ⟨m, h⟩ else 0

theorem liftSign_coe (σ : ↥W → ℝ) (i : ↥W) : liftSign σ i.val = σ i :=
  dite_eq_left i.property

theorem liftSign_raw (w : ↥W → Bool) :
    liftSign (Ref06Proj.sign w) = signed W (fun _ => 1) w := by
  funext m
  by_cases h : m ∈ W <;> simp [liftSign, signed, Ref06Proj.sign, rad, h]

theorem liftSign_signed (σ : ↥W → ℝ) (hσ : ∀ i, |σ i| = 1) : Signed W (liftSign σ) := by
  intro m hm
  rw [liftSign, dite_eq_left (show m ∈ W from hm)]
  exact (abs_eq zero_le_one).mp (hσ _)

theorem linear_sum (σ : ↥W → ℝ) (b : ℕ → ℝ) :
    (∑ m ∈ W, liftSign σ m * b m) = ∑ i : ↥W, σ i * b i.val := by
  rw [← sum_coe_sort W (fun m => liftSign σ m * b m)]
  simp only [liftSign_coe]

theorem linear_window_error (w : ↥W → Bool) (σ : ↥W → ℝ) (b : ℕ → ℝ)
    (hm : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K) (hB : 0 ≤ B) (hb : ∀ m ∈ W, |b m| ≤ B) :
    |(∑ m ∈ W, liftSign σ m * b m) - ∑ m ∈ W, signed W (fun _ => 1) w m * b m| ≤ K * B := by
  rw [← liftSign_raw, linear_sum, linear_sum]
  exact linear_error w σ (fun i => b i.val) hm hB fun i => hb _ i.property

def mixed (W V : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) (σ : ↥W → ℝ) (τ : ↥V → ℝ) : ℝ :=
  ∑ m ∈ W, if m ≤ t ∧ t - m ∈ V then a m * liftSign σ m * liftSign τ (t - m) else 0

theorem mixed_raw (w : ↥W → Bool) (z : ↥V → Bool) (a : ℕ → ℝ) (t : ℕ) :
    mixed W V a t (Ref06Proj.sign w) (Ref06Proj.sign z) =
      ∑ m ∈ W, if m ≤ t ∧ t - m ∈ V then
        a m * signed W (fun _ => 1) w m * signed V (fun _ => 1) z (t - m) else 0 := by
  simp only [mixed, liftSign_raw]

theorem mixed_self (w : ↥W → Bool) (a : ℕ → ℝ) (t : ℕ) :
    mixed W W a t (Ref06Proj.sign w) (Ref06Proj.sign w) = R06PairTail.reflection W a t w :=
  mixed_raw w w a t

def partner (V : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) (τ : ↥V → ℝ) (m : ℕ) : ℝ :=
  if m ≤ t ∧ t - m ∈ V then a m * liftSign τ (t - m) else 0

theorem partner_bound (a : ℕ → ℝ) (t : ℕ) (τ : ↥V → ℝ) (m : ℕ)
    (hτ : ∀ i, |τ i| = 1) (hB : 0 ≤ B) (ha : m ≤ t → t - m ∈ V → |a m| ≤ B) :
    |partner V a t τ m| ≤ B := by
  unfold partner
  split
  · rename_i h
    rw [abs_mul, liftSign, dite_eq_left h.2, hτ, mul_one]
    exact ha h.1 h.2
  · rwa [abs_zero]

theorem mixed_linear (a : ℕ → ℝ) (t : ℕ) (σ : ↥W → ℝ) (τ : ↥V → ℝ) :
    mixed W V a t σ τ = ∑ i : ↥W, σ i * partner V a t τ i.val := by
  rw [← linear_sum σ (partner V a t τ)]
  unfold mixed
  apply sum_congr rfl
  intro m _
  unfold partner
  split <;> ring

theorem mixed_swap (a : ℕ → ℝ) (t : ℕ) (σ : ↥W → ℝ) (τ : ↥V → ℝ) :
    mixed W V a t σ τ = mixed V W (fun m => a (t - m)) t τ σ := by
  unfold mixed
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun m _ => t - m)
  · intro m hm
    obtain ⟨hw, ht, hv⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hv, Nat.sub_le _ _, ?_⟩
    rwa [show t - (t - m) = m by omega]
  · intro m hm n hn he
    have h₁ := (mem_filter.mp hm).2.1
    have h₂ := (mem_filter.mp hn).2.1
    omega
  · intro n hn
    obtain ⟨hv, ht, hw⟩ := mem_filter.mp hn
    refine ⟨t - n, mem_filter.mpr ⟨hw, Nat.sub_le _ _, ?_⟩, by omega⟩
    rwa [show t - (t - n) = n by omega]
  · intro m hm
    have ht := (mem_filter.mp hm).2.1
    simp only [show t - (t - m) = m by omega]
    ring

theorem mixed_error (w : ↥W → Bool) (z : ↥V → Bool) (σ : ↥W → ℝ) (τ : ↥V → ℝ)
    (a : ℕ → ℝ) (t : ℕ) (hσ : ∀ i, |σ i| = 1)
    (hm : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K) (hn : ∑ i, |τ i - Ref06Proj.sign z i| ≤ K')
    (hB : 0 ≤ B) (ha : ∀ m ∈ W, |a m| ≤ B) :
    |mixed W V a t σ τ - mixed W V a t (Ref06Proj.sign w) (Ref06Proj.sign z)| ≤ (K + K') * B := by
  refine (abs_sub_le _ (mixed W V a t σ (Ref06Proj.sign z)) _).trans ?_
  rw [add_comm K K', add_mul]
  apply add_le_add
  · rw [mixed_swap a t σ τ, mixed_swap a t σ (Ref06Proj.sign z), mixed_linear, mixed_linear]
    exact linear_error z τ (fun i => partner W (fun m => a (t - m)) t σ i.val) hn hB
      fun i => partner_bound _ _ _ _ hσ hB fun _ hi => ha _ hi
  · rw [mixed_linear, mixed_linear]
    exact linear_error w σ (fun i => partner V a t (Ref06Proj.sign z) i.val) hm hB
      fun i => partner_bound _ _ _ _ (Ref06Proj.sign_abs z) hB fun _ _ => ha _ i.property

theorem reflection_error (w : ↥W → Bool) (σ : ↥W → ℝ) (a : ℕ → ℝ) (t : ℕ)
    (hσ : ∀ i, |σ i| = 1) (hm : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K)
    (hB : 0 ≤ B) (ha : ∀ m ∈ W, |a m| ≤ B) :
    |mixed W W a t σ σ - R06PairTail.reflection W a t w| ≤ 2 * K * B := by
  rw [← mixed_self, two_mul]
  exact mixed_error w w σ σ a t hσ hm hm hB ha

def logSite (I : Finset ℕ) (j m : ℕ) : ℝ :=
  if m + j ∈ I then Real.log (m + j : ℕ) else 0

def logPair (I : Finset ℕ) (j k u m : ℕ) : ℝ := logSite I j m * logSite I k (u - m)

theorem logSite_bound {I : Finset ℕ} (hL : 0 ≤ L) (hl : ∀ n ∈ I, |Real.log n| ≤ L) (j m : ℕ) :
    |logSite I j m| ≤ L := by
  unfold logSite
  split
  · exact hl _ ‹_›
  · rwa [abs_zero]

theorem logPair_bound {I : Finset ℕ} (hL : 0 ≤ L) (hl : ∀ n ∈ I, |Real.log n| ≤ L)
    (j k u m : ℕ) : |logPair I j k u m| ≤ L ^ 2 := by
  rw [logPair, abs_mul, pow_two]
  exact mul_le_mul (logSite_bound hL hl _ _) (logSite_bound hL hl _ _) (abs_nonneg _) hL

theorem d_lift_add (I : Finset ℕ) (σ : ↥W → ℝ) (j m : ℕ) :
    d I W (liftSign σ) j (m + j) = logSite I j m * liftSign σ m := by
  rw [d_shift]
  by_cases hw : m ∈ W <;> by_cases hi : m + j ∈ I <;>
    simp [logSite, liftSign, hw, hi, mul_comm]

theorem d_signed (I : Finset ℕ) (w : ↥W → Bool) (j m : ℕ) :
    d I W (signed W (fun _ => 1) w) j (m + j) = signed W (logSite I j) w m := by
  rw [← liftSign_raw, d_lift_add, liftSign_raw]
  by_cases h : m ∈ W <;> simp [signed, h]

theorem d_linear_sum (I W : Finset ℕ) (s : ℕ → ℝ) (j : ℕ) (b : ℕ → ℝ) :
    (∑ n ∈ I, d I W s j n * b n) = ∑ m ∈ W, s m * (logSite I j m * b (m + j)) := by
  calc
    _ = ∑ n ∈ I.filter (fun n => shifted W j n), d I W s j n * b n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : shifted W j n <;> simp [d, h]
    _ = ∑ m ∈ W.filter (fun m => m + j ∈ I), s m * (logSite I j m * b (m + j)) := by
      symm
      apply sum_bij (fun m _ => m + j)
      · intro m hm
        obtain ⟨hw, hi⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨hi, by simp [shifted, hw]⟩
      · intro m _ n _ he
        omega
      · intro n hn
        obtain ⟨hi, hj, hw⟩ := mem_filter.mp hn
        have he := Nat.sub_add_cancel hj
        exact ⟨n - j, mem_filter.mpr ⟨hw, by rwa [he]⟩, he⟩
      · intro m hm
        obtain ⟨hw, hi⟩ := mem_filter.mp hm
        rw [d_shift]
        simp [hw, hi, logSite, mul_assoc]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      by_cases h : m + j ∈ I <;> simp [logSite, h]

theorem d_linear_error (I : Finset ℕ) (j : ℕ) (b : ℕ → ℝ) (w : ↥W → Bool) (σ : ↥W → ℝ)
    (hm : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K) (hB : 0 ≤ B)
    (hb : ∀ m ∈ W, |logSite I j m * b (m + j)| ≤ B) :
    |(∑ n ∈ I, d I W (liftSign σ) j n * b n) -
      ∑ n ∈ I, d I W (signed W (fun _ => 1) w) j n * b n| ≤ K * B := by
  rw [d_linear_sum, d_linear_sum]
  exact linear_window_error w σ (fun m => logSite I j m * b (m + j)) hm hB hb

theorem d_mixed_eq {I : Finset ℕ} {j k t : ℕ} (ht : j + k ≤ t) (hI : ∀ n ∈ I, n ≤ t)
    (σ : ↥W → ℝ) (τ : ↥V → ℝ) :
    (∑ n ∈ I, d I W (liftSign σ) j n * d I V (liftSign τ) k (t - n)) =
      mixed W V (logPair I j k (t - j - k)) (t - j - k) σ τ := by
  rw [d_linear_sum I W _ j (fun n => d I V (liftSign τ) k (t - n))]
  unfold mixed
  apply sum_congr rfl
  intro m _
  by_cases hm : m + j ∈ I
  · have hmt := hI _ hm
    split
    · rename_i h
      have hmu := h.1
      rw [show t - (m + j) = t - j - k - m + k by omega, d_lift_add]
      unfold logPair
      ring
    · rename_i h
      have hh : ¬ shifted V k (t - (m + j)) := by
        intro hs
        have hk := hs.1
        refine h ⟨by omega, ?_⟩
        rw [show t - j - k - m = t - (m + j) - k by omega]
        exact hs.2
      simp [d, hh]
  · simp [logPair, logSite, hm]

theorem d_reflection_eq {I : Finset ℕ} {j k t : ℕ} (ht : j + k ≤ t) (hI : ∀ n ∈ I, n ≤ t)
    (w : ↥W → Bool) :
    (∑ n ∈ I, d I W (signed W (fun _ => 1) w) j n * d I W (signed W (fun _ => 1) w) k (t - n)) =
      R06PairTail.reflection W (logPair I j k (t - j - k)) (t - j - k) w := by
  rw [← liftSign_raw, d_mixed_eq ht hI, mixed_self]

theorem d_mixed_error {I : Finset ℕ} {j k t : ℕ} (ht : j + k ≤ t) (hI : ∀ n ∈ I, n ≤ t)
    (w : ↥W → Bool) (z : ↥V → Bool) (σ : ↥W → ℝ) (τ : ↥V → ℝ) (hσ : ∀ i, |σ i| = 1)
    (hm : ∑ i, |σ i - Ref06Proj.sign w i| ≤ K) (hn : ∑ i, |τ i - Ref06Proj.sign z i| ≤ K')
    (hL : 0 ≤ L) (hl : ∀ n ∈ I, |Real.log n| ≤ L) :
    |(∑ n ∈ I, d I W (liftSign σ) j n * d I V (liftSign τ) k (t - n)) -
      ∑ n ∈ I, d I W (signed W (fun _ => 1) w) j n * d I V (signed V (fun _ => 1) z) k (t - n)| ≤
        (K + K') * L ^ 2 := by
  rw [← liftSign_raw w, ← liftSign_raw z, d_mixed_eq ht hI, d_mixed_eq ht hI]
  exact mixed_error w z σ τ _ _ hσ hm hn (sq_nonneg _) fun m _ => logPair_bound hL hl _ _ _ m

theorem eventually_loss (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {D B : ℝ}, D ≤ 2 * (N : ℝ) ^ (0.61 : ℝ) →
      0 ≤ B → B ≤ (Real.log N) ^ 3 → D * B ≤ ε * (N : ℝ) ^ (0.7 : ℝ) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := hcast.eventually ((isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
    (show (0 : ℝ) < 0.09 by norm_num)).bound (show 0 < ε / 2 by positivity))
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with N h hn
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  change ‖(Real.log N) ^ ((3 : ℕ) : ℝ)‖ ≤ ε / 2 * ‖(N : ℝ) ^ (0.09 : ℝ)‖ at h
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at h
  intro D B hD hB hb
  calc
    D * B ≤ 2 * (N : ℝ) ^ (0.61 : ℝ) * (ε / 2 * (N : ℝ) ^ (0.09 : ℝ)) :=
      mul_le_mul hD (hb.trans ((le_abs_self _).trans h)) hB (by positivity)
    _ = ε * ((N : ℝ) ^ (0.61 : ℝ) * (N : ℝ) ^ (0.09 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem eventually_linear (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] (w : ι → Bool) (σ v : ι → ℝ),
      (∑ i, |σ i - Ref06Proj.sign w i| ≤ (N : ℝ) ^ (0.61 : ℝ)) →
      (∀ i, |v i| ≤ (Real.log N) ^ 3) →
      |(∑ i, σ i * v i) - ∑ i, Ref06Proj.sign w i * v i| ≤ ε * (N : ℝ) ^ (0.7 : ℝ) := by
  filter_upwards [eventually_loss ε hε, eventually_ge_atTop (1 : ℕ)] with N he hn
  intro ι _ w σ v hm hv
  have hB := pow_nonneg (Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast hn)) 3
  refine (linear_error w σ v hm hB hv).trans (he ?_ hB le_rfl)
  rw [two_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem eventually_mixed (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {W V : Finset ℕ} (w : ↥W → Bool) (z : ↥V → Bool)
      (σ : ↥W → ℝ) (τ : ↥V → ℝ) (a : ℕ → ℝ) (t : ℕ), (∀ i, |σ i| = 1) →
      (∑ i, |σ i - Ref06Proj.sign w i| ≤ (N : ℝ) ^ (0.61 : ℝ)) →
      (∑ i, |τ i - Ref06Proj.sign z i| ≤ (N : ℝ) ^ (0.61 : ℝ)) →
      (∀ m ∈ W, |a m| ≤ (Real.log N) ^ 3) →
      |mixed W V a t σ τ - mixed W V a t (Ref06Proj.sign w) (Ref06Proj.sign z)| ≤
        ε * (N : ℝ) ^ (0.7 : ℝ) := by
  filter_upwards [eventually_loss ε hε, eventually_ge_atTop (1 : ℕ)] with N he hn
  intro W V w z σ τ a t hσ hm hn' ha
  have hB := pow_nonneg (Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast hn)) 3
  exact (mixed_error w z σ τ a t hσ hm hn' hB ha).trans (he (by rw [two_mul]) hB le_rfl)

theorem eventually_reflection (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {W : Finset ℕ} (w : ↥W → Bool) (σ : ↥W → ℝ) (a : ℕ → ℝ) (t : ℕ),
      (∀ i, |σ i| = 1) → (∑ i, |σ i - Ref06Proj.sign w i| ≤ (N : ℝ) ^ (0.61 : ℝ)) →
      (∀ m ∈ W, |a m| ≤ (Real.log N) ^ 3) →
      |mixed W W a t σ σ - R06PairTail.reflection W a t w| ≤ ε * (N : ℝ) ^ (0.7 : ℝ) := by
  filter_upwards [eventually_mixed ε hε] with N he
  intro W w σ a t hσ hm ha
  rw [← mixed_self]
  exact he w w σ σ a t hσ hm hm ha

end

end R06Edits

namespace R06Rough

open Finset Filter Real TwinR06Trunc R06Rankin R06Density
noncomputable section

private theorem prod_pos' {s : Finset ℕ} {P : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hP : P = ∏ p ∈ s, p) : 1 ≤ P := by
  rw [hP]
  exact prod_pos fun p hp => (hs p hp).pos

private theorem tail_nonneg (s : Finset ℕ) (D : ℝ) : 0 ≤ tail s D :=
  sum_nonneg fun _ _ => by positivity

private theorem compare_trunc {s t w : Finset ℕ} {P Q M : ℕ} {D : ℝ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p) (hD : 1 ≤ D)
    (f : ℕ → ℕ) (hw : w ⊆ Icc 1 M) (hi : Set.InjOn f ↑w) (hf : ∀ n ∈ w, f n ∈ Icc 1 M) :
    |(∑ n ∈ w, rough P n * rough Q (f n)) - (∑ n ∈ w, trunc P D n * trunc Q D (f n))| ≤
      (M : ℝ) * √(tail s D + tail t D) := by
  let e := fun n => rough P n * rough Q (f n) - trunc P D n * trunc Q D (f n)
  have hsq : (∑ n ∈ w, e n ^ 2) ≤ (M : ℝ) * tail s D + (M : ℝ) * tail t D := by
    have h := sum_product_sq_le (f := fun n => n) (g := f) (M := M) (N := M)
      (prod_pos' hs hP) (prod_pos' ht hQ) hD hD (fun _ _ _ _ he => he) hi (fun _ h => hw h) hf
    subst P Q
    exact h
  have hc : (w.card : ℝ) ≤ M := Nat.cast_le.mpr (by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hw)
  have hcs := sum_mul_sq_le_sq_mul_sq w (fun _ => (1 : ℝ)) e
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← sum_sub_distrib, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
    Real.sq_sqrt (add_nonneg (tail_nonneg s D) (tail_nonneg t D))]
  rw [← mul_add] at hsq
  rw [sq (M : ℝ), mul_assoc]
  exact hcs.trans (mul_le_mul hc hsq (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

private def rep (K x : ℕ) := if x % K = 0 then K else x % K

private theorem rep_mod (K x : ℕ) : Nat.ModEq K x (rep K x) := by
  unfold Nat.ModEq rep
  split
  · next h => rw [h, Nat.mod_self]
  · exact (Nat.mod_mod _ _).symm

private theorem compare_period {s t : Finset ℕ} {P Q : ℕ} {D : ℝ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p) (hD : 1 ≤ D)
    (f : ℕ → ℕ) (hi : ∀ x ∈ Icc 1 (P * Q), ∀ y ∈ Icc 1 (P * Q),
      Nat.ModEq (P * Q) (f x) (f y) → Nat.ModEq (P * Q) x y) :
    |(∑ n ∈ Icc 1 (P * Q), rough P n * rough Q (f n)) -
      (∑ n ∈ Icc 1 (P * Q), trunc P D n * trunc Q D (f n))| ≤
        ((P * Q : ℕ) : ℝ) * √(tail s D + tail t D) := by
  let K := P * Q
  have hK : 0 < K := Nat.mul_pos (prod_pos' hs hP) (prod_pos' ht hQ)
  let g := fun n => rep K (f n)
  have hg (n : ℕ) : Nat.ModEq K (f n) (g n) := rep_mod K (f n)
  have hmem : ∀ n ∈ Icc 1 K, g n ∈ Icc 1 K := by
    intro n _
    rw [mem_Icc]
    have hm := Nat.mod_lt (f n) hK
    unfold g rep
    split <;> omega
  have hinj : Set.InjOn g ↑(Icc 1 K) := by
    intro x hx y hy he
    have hxy := hg x
    rw [he] at hxy
    have h := hi x hx y hy (hxy.trans (hg y).symm)
    obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
    obtain ⟨hy1, hy2⟩ := mem_Icc.mp hy
    apply h.eq_of_abs_lt
    rw [abs_lt]
    dsimp [K] at *
    omega
  have hgc (n : ℕ) : Q.gcd (f n) = Q.gcd (g n) := by
    rw [Nat.gcd_comm Q, Nat.gcd_comm Q]
    exact ((hg n).of_dvd (Nat.dvd_mul_left Q P)).gcd_eq
  have hr (n : ℕ) : rough Q (f n) = rough Q (g n) := by
    rw [rough_eq_sum, rough_eq_sum, hgc]
  have ht' (n : ℕ) : trunc Q D (f n) = trunc Q D (g n) := by
    rw [trunc_eq_sum (prod_pos' ht hQ), trunc_eq_sum (prod_pos' ht hQ), hgc]
  simp_rw [hr, ht']
  exact compare_trunc hs ht hP hQ hD g (Subset.refl _) hinj hmem

private theorem combine {R T r t L M K Z D : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hLM : L ≤ M)
    (hR : |R - T| ≤ M * Z) (ht : |T - L * (t / K)| ≤ D ^ 2) (hr : |r - t| ≤ K * Z) :
    |R - L * (r / K)| ≤ D ^ 2 + 2 * M * Z := by
  have he : |L * (t / K) - L * (r / K)| ≤ M * Z := by
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg hL, abs_div, abs_of_pos hK, abs_sub_comm t r]
    exact mul_le_mul hLM ((div_le_iff₀ hK).mpr (by rw [mul_comm]; exact hr)) (by positivity)
      (hL.trans hLM)
  rw [show D ^ 2 + 2 * M * Z = M * Z + (D ^ 2 + M * Z) by ring]
  exact (abs_sub_le R T _).trans (add_le_add hR ((abs_sub_le T _ _).trans (add_le_add ht he)))

private theorem length_le {a b M : ℕ} (h : Ioc a b ⊆ Icc 1 M) : ((b - a : ℕ) : ℝ) ≤ M :=
  Nat.cast_le.mpr (by simpa only [Nat.card_Ioc, Nat.card_Icc, Nat.add_sub_cancel] using card_le_card h)

theorem reflected {s t : Finset ℕ} {P Q M a b u : ℕ} {D : ℝ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p) (hD : 1 ≤ D)
    (hw : Ioc a b ⊆ Icc 1 M) (hf : ∀ n ∈ Ioc a b, u - n ∈ Icc 1 M) :
    |(∑ n ∈ Ioc a b, rough P n * rough Q (u - n)) - ((b - a : ℕ) : ℝ) * density s t u| ≤
      D ^ 2 + 2 * M * √(tail s D + tail t D) := by
  by_cases hab : a < b
  · have hb := (mem_Icc.mp (hf b (mem_Ioc.mpr ⟨hab, le_rfl⟩))).1
    have hpos := Nat.mul_pos (prod_pos' hs hP) (prod_pos' ht hQ)
    have hi : Set.InjOn (fun n : ℕ => u - n) ↑(Ioc a b) := by
      intro x hx y hy he
      have hx' := (mem_Ioc.mp hx).2
      have hy' := (mem_Ioc.mp hy).2
      change u - x = u - y at he
      omega
    rw [← reflected_mean hs ht hP hQ u]
    refine combine (Nat.cast_pos.mpr hpos) (Nat.cast_nonneg _) (length_le hw)
      (compare_trunc hs ht hP hQ hD _ hw hi hf)
      (R06CRT.sum_trunc_reflected_approx (prod_pos' hs hP) (prod_pos' ht hQ) hD (by omega))
      (compare_period hs ht hP hQ hD (fun n => u + P * Q - n) ?_)
    intro x hx y hy he
    refine Nat.ModEq.add_left_cancel he ?_
    rw [Nat.sub_add_cancel ((mem_Icc.mp hx).2.trans (Nat.le_add_left _ u)),
      Nat.sub_add_cancel ((mem_Icc.mp hy).2.trans (Nat.le_add_left _ u))]
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hab), sum_empty, Nat.sub_eq_zero_of_le (le_of_not_gt hab),
      Nat.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity

theorem shifted {s t : Finset ℕ} {P Q M a b u : ℕ} {D : ℝ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (hP : P = ∏ p ∈ s, p) (hQ : Q = ∏ p ∈ t, p) (hD : 1 ≤ D)
    (hw : Ioc a b ⊆ Icc 1 M) (hf : ∀ n ∈ Ioc a b, n + u ∈ Icc 1 M) :
    |(∑ n ∈ Ioc a b, rough P n * rough Q (n + u)) - ((b - a : ℕ) : ℝ) * density s t u| ≤
      D ^ 2 + 2 * M * √(tail s D + tail t D) := by
  have hpos := Nat.mul_pos (prod_pos' hs hP) (prod_pos' ht hQ)
  rw [← shifted_mean hs ht hP hQ u]
  exact combine (Nat.cast_pos.mpr hpos) (Nat.cast_nonneg _) (length_le hw)
    (compare_trunc hs ht hP hQ hD (fun n => n + u) hw (fun _ _ _ _ he => Nat.add_right_cancel he) hf)
    (R06CRT.sum_trunc_shift_approx u (prod_pos' hs hP) (prod_pos' ht hQ) hD)
    (compare_period hs ht hP hQ hD (fun n => n + u) (fun _ _ _ _ => Nat.ModEq.add_right_cancel' u))

def sieve (N : ℕ) := R06Growth.primes (R06Growth.cut N)

def prim (N : ℕ) := ∏ p ∈ sieve N, p

def weight (N n : ℕ) : ℝ := rough (prim N) n / V (sieve N)

def level (X : ℕ) : ℝ := (X : ℝ) ^ (1 / 50 : ℝ)

theorem sieve_prime (N : ℕ) : ∀ p ∈ sieve N, Nat.Prime p := fun _ h => (mem_filter.mp h).2

private theorem tail_anti (s : Finset ℕ) {R D : ℝ} (h : R ≤ D) : tail s D ≤ tail s R := by
  unfold tail
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  exact mem_filter.mpr ⟨(mem_filter.mp hd).1, h.trans_lt (mem_filter.mp hd).2⟩

private theorem square_pow (x : ℝ) (hx : 0 ≤ x) (B : ℝ) :
    ((x ^ 2) ^ B) ^ 2 = x ^ (4 * B) := by
  rw [← Real.rpow_natCast_mul hx 2 B, ← Real.rpow_mul_natCast hx]
  congr 1
  push_cast
  ring

private theorem scale_level {X N : ℕ} (hX : 2 ≤ X) (hn : N ≤ 2 * X) :
    (N : ℝ) ^ (1 / 100 : ℝ) ≤ level X := by
  have h : (N : ℝ) ≤ (X : ℝ) ^ 2 := by
    exact_mod_cast hn.trans (by rw [sq]; exact Nat.mul_le_mul_right X hX)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg N) h (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans ?_
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg X) 2, level]
  norm_num

private theorem scale_bound (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, X ≤ 2 * N → N ≤ 2 * X →
      tail (sieve N) (level X) ≤ 1 / (log X ^ B) ^ 2 ∧ (V (sieve N))⁻¹ ≤ log X := by
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp (rankin_estimate (4 * B + 1) (by linarith))
  obtain ⟨N₁, h₁⟩ := eventually_atTop.mp (R06Growth.inv_V_cut_le (1 / 2) (by norm_num))
  filter_upwards [eventually_ge_atTop (2 * (N₀ + N₁ + 1)),
    R06Growth.logTop.eventually_ge_atTop 5] with X hx hl
  intro N hn hn'
  have hX : 2 ≤ X := by omega
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨h, hlow, hu, _, _⟩ := R06Growth.log_step hN hX' (by exact_mod_cast hn)
    (by exact_mod_cast hn') hl
  have h2 : 2 ≤ log N := by linarith only [hl, hlow]
  constructor
  · have hR : tail (sieve N) ((N : ℝ) ^ (1 / 100 : ℝ)) ≤ 1 / log N ^ (4 * B + 1) :=
      h₀ N (by omega)
    refine ((tail_anti _ (scale_level hX hn')).trans hR).trans ?_
    have hL : 0 < log X := by linarith only [hl]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ ((log N ^ 2) ^ B) ^ 2 := pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow hL.le (by nlinarith only [hlow, h2]) hB) 2
      _ = log N ^ (4 * B) := square_pow _ h.le B
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith only [h2]) (by linarith)
  · have hv : (V (sieve N))⁻¹ ≤ 1 / 2 * log N := (h₁ N (by omega)).2
    linarith only [hv, hu]

private theorem level_budget (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ level X ∧ level X ^ 2 ≤ (X : ℝ) / log X ^ B := by
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 24 / 25)).eventuallyLE
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_natCast_atTop_atTop.eventually h] with X hx he
  have hX : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X from hx)
  have hx0 : 0 < (X : ℝ) := zero_lt_one.trans hX
  have hL := Real.log_pos hX
  change ‖log X ^ B‖ ≤ ‖(X : ℝ) ^ (24 / 25 : ℝ)‖ at he
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at he
  refine ⟨Real.one_le_rpow hX.le (by norm_num : (0 : ℝ) ≤ 1 / 50), ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < log X ^ B)).mpr
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg (level X))).trans ?_
  rw [level, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
  norm_num

private theorem error_budget {X L A D r t v w : ℝ} (hx : 0 ≤ X) (hl : 17 ≤ L)
    (hv : 0 < v) (hw : 0 < w) (hv' : v⁻¹ ≤ L) (hw' : w⁻¹ ≤ L)
    (hd : D ^ 2 ≤ X / L ^ (|A| + 3))
    (hr : r ≤ 1 / (L ^ (|A| + 3)) ^ 2) (ht : t ≤ 1 / (L ^ (|A| + 3)) ^ 2) :
    (D ^ 2 + 2 * (4 * X) * √(r + t)) / (v * w) ≤ X / L ^ A := by
  have hL : 0 < L := by linarith only [hl]
  let H := L ^ (|A| + 3)
  have hH : 0 < H := by unfold H; positivity
  have hs : √(r + t) ≤ 2 / H := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (add_le_add hr ht).trans ?_⟩
    rw [div_pow, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hnum : D ^ 2 + 2 * (4 * X) * √(r + t) ≤ L * X / H := by
    calc
      _ ≤ X / H + 2 * (4 * X) * (2 / H) := add_le_add hd
        (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = 17 * X / H := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl hx) hH.le
  rw [div_eq_mul_inv, mul_inv]
  calc
    _ ≤ L * X / H * (L * L) := mul_le_mul hnum
      (mul_le_mul hv' hw' (by positivity) hL.le) (by positivity) (by positivity)
    _ = X / L ^ |A| := by
      unfold H
      rw [Real.rpow_add hL, show L ^ (3 : ℝ) = L ^ 3 by norm_cast]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hx (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hl]) (le_abs_self A))

theorem uniform_budget (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ level X ∧ ∀ N N' : ℕ,
      X ≤ 2 * N → N ≤ 2 * X → X ≤ 2 * N' → N' ≤ 2 * X →
      (level X ^ 2 + 2 * ((4 * X : ℕ) : ℝ) *
        √(tail (sieve N) (level X) + tail (sieve N') (level X))) /
          (V (sieve N) * V (sieve N')) ≤ (X : ℝ) / log X ^ A := by
  filter_upwards [level_budget (|A| + 3), scale_bound (|A| + 3) (by positivity),
    R06Growth.logTop.eventually_ge_atTop 17] with X hd hs hl
  refine ⟨hd.1, ?_⟩
  intro N N' hN hN' hM hM'
  obtain ⟨hr, hv⟩ := hs N hN hN'
  obtain ⟨ht, hw⟩ := hs N' hM hM'
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact error_budget (Nat.cast_nonneg X) hl (V_pos (sieve_prime N)) (V_pos (sieve_prime N'))
    hv hw hd.2 hr ht

private theorem normalize {N N' a b u : ℕ} (f : ℕ → ℕ) {E B : ℝ}
    (he : |(∑ n ∈ Ioc a b, rough (prim N) n * rough (prim N') (f n)) -
      ((b - a : ℕ) : ℝ) * density (sieve N) (sieve N') u| ≤ E)
    (hb : E / (V (sieve N) * V (sieve N')) ≤ B) :
    |(∑ n ∈ Ioc a b, weight N n * weight N' (f n)) -
      ((b - a : ℕ) : ℝ) * singular (sieve N ∩ sieve N') u| ≤ B := by
  have hp := mul_pos (V_pos (sieve_prime N)) (V_pos (sieve_prime N'))
  simp_rw [weight, div_mul_div_comm]
  rw [← sum_div, ← density_div (sieve_prime N) (sieve_prime N') u, ← mul_div_assoc,
    ← sub_div, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right he hp.le).trans hb

theorem uniform (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ N N' : ℕ, X ≤ 2 * N → N ≤ 2 * X → X ≤ 2 * N' → N' ≤ 2 * X →
      ∀ a b u : ℕ, Ioc a b ⊆ Icc 1 (4 * X) →
        ((∀ n ∈ Ioc a b, u - n ∈ Icc 1 (4 * X)) →
          |(∑ n ∈ Ioc a b, weight N n * weight N' (u - n)) -
            ((b - a : ℕ) : ℝ) * singular (sieve N ∩ sieve N') u| ≤ (X : ℝ) / log X ^ A) ∧
        ((∀ n ∈ Ioc a b, n + u ∈ Icc 1 (4 * X)) →
          |(∑ n ∈ Ioc a b, weight N n * weight N' (n + u)) -
            ((b - a : ℕ) : ℝ) * singular (sieve N ∩ sieve N') u| ≤ (X : ℝ) / log X ^ A) := by
  filter_upwards [uniform_budget A] with X h
  intro N N' hN hN' hM hM' a b u hw
  have hb := h.2 N N' hN hN' hM hM'
  constructor
  · intro hf
    exact normalize (fun n => u - n)
      (reflected (sieve_prime N) (sieve_prime N') rfl rfl h.1 hw hf) hb
  · intro hf
    exact normalize (fun n => n + u)
      (shifted (sieve_prime N) (sieve_prime N') rfl rfl h.1 hw hf) hb

end
end R06Rough

namespace R06Sing

open Filter Finset Real TwinR06Terminal

noncomputable section

def factor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

lemma factor_bounds (p : ℕ) : 0 ≤ factor p ∧ factor p ≤ 1 := by
  unfold factor
  split
  · next h =>
      have hp : (2 : ℝ) < p := by exact_mod_cast h.2
      have hs : 1 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp]
      exact ⟨sub_nonneg.mpr ((div_le_one (by linarith : 0 < ((p : ℝ) - 1) ^ 2)).mpr hs),
        sub_le_self _ (by positivity)⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma factor_prod_nonneg (s : Finset ℕ) : 0 ≤ ∏ p ∈ s, factor p :=
  Finset.prod_nonneg fun p _ => (factor_bounds p).1

lemma factor_prod_le_one (s : Finset ℕ) : (∏ p ∈ s, factor p) ≤ 1 := by
  calc
    _ ≤ ∏ _p ∈ s, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun p _ => (factor_bounds p).1) (fun p _ => (factor_bounds p).2)
    _ = 1 := by simp

lemma factor_anti : Antitone (fun s : Finset ℕ => ∏ p ∈ s, factor p) := by
  intro s t h
  change (∏ p ∈ t, factor p) ≤ ∏ p ∈ s, factor p
  rw [← prod_sdiff (show s ⊆ t from h)]
  exact mul_le_of_le_one_left (factor_prod_nonneg s) (factor_prod_le_one _)

lemma factor_tail (s : Finset ℕ) {z : ℝ} (hz : 2 ≤ z)
    (hs : ∀ p ∈ s, p.Prime → 2 < p → z + 1 ≤ (p : ℝ)) :
    1 - 1 / z ≤ ∏ p ∈ s, factor p := by
  have hz0 : 0 < z := by linarith
  induction s using Finset.induction_on_min generalizing z with
  | empty => rw [prod_empty]; exact sub_le_self _ (by positivity)
  | insert p s hmin ih =>
    have hps : p ∉ s := fun h => lt_irrefl p (hmin p h)
    rw [prod_insert hps]
    by_cases hp : p.Prime ∧ 2 < p
    · have hzp := hs p (mem_insert_self _ _) hp.1 hp.2
      have hp2 : (2 : ℝ) < p := by exact_mod_cast hp.2
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hrest : 1 - 1 / (p : ℝ) ≤ ∏ q ∈ s, factor q := by
        refine ih hp2.le ?_ (by linarith)
        intro q hq _ _
        exact_mod_cast Nat.succ_le_of_lt (hmin q hq)
      calc
        _ ≤ 1 - 1 / ((p : ℝ) - 1) :=
          sub_le_sub_left (one_div_le_one_div_of_le hz0 (by linarith)) _
        _ = factor p * (1 - 1 / (p : ℝ)) := by
          rw [factor, ite_eq_left hp]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrest (factor_bounds p).1
    · rw [factor, ite_eq_right hp, one_mul]
      exact ih hz (fun q hq => hs q (mem_insert_of_mem hq)) hz0

lemma constant_bounds (w : Finset ℕ) {z : ℝ} (hz : 2 ≤ z)
    (hw : ∀ p : ℕ, p.Prime → 2 < p → p ∉ w → z + 1 ≤ (p : ℝ)) :
    (1 - 1 / z) * (∏ p ∈ w, factor p) ≤ ∏' p, factor p ∧
      (∏' p, factor p) ≤ ∏ p ∈ w, factor p := by
  have hb : BddBelow (Set.range (fun s : Finset ℕ => ∏ p ∈ s, factor p)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact factor_prod_nonneg s
  have hh : HasProd factor (⨅ s : Finset ℕ, ∏ p ∈ s, factor p) :=
    tendsto_atTop_ciInf factor_anti hb
  rw [hh.tprod_eq]
  refine ⟨le_ciInf (fun s => ?_), ciInf_le hb w⟩
  have hl : 1 - 1 / z ≤ ∏ p ∈ (w ∪ s) \ w, factor p :=
    factor_tail _ hz fun p hp hq hr => hw p hq hr (mem_sdiff.mp hp).2
  calc
    _ ≤ (∏ p ∈ (w ∪ s) \ w, factor p) * ∏ p ∈ w, factor p :=
      mul_le_mul_of_nonneg_right hl (factor_prod_nonneg w)
    _ = ∏ p ∈ w ∪ s, factor p := prod_sdiff subset_union_left
    _ ≤ _ := factor_anti (show s ⊆ w ∪ s from subset_union_right)

theorem S_pos : 0 < TwinR06Terminal.S := by
  have h := (constant_bounds ∅ (z := 2) le_rfl (by
    intro p _ hp _
    exact_mod_cast (show 2 + 1 ≤ p by omega))).1
  rw [prod_empty, mul_one] at h
  change 0 < 2 * ∏' p, factor p
  linarith only [h]

def corr (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)

lemma corr_nonneg {p : ℕ} (hp : 2 < p) : 0 ≤ corr p := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

lemma corr_bound (d : Finset ℕ) (hd : ∀ p ∈ d, 2 < p) :
    (∏ p ∈ d, corr p) ≤ (d.card : ℝ) + 1 := by
  induction d using Finset.induction_on_max with
  | empty => simp
  | insert p d hmax ih =>
    have hpd : p ∉ d := fun h => lt_irrefl p (hmax p h)
    have hp := hd p (mem_insert_self _ _)
    have hd' : ∀ q ∈ d, 2 < q := fun q hq => hd q (mem_insert_of_mem hq)
    have hc : d.card + 3 ≤ p := by
      have hsub : d ⊆ Ico 3 p := fun q hq => mem_Ico.mpr ⟨hd' q hq, hmax q hq⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h
      omega
    have hc' : (d.card : ℝ) + 3 ≤ p := by exact_mod_cast hc
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    rw [prod_insert hpd, card_insert_of_notMem hpd, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ corr p * ((d.card : ℝ) + 1) := mul_le_mul_of_nonneg_left (ih hd') (corr_nonneg hp)
      _ ≤ _ := by
        rw [corr, div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hp')]
        nlinarith only [hc']

def ratio (w : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ w then 1 else 1 - 1 / ((p : ℝ) - 1)

lemma ratio_bounds (w d : Finset ℕ) {z : ℝ} (hz : 2 ≤ z)
    (hd : ∀ p ∈ d, p ∉ w → z + 1 ≤ (p : ℝ)) :
    1 - (d.card : ℝ) / z ≤ (∏ p ∈ d, ratio w p) ∧ (∏ p ∈ d, ratio w p) ≤ 1 := by
  have hz0 : 0 < z := by linarith
  have h1 : 1 / z ≤ 1 := (div_le_one hz0).mpr (by linarith)
  have hr (p : ℕ) (hp : p ∈ d) : 1 - 1 / z ≤ ratio w p ∧ ratio w p ≤ 1 := by
    unfold ratio
    split
    · exact ⟨sub_le_self _ (by positivity), le_rfl⟩
    · next h =>
        have hzp := hd p hp h
        have hl : z ≤ (p : ℝ) - 1 := by linarith
        have h0 := hz0.trans_le hl
        exact ⟨sub_le_sub_left (one_div_le_one_div_of_le hz0 hl) _, sub_le_self _ (by positivity)⟩
  constructor
  · calc
      _ ≤ (1 - 1 / z) ^ d.card := by
        simpa only [mul_neg, ← sub_eq_add_neg, ← mul_div_assoc, mul_one] using
          one_add_mul_le_pow (show -2 ≤ -(1 / z) by linarith) d.card
      _ = ∏ _p ∈ d, (1 - 1 / z) := (prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr h1) (fun p hp => (hr p hp).1)
  · calc
      _ ≤ ∏ _p ∈ d, (1 : ℝ) := Finset.prod_le_prod₀
        (fun p hp => (sub_nonneg.mpr h1).trans (hr p hp).1) (fun p hp => (hr p hp).2)
      _ = 1 := by simp

lemma corr_filter (w d : Finset ℕ) (hd : ∀ p ∈ d, 2 < p) :
    (∏ p ∈ d.filter (· ∈ w), corr p) = (∏ p ∈ d, ratio w p) * ∏ p ∈ d, corr p := by
  rw [prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  by_cases h : p ∈ w
  · simp [ratio, h]
  · have hp2 : (2 : ℝ) < p := by exact_mod_cast hd p hp
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [ratio, corr, if_neg h]
    field_simp
    ring

lemma scalar {B A R D m z : ℝ} (hz : 0 < z) (hm : 0 ≤ m) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (ha : (1 - 1 / z) * B ≤ A ∧ A ≤ B) (hr : 1 - m / z ≤ R ∧ R ≤ 1)
    (hd : 0 ≤ D) (hd' : D ≤ m + 1) :
    |2 * B * (R * D) - 2 * A * D| ≤ 2 * (m + 1) ^ 2 / z := by
  have he : |B * R - A| ≤ (m + 1) / z := by
    apply abs_sub_le_iff.mpr
    constructor
    · calc
        _ ≤ B - (1 - 1 / z) * B := sub_le_sub (mul_le_of_le_one_right hb hr.2) ha.1
        _ = B / z := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hm, hb']) hz.le
    · calc
        _ ≤ B - B * (1 - m / z) := sub_le_sub ha.2 (mul_le_mul_of_nonneg_left hr.1 hb)
        _ = m * B / z := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          ((mul_le_of_le_one_right hm hb').trans (by linarith)) hz.le
  rw [show 2 * B * (R * D) - 2 * A * D = 2 * (B * R - A) * D by ring,
    abs_mul, abs_mul, abs_of_nonneg hd, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * ((m + 1) / z) * (m + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hd' hd (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem singular_error {w : Finset ℕ} {z : ℝ} (hz : 2 ≤ z)
    (hw : ∀ p ∈ w, Nat.Prime p)
    (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z + 1 → p ∈ w) {t : ℕ} (ht : 1 ≤ t) :
    |R06Density.singular w t - TwinR06Terminal.sing t| ≤
      2 * (((t.primeFactors.filter (2 < ·)).card : ℝ) + 1) ^ 2 / z := by
  have h2 := hsmall 2 Nat.prime_two (by norm_num; linarith)
  have hz0 : 0 < z := by linarith
  rw [R06Density.singular_eq hw h2, sing]
  by_cases ht' : Even t
  · rw [if_pos ht', if_pos ht']
    let d := t.primeFactors.filter (2 < ·)
    have hd (p : ℕ) (hp : p ∈ d) : 2 < p := (mem_filter.mp hp).2
    have hmiss (p : ℕ) (hp : p.Prime) (hn : p ∉ w) : z + 1 ≤ (p : ℝ) :=
      (lt_of_not_ge (fun h => hn (hsmall p hp h))).le
    have hbase : (∏ p ∈ w.filter (2 < ·), (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
        ∏ p ∈ w, factor p := by
      rw [prod_filter]
      exact prod_congr rfl fun p hp => by simp [factor, hw p hp]
    have hdw : (w.filter (2 < ·)).filter (· ∣ t) = d.filter (· ∈ w) := by
      ext p
      simp only [d, mem_filter, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨⟨⟨hw p h.1.1, h.2, by omega⟩, h.1.2⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, h.1.2⟩, h.1.1.2.1⟩⟩
    rw [hbase, hdw]
    change |2 * (∏ p ∈ w, factor p) * (∏ p ∈ d.filter (· ∈ w), corr p) -
      2 * (∏' p, factor p) * (∏ p ∈ d, corr p)| ≤ 2 * ((d.card : ℝ) + 1) ^ 2 / z
    rw [corr_filter w d hd]
    exact scalar hz0 (Nat.cast_nonneg _) (factor_prod_nonneg w) (factor_prod_le_one w)
      (constant_bounds w hz (fun p hp _ => hmiss p hp))
      (ratio_bounds w d hz (fun p hp => hmiss p (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1))
      (Finset.prod_nonneg fun p hp => corr_nonneg (hd p hp)) (corr_bound d hd)
  · rw [if_neg ht', if_neg ht', sub_self, abs_zero]
    positivity

lemma card_window {X t : ℕ} (hX : 0 < X) (hL : 3 ≤ log X) (ht : 1 ≤ t) (ht' : t ≤ 4 * X) :
    ((t.primeFactors.filter (2 < ·)).card : ℝ) + 1 ≤ 5 * log X := by
  have hpow : 2 ^ t.primeFactors.card ≤ 4 * X := by
    calc
      _ = ∏ _p ∈ t.primeFactors, (2 : ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ t.primeFactors, p := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ t := Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd _)
      _ ≤ _ := ht'
  have hl := log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ t.primeFactors.card)
    (show (2 : ℝ) ^ t.primeFactors.card ≤ 4 * X by exact_mod_cast hpow)
  rw [log_pow, log_mul (by norm_num) (Nat.cast_ne_zero.mpr hX.ne')] at hl
  have hf : ((t.primeFactors.filter (2 < ·)).card : ℝ) ≤ t.primeFactors.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ log 2 by linarith only [log_two_gt_d9])
    (Nat.cast_nonneg t.primeFactors.card)
  linarith only [hl, hf, h2, hL, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

lemma window_cut (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, X ≤ 2 * N → (log X) ^ A + 1 ≤ R06Growth.cut N := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((R06Growth.log_rpow_le_cut (A + 1)).and
    (R06Growth.logTop.eventually_ge_atTop ((2 : ℝ) ^ A + 1)))
  filter_upwards [eventually_ge_atTop (2 * m), eventually_gt_atTop (1 : ℕ)] with X hx hX
  intro N hn
  obtain ⟨hc, hN⟩ := hm N (by omega)
  have hN1 : 1 ≤ log N := by linarith only [hN, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) A]
  have hp : 0 < log N := by linarith
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hlog := R06Growth.log_window (zero_lt_one.trans hX1)
    (show 0 < (N : ℝ) by exact_mod_cast (by omega : 0 < N))
    (by exact_mod_cast hn)
  calc
    _ ≤ (2 * log N) ^ A + 1 := by
      gcongr
      linarith only [hlog, hN1]
    _ = (2 : ℝ) ^ A * (log N) ^ A + 1 := by rw [Real.mul_rpow (by norm_num) hp.le]
    _ ≤ (log N) ^ A * log N := by
      nlinarith only [Real.one_le_rpow hN1 hA,
        mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hp.le A)]
    _ = (log N) ^ (A + 1) := (Real.rpow_add_one hp.ne' A).symm
    _ ≤ _ := hc

set_option maxHeartbeats 600000 in
theorem singular_tail (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ N N' : ℕ, X ≤ 2 * N → N ≤ 2 * X → X ≤ 2 * N' → N' ≤ 2 * X →
      ∀ t : ℕ, 1 ≤ t → t ≤ 4 * X →
        |R06Density.singular (R06Growth.primes (R06Growth.cut N) ∩
          R06Growth.primes (R06Growth.cut N')) t - TwinR06Terminal.sing t| ≤ 1 / (log X) ^ C := by
  filter_upwards [window_cut (C + 3) (by linarith), R06Growth.logTop.eventually_ge_atTop 50,
    eventually_gt_atTop (0 : ℕ)] with X hcut hL hX
  intro N N' hn _ hn' _ t ht ht'
  let z := (log X) ^ (C + 3)
  have hL0 : 0 < log X := by linarith
  have hz : 2 ≤ z := by
    calc
      (2 : ℝ) ≤ log X := by linarith
      _ = (log X) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ z := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hz0 : 0 < z := by linarith
  have hmem (M : ℕ) (hm : X ≤ 2 * M) (p : ℕ) (hp : p.Prime) (h : (p : ℝ) ≤ z + 1) :
      p ∈ R06Growth.primes (R06Growth.cut M) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, Nat.le_floor (h.trans (hcut M hm))⟩, hp⟩
  calc
    _ ≤ 2 * (((t.primeFactors.filter (2 < ·)).card : ℝ) + 1) ^ 2 / z :=
      singular_error hz (fun _ hp => (mem_filter.mp (mem_inter.mp hp).1).2)
        (fun p hp h => mem_inter.mpr ⟨hmem N hn p hp h, hmem N' hn' p hp h⟩) ht
    _ ≤ 2 * (5 * log X) ^ 2 / z := by
      have hc := card_window hX (by linarith) ht ht'
      gcongr
    _ ≤ _ := by
      have he : z = (log X) ^ C * log X ^ 2 * log X := by
        unfold z
        rw [show C + 3 = C + 2 + 1 by ring, Real.rpow_add_one hL0.ne',
          Real.rpow_add hL0, Real.rpow_two]
      rw [div_le_div_iff₀ hz0 (by positivity), he]
      nlinarith only [mul_le_mul_of_nonneg_left hL
        (show 0 ≤ (log X) ^ C * log X ^ 2 by positivity)]

theorem sing_two : TwinR06Terminal.sing 2 = TwinR06Terminal.S := by
  rw [sing, ite_eq_left even_two, Nat.prime_two.primeFactors,
    show ({2} : Finset ℕ).filter (2 < ·) = ∅ by decide, prod_empty, mul_one]

end

end R06Sing

namespace R06SpanApprox

open Finset Real TwinR06Trunc
noncomputable section

def divTail (P : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)), (d.divisors.card : ℝ) ^ 4 / d

theorem divTail_nonneg (P : ℕ) (R : ℝ) : 0 ≤ divTail P R :=
  sum_nonneg fun _ _ => by positivity

theorem divTail_one {R : ℝ} (hR : 1 ≤ R) : divTail 1 R = 0 := by
  unfold divTail
  refine sum_eq_zero ?_
  intro d hd
  obtain ⟨hd, hlt⟩ := mem_filter.mp hd
  have hd' : d = 1 := Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp hd).1
  rw [hd', Nat.cast_one] at hlt
  exact (hR.not_gt hlt).elim

theorem divTail_primes (S : Finset ℕ) (R : ℝ) :
    divTail (∏ p ∈ S, p) R = R06Rankin.tail S R := rfl

def shift (z : ℤ) (n : ℕ) : ℕ := ((n : ℤ) + z).toNat

def pattern (P Q : ℕ) (z : ℤ) (n : ℕ) : ℝ := rough P n * rough Q (shift z n)

theorem single_pattern (P n : ℕ) : pattern P 1 0 n = rough P n := by
  simp [pattern, rough]

theorem plus_pattern (P Q n : ℕ) : pattern P Q 2 n = rough P n * rough Q (n + 2) := by
  rw [pattern, show shift 2 n = n + 2 by unfold shift; omega]

theorem minus_pattern (P Q n : ℕ) : pattern P Q (-2) n = rough P n * rough Q (n - 2) := by
  rw [pattern, show shift (-2) n = n - 2 by unfold shift; omega]

private theorem pattern_abs_le (P Q : ℕ) (z : ℤ) (n : ℕ) : |pattern P Q z n| ≤ 1 := by
  unfold pattern rough
  split_ifs <;> norm_num

private theorem log_bound {N n : ℕ} (hN : 8 ≤ N) (hn : n ∈ Icc 1 (8 * N)) :
    |log (n : ℝ)| ≤ 2 * log (N : ℝ) := by
  obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
  have h : n ≤ N ^ 2 := hn₂.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hN)
  rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
  have h' := Real.log_le_log (Nat.cast_pos.mpr (show 0 < n from hn₁))
    (show (n : ℝ) ≤ (N : ℝ) ^ 2 by exact_mod_cast h)
  simpa using h'

private theorem log_lower {N : ℕ} (hN : 8 ≤ N) : 1 ≤ log (N : ℝ) := by
  have hb : (2 : ℝ) ^ 2 ≤ N := by exact_mod_cast (show 2 ^ 2 ≤ N by omega)
  refine le_trans ?_ (Real.log_le_log (by norm_num) hb)
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith only [Real.log_two_gt_d9]

private theorem freeze_sq {w l a c b u C L δ : ℝ} (hL : 1 ≤ L) (hδ : δ ≤ 1)
    (hw : |w| ≤ 2 * L) (hl : |l| ≤ 2 * L) (ha : |l - a| ≤ δ)
    (hc : |c| ≤ C) (hb : |b| ≤ 1) :
    (w * l * (c * b) - w * (a * c * u)) ^ 2 ≤
      72 * C ^ 2 * L ^ 4 * (δ ^ 2 + (b - u) ^ 2) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hc
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have he : |a| ≤ 3 * L := by
    have hh := abs_sub_le a l 0
    rw [sub_zero, sub_zero, abs_sub_comm a l] at hh
    linarith only [hh, hl, ha, hδ, hL]
  have h₁ : |w * c * b| ≤ 6 * C * L ^ 2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (2 * L) * C * 1 := by gcongr
      _ ≤ (2 * L) * C * (3 * L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hL]) (by positivity)
      _ = _ := by ring
  have h₂ : |w * c * a| ≤ 6 * C * L ^ 2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (2 * L) * C * (3 * L) := by gcongr
      _ = _ := by ring
  have hs (v x y : ℝ) (hv : |v| ≤ 6 * C * L ^ 2) (hx : |x| ≤ y) :
      (v * x) ^ 2 ≤ (6 * C * L ^ 2) ^ 2 * y ^ 2 := by
    rw [mul_pow, ← sq_abs v, ← sq_abs x]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 2)
      (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _) (sq_nonneg _)
  have hu := hs _ _ _ h₂ (le_refl |b - u|)
  rw [sq_abs] at hu
  have hsum (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith only [sq_nonneg (x - y)]
  rw [show w * l * (c * b) - w * (a * c * u) =
    w * c * b * (l - a) + w * c * a * (b - u) by ring]
  refine (hsum _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hs _ _ _ h₁ ha) hu) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
  exact le_of_eq (by ring)

variable {M N t D : ℕ} {W : Finset ℕ} {R C : ℝ}

private theorem shifted_sq {P Q : ℕ} {z : ℤ} {s : Finset W}
    (hN : 8 ≤ N) (ht : t ≤ 8 * N) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hz : z ≤ 2) (hs : ∀ m ∈ s, m.val < t ∧ 1 ≤ shift z (t - m.val)) :
    (∑ m ∈ s, (pattern P Q z (t - m.val) -
      trunc P R (t - m.val) * trunc Q R (shift z (t - m.val))) ^ 2) ≤
      10 * (N : ℝ) * (divTail P R + divTail Q R) := by
  let f (m : W) := t - m.val
  let g (m : W) := shift z (f m)
  have hf : Set.InjOn f ↑s := by
    intro m hm n hn he
    have hm' := (hs m hm).1
    have hn' := (hs n hn).1
    apply Subtype.ext
    unfold f at he
    omega
  have hg : Set.InjOn g ↑s := by
    intro m hm n hn he
    have hm' : 1 ≤ g m := (hs m hm).2
    have hn' : 1 ≤ g n := (hs n hn).2
    apply hf hm hn
    unfold g shift at hm' hn' he
    omega
  have h₁ (m : W) (hm : m ∈ s) : f m ∈ Icc 1 (10 * N) := by
    have hmt := (hs m hm).1
    apply mem_Icc.mpr
    unfold f
    omega
  have h₂ (m : W) (hm : m ∈ s) : g m ∈ Icc 1 (10 * N) := by
    refine mem_Icc.mpr ⟨(hs m hm).2, ?_⟩
    unfold g shift f
    omega
  refine (sum_product_sq_le hP hQ hR hR hf hg h₁ h₂).trans ?_
  rw [mul_add]
  push_cast
  exact le_rfl

private theorem size_loss (hN : 8 ≤ N) (hW : W ⊆ Icc 1 (2 * N)) (s : Finset W) :
    (s.card : ℝ) * ((N : ℝ) ^ (-(1 / 100) : ℝ)) ^ 2 ≤
      2 * (N : ℝ) ^ (1 - 2 / 100 : ℝ) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs : s.card ≤ 2 * N := by
    have hw := card_le_card hW
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hw
    simpa using (card_le_univ s).trans (by simpa using hw : Fintype.card W ≤ 2 * N)
  calc
    _ ≤ 2 * (N : ℝ) * ((N : ℝ) ^ (-(1 / 100) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
    _ = _ := by
      rw [mul_assoc, sq, ← Real.rpow_add hn,
        show (1 - 2 / 100 : ℝ) = 1 + (-(1 / 100) + -(1 / 100)) by norm_num,
        Real.rpow_add hn 1, Real.rpow_one]

private def exactTerm (t P Q : ℕ) (z : ℤ) (cell : ℕ → Fin M)
    (c : Fin M → ℕ → ℝ) (m : W) : ℝ :=
  log (m.val : ℝ) * log ((t - m.val : ℕ) : ℝ) *
    (c (cell m) (m.val % 6) * pattern P Q z (t - m.val))

private def approxTerm (t P Q : ℕ) (R : ℝ) (z : ℤ) (cell : ℕ → Fin M)
    (c : Fin M → ℕ → ℝ) (l : Fin M → ℝ) (m : W) : ℝ :=
  log (m.val : ℝ) * (l (cell m) * c (cell m) (m.val % 6) *
    (trunc P R (t - m.val) * trunc Q R (shift z (t - m.val))))

private theorem approxTerm_mem {P Q : ℕ} {z : ℤ} {cell : ℕ → Fin M}
    {c : Fin M → ℕ → ℝ} (l : Fin M → ℝ) (hR : 1 ≤ R) (hD : 6 * R ^ 2 ≤ (D : ℝ))
    (hs : ∀ m : W, c (cell m) (m.val % 6) ≠ 0 → m.val < t ∧ 1 ≤ shift z (t - m.val)) :
    (WithLp.toLp 2 (approxTerm t P Q R z cell c l) : EuclideanSpace ℝ W) ∈
      R06Span.E W D cell (fun m => log (m : ℝ)) := by
  refine R06Span.trunc_mem W D cell (fun m => log (m : ℝ)) (t := t) (zero_le_one.trans hR)
    hD (fun _ => P) (fun _ => Q) (fun m => shift z (t - m.val)) (fun _ _ => z)
    (fun i r => l i * c i r) ?_
  intro m hm
  obtain ⟨hlt, hpos⟩ := hs m (right_ne_zero_of_mul hm)
  unfold shift at hpos ⊢
  omega

set_option maxHeartbeats 600000 in
private theorem approxTerm_sq {P Q : ℕ} {z : ℤ} {cell : ℕ → Fin M}
    {c : Fin M → ℕ → ℝ} {l : Fin M → ℝ}
    (hN : 8 ≤ N) (hW : W ⊆ Icc 1 (2 * N)) (ht : t ≤ 8 * N)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hz : z ≤ 2)
    (hs : ∀ m : W, c (cell m) (m.val % 6) ≠ 0 → m.val < t ∧ 1 ≤ shift z (t - m.val) ∧
      |c (cell m) (m.val % 6)| ≤ C ∧
      |log ((t - m.val : ℕ) : ℝ) - l (cell m)| ≤ (N : ℝ) ^ (-(1 / 100) : ℝ)) :
    (∑ m : W, (exactTerm t P Q z cell c m - approxTerm t P Q R z cell c l m) ^ 2) ≤
      72 * C ^ 2 * log (N : ℝ) ^ 4 * (2 * (N : ℝ) ^ (1 - 2 / 100 : ℝ) +
        10 * (N : ℝ) * (divTail P R + divTail Q R)) := by
  classical
  let s := univ.filter (fun m : W => c (cell m) (m.val % 6) ≠ 0)
  have ha (m : W) (hm : m ∈ s) := hs m (mem_filter.mp hm).2
  have hb := shifted_sq (s := s) hN ht hP hQ hR hz
    (fun m hm => ⟨(ha m hm).1, (ha m hm).2.1⟩)
  let e (m : W) := exactTerm t P Q z cell c m - approxTerm t P Q R z cell c l m
  have he : (∑ m : W, e m ^ 2) = ∑ m ∈ s, e m ^ 2 := by
    symm
    refine sum_subset (subset_univ s) ?_
    intro m _ hm
    have hc : c (cell m) (m.val % 6) = 0 := by simpa [s] using hm
    simp [e, exactTerm, approxTerm, hc]
  change (∑ m : W, e m ^ 2) ≤ _
  rw [he]
  refine le_trans (b := 72 * C ^ 2 * log (N : ℝ) ^ 4 * ∑ m ∈ s,
    (((N : ℝ) ^ (-(1 / 100) : ℝ)) ^ 2 + (pattern P Q z (t - m.val) -
      trunc P R (t - m.val) * trunc Q R (shift z (t - m.val))) ^ 2)) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum ?_
    intro m hm
    obtain ⟨hmt, _, hc, hl⟩ := ha m hm
    have hwm := mem_Icc.mp (hW m.property)
    have hw := log_bound hN (n := m.val) (mem_Icc.mpr (by omega))
    have hn := log_bound hN (n := t - m.val) (mem_Icc.mpr (by omega))
    have hd : (N : ℝ) ^ (-(1 / 100) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    exact freeze_sq (log_lower hN) hd hw hn hl hc (pattern_abs_le P Q z (t - m.val))
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (size_loss hN hW s) hb) (by positivity)

private theorem combine_sq {ι κ : Type*} [Fintype κ] (s : Finset ι) (bad : Finset κ)
    (F : κ → ℝ) (f g : ι → κ → ℝ) (B : ℝ) (U : ι → ℝ)
    (hF : ∀ m ∉ bad, F m = ∑ i ∈ s, f i m)
    (hbad : ∀ m ∈ bad, |F m| ≤ B) (hg : ∀ m ∈ bad, ∀ i ∈ s, g i m = 0)
    (hu : ∀ i ∈ s, (∑ m, (f i m - g i m) ^ 2) ≤ U i) :
    (∑ m, (F m - ∑ i ∈ s, g i m) ^ 2) ≤
      (bad.card : ℝ) * B ^ 2 + s.card * ∑ i ∈ s, U i := by
  classical
  calc
    _ ≤ ∑ m, ((if m ∈ bad then B ^ 2 else 0) +
        (s.card : ℝ) * ∑ i ∈ s, (f i m - g i m) ^ 2) := by
      refine sum_le_sum ?_
      intro m _
      by_cases hm : m ∈ bad
      · rw [ite_eq_left hm, sum_eq_zero (hg m hm), sub_zero, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hbad m hm) 2).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hm, zero_add, hF m hm, ← sum_sub_distrib]
        simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => f i m - g i m)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        nsmul_eq_mul, ← mul_sum, sum_comm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum hu) (by positivity))

variable {ι : Type*} {cell : ℕ → Fin M} {bad : Finset W} {s : Finset ι}
  {P Q : ι → ℕ} {z : ι → ℤ} {c : ι → Fin M → ℕ → ℝ} {l : Fin M → ℝ} {F : W → ℝ}

def Active (W : Finset ℕ) (cell : ℕ → Fin M) (bad : Finset W) (N t : ℕ) (C : ℝ)
    (s : Finset ι) (z : ι → ℤ) (c : ι → Fin M → ℕ → ℝ) (l : Fin M → ℝ) : Prop :=
  ∀ i ∈ s, ∀ m : W, c i (cell m) (m.val % 6) ≠ 0 → m ∉ bad ∧
    m.val < t ∧ 1 ≤ shift (z i) (t - m.val) ∧ |c i (cell m) (m.val % 6)| ≤ C ∧
    |log ((t - m.val : ℕ) : ℝ) - l (cell m)| ≤ (N : ℝ) ^ (-(1 / 100) : ℝ)

def Agrees (W : Finset ℕ) (cell : ℕ → Fin M) (bad : Finset W) (t : ℕ) (s : Finset ι)
    (P Q : ι → ℕ) (z : ι → ℤ) (c : ι → Fin M → ℕ → ℝ) (F : W → ℝ) : Prop :=
  ∀ m ∉ bad, F m = log (m.val : ℝ) * log ((t - m.val : ℕ) : ℝ) *
    ∑ i ∈ s, c i (cell m) (m.val % 6) * pattern (P i) (Q i) (z i) (t - m.val)

set_option maxHeartbeats 600000 in
theorem approx_sum (hN : 8 ≤ N) (hW : W ⊆ Icc 1 (2 * N)) (ht : t ≤ 8 * N)
    (hR : 1 ≤ R) (hD : 6 * R ^ 2 ≤ (D : ℝ))
    (hp : ∀ i ∈ s, 1 ≤ P i ∧ 1 ≤ Q i ∧ z i ≤ 2)
    (hs : Active W cell bad N t C s z c l) (hF : Agrees W cell bad t s P Q z c F)
    (hbad : ∀ m ∈ bad, |F m| ≤ 4 * C * log (N : ℝ) ^ 2) :
    ∃ e : W → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ W) ∈
      R06Span.E W D cell (fun m => log (m : ℝ)) ∧
      (∑ m : W, (F m - e m) ^ 2) ≤
        (bad.card : ℝ) * (4 * C * log (N : ℝ) ^ 2) ^ 2 + (s.card : ℝ) *
        ∑ i ∈ s, 72 * C ^ 2 * log (N : ℝ) ^ 4 * (2 * (N : ℝ) ^ (1 - 2 / 100 : ℝ) +
          10 * (N : ℝ) * (divTail (P i) R + divTail (Q i) R)) := by
  let f (i : ι) (m : W) := exactTerm t (P i) (Q i) (z i) cell (c i) m
  let g (i : ι) (m : W) := approxTerm t (P i) (Q i) R (z i) cell (c i) l m
  refine ⟨fun m => ∑ i ∈ s, g i m, ?_, ?_⟩
  · have he : (WithLp.toLp 2 (fun m => ∑ i ∈ s, g i m) : EuclideanSpace ℝ W) =
        ∑ i ∈ s, (WithLp.toLp 2 (g i) : EuclideanSpace ℝ W) := by
      apply PiLp.ext
      intro m
      rw [R06Span.eval_sum]
    rw [he]
    refine Submodule.sum_mem _ ?_
    intro i hi
    exact approxTerm_mem l hR hD (fun m hm =>
      ⟨(hs i hi m hm).2.1, (hs i hi m hm).2.2.1⟩)
  refine combine_sq s bad F f g _ _ ?_ hbad ?_ ?_
  · intro m hm
    rw [hF m hm, mul_sum]
    rfl
  · intro m hm i hi
    have hc : c i (cell m) (m.val % 6) = 0 := by
      by_contra hn
      exact (hs i hi m hn).1 hm
    simp [g, approxTerm, hc]
  · intro i hi
    obtain ⟨hP, hQ, hz⟩ := hp i hi
    exact approxTerm_sq hN hW ht hP hQ hR hz (fun m hm => (hs i hi m hm).2)

private theorem sum_bound {K T Y b n : ℝ} (L : ℝ) (hK : 1 ≤ K) (hk : (s.card : ℝ) ≤ K)
    (hT : 0 ≤ T) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (htail : ∀ i ∈ s, divTail (P i) R + divTail (Q i) R ≤ T) :
    b * (4 * C * L ^ 2) ^ 2 + (s.card : ℝ) * ∑ i ∈ s, 72 * C ^ 2 * L ^ 4 *
      (2 * Y + 10 * n * (divTail (P i) R + divTail (Q i) R)) ≤
      720 * C ^ 2 * K ^ 2 * L ^ 4 * (b + Y + n * T) := by
  have hk' : 0 ≤ K := zero_le_one.trans hK
  rw [add_assoc b, mul_add (720 * C ^ 2 * K ^ 2 * L ^ 4)]
  apply add_le_add
  · calc
      _ = 16 * (C ^ 2 * L ^ 4 * b) := by ring
      _ ≤ (720 * K ^ 2) * (C ^ 2 * L ^ 4 * b) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hK]) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (s.card : ℝ) * ∑ _i ∈ s, 72 * C ^ 2 * L ^ 4 * (10 * Y + 10 * n * T) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _)
        intro i hi
        exact mul_le_mul_of_nonneg_left (add_le_add (by linarith only [hY])
          (mul_le_mul_of_nonneg_left (htail i hi) (by positivity))) (by positivity)
      _ ≤ K * (K * (72 * C ^ 2 * L ^ 4 * (10 * Y + 10 * n * T))) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
      _ = _ := by ring

theorem approx_uniform {K T : ℝ} (hN : 8 ≤ N) (hW : W ⊆ Icc 1 (2 * N)) (ht : t ≤ 8 * N)
    (hR : 1 ≤ R) (hD : 6 * R ^ 2 ≤ (D : ℝ))
    (hp : ∀ i ∈ s, 1 ≤ P i ∧ 1 ≤ Q i ∧ z i ≤ 2)
    (hs : Active W cell bad N t C s z c l) (hF : Agrees W cell bad t s P Q z c F)
    (hbad : ∀ m ∈ bad, |F m| ≤ 4 * C * log (N : ℝ) ^ 2)
    (hK : 1 ≤ K) (hk : (s.card : ℝ) ≤ K) (hT : 0 ≤ T)
    (htail : ∀ i ∈ s, divTail (P i) R + divTail (Q i) R ≤ T) :
    ∃ e : W → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ W) ∈
      R06Span.E W D cell (fun m => log (m : ℝ)) ∧
      (∑ m : W, (F m - e m) ^ 2) ≤ 720 * C ^ 2 * K ^ 2 * log (N : ℝ) ^ 4 *
        ((bad.card : ℝ) + (N : ℝ) ^ (1 - 2 / 100 : ℝ) + (N : ℝ) * T) := by
  obtain ⟨e, he, hsq⟩ := approx_sum hN hW ht hR hD hp hs hF hbad
  exact ⟨e, he, hsq.trans (sum_bound _ hK hk hT (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) htail)⟩

end
end R06SpanApprox

namespace R06Coarse

open Ref06Edges
open TwinR06Terminal (Kernel I D conv conv_comm Split)
open R06LabelsTail (Bounded expect)
open scoped Classical

noncomputable section

variable {ι : Type}

def assign (cell : ℕ → ι) (a : ι → Label) : ℕ → Label := a ∘ cell

def W (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) := active R (assign cell a)

def E (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) := background R (assign cell a)

def G (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) (V : Finset ℕ) :=
  g V (W R cell a) (E R cell a)

def marginal (R : Set ℕ) (cell : ℕ → ι) (p : ι → ℝ) (V : Finset ℕ) (n : ℕ) :=
  p (cell (start n)) * f V R n

def GX (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) (X : ℕ) : Kernel :=
  fun z => G R cell a (I X) z.toNat

def MX (R : Set ℕ) (cell : ℕ → ι) (p : ι → ℝ) (X : ℕ) : Kernel :=
  fun z => marginal R cell p (I X) z.toNat

def signedX (W₀ : Set ℕ) (s : ℕ → ℝ) (X j : ℕ) : Kernel :=
  fun z => d (I X) W₀ s j z.toNat

theorem edge_data (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) :
    Active R (W R cell a) ∧ Background R (W R cell a) (E R cell a) :=
  ⟨active_ok R _, background_ok R _⟩

theorem splitX (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) {s : ℕ → ℝ}
    (hs : Signed (W R cell a) s) (X : ℕ) :
    Split X (A (W R cell a) (E R cell a) s) (B (W R cell a) (E R cell a) s)
      (GX R cell a X) (signedX (W R cell a) s X 2) (signedX (W R cell a) s X 0) := by
  intro n _
  obtain ⟨hw, he⟩ := edge_data R cell a
  simpa only [GX, G, signedX, Int.toNat_natCast, TwinR06Terminal.f, f] using
    decomposition hw he hs (I X) n

theorem G_local (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) (V : Finset ℕ) (n : ℕ) :
    G R cell a V n = selection R n (a (cell (start n))) * f V R n :=
  g_local V R (assign cell a) n

def law (p : ι → ℝ) (i : ι) := mass (p i)

def rough (R : Set ℕ) (n : ℕ) : ℝ := if n ∈ R then 1 else 0

def term (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) (m : ℕ) (v : ℝ) : ℝ :=
  if m ∈ W R cell a then v else 0

def total (R : Set ℕ) (cell : ℕ → ι) (V : Finset ℕ) (w : ℕ → ℝ) (a : ι → Label) :=
  ∑ m ∈ V, term R cell a m (w m)

def nominal (R : Set ℕ) (cell : ℕ → ι) (p : ι → ℝ) (V : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ m ∈ V, 2 * p (cell m) ^ 2 * rough R m * rough R (m + 2) * w m

theorem total_eq (R : Set ℕ) (cell : ℕ → ι) (V : Finset ℕ) (w : ℕ → ℝ) (a : ι → Label) :
    total R cell V w a = ∑ m ∈ V.filter (fun m => m ∈ W R cell a), w m := by
  rw [Finset.sum_filter]
  rfl

theorem total_one (R : Set ℕ) (cell : ℕ → ι) (V : Finset ℕ) (a : ι → Label) :
    total R cell V (fun _ => 1) a = ((V.filter (fun m => m ∈ W R cell a)).card : ℝ) := by
  simp [total_eq]

def twinWeight (V : Finset ℕ) (m : ℕ) : ℝ :=
  if m + 2 ∈ V then Real.log m * Real.log (m + 2 : ℕ) else 0

theorem total_twins (R : Set ℕ) (cell : ℕ → ι) (V : Finset ℕ) (a : ι → Label) :
    total R cell V (twinWeight V) a =
      ∑ m ∈ V.filter (fun m => m + 2 ∈ V ∧ m ∈ W R cell a),
        Real.log m * Real.log (m + 2 : ℕ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : m ∈ W R cell a <;> simp [term, twinWeight, h]

theorem nominal_twins (R : Set ℕ) (cell : ℕ → ι) (p : ι → ℝ) (V : Finset ℕ) :
    nominal R cell p V (twinWeight V) =
      ∑ m ∈ V, 2 * p (cell m) ^ 2 * (f V R m * f V R (m + 2)) := by
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hr : m ∈ R <;> by_cases hs : m + 2 ∈ R <;>
    by_cases hi : m + 2 ∈ V <;> simp [f, rough, twinWeight, hm, hi, hr, hs]

section
variable [Fintype ι] [DecidableEq ι]

private theorem exch (p : ι → ℝ) (V : Finset ℕ) (F : (ι → Label) → ℕ → ℝ) :
    expect (law p) (fun a => ∑ n ∈ V, F a n) =
      ∑ n ∈ V, expect (law p) (fun a => F a n) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] in
theorem term_local (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) (m : ℕ) (v : ℝ) :
    term R cell a m v = if Eligible R m ∧ Ref06Edges.Star (a (cell m)) then v else 0 := by
  unfold term
  by_cases hm : m ∈ W R cell a
  · have he : Eligible R m ∧ Ref06Edges.Star (a (cell m)) := hm
    rw [ite_eq_left hm, ite_eq_left he]
  · have he : ¬ (Eligible R m ∧ Ref06Edges.Star (a (cell m))) := hm
    rw [ite_eq_right hm, ite_eq_right he]

theorem mean_term {R : Set ℕ} (hR : Mask R) (cell : ℕ → ι) (p : ι → ℝ) (m : ℕ) (v : ℝ) :
    expect (law p) (fun a => term R cell a m v) =
      2 * p (cell m) ^ 2 * rough R m * rough R (m + 2) * v := by
  have h : Eligible R m ↔ m ∈ R ∧ m + 2 ∈ R :=
    ⟨fun he => he.2, fun he => ⟨pair_residue hR he.1 he.2, he⟩⟩
  simp only [term_local]
  refine (expectation_eval p (cell m)
    (fun l => if Eligible R m ∧ Ref06Edges.Star l then v else 0)).trans ?_
  by_cases hl : m ∈ R <;> by_cases hr : m + 2 ∈ R <;>
    norm_num [h, hl, hr, Fin.sum_univ_succ, mass, Ref06Edges.Star, rough] <;> ring

theorem mean_total {R : Set ℕ} (hR : Mask R) (cell : ℕ → ι) (p : ι → ℝ)
    (V : Finset ℕ) (w : ℕ → ℝ) :
    expect (law p) (total R cell V w) = nominal R cell p V w := by
  unfold total nominal
  rw [exch]
  exact Finset.sum_congr rfl fun m _ => mean_term hR cell p m (w m)

private theorem mean_selection (R : Set ℕ) (V : Finset ℕ) (n : ℕ) (x : ℝ) :
    (∑ l, mass x l * (selection R n l * f V R n)) = x * f V R n := by
  simp_rw [← mul_assoc, ← Finset.sum_mul, selection_mean]

theorem mean_G (R : Set ℕ) (cell : ℕ → ι) (p : ι → ℝ) (V : Finset ℕ) (n : ℕ) :
    expect (law p) (fun a => G R cell a V n) = marginal R cell p V n := by
  simp only [G_local]
  exact (expectation_eval p (cell (start n)) (fun l => selection R n l * f V R n)).trans
    (mean_selection R V n _)

theorem mean_pair (R : Set ℕ) (cell : ℕ → ι) (p : ι → ℝ) (V : Finset ℕ) (n m : ℕ)
    (hne : cell (start n) ≠ cell (start m)) :
    expect (law p) (fun a => G R cell a V n * G R cell a V m) =
      marginal R cell p V n * marginal R cell p V m := by
  simp only [G_local]
  refine (expectation_pair p hne (fun l => selection R n l * f V R n)
    (fun l => selection R m l * f V R m)).trans ?_
  rw [mean_selection, mean_selection]
  rfl

end

def LogBound (X : ℕ) (L : ℝ) : Prop := ∀ n ∈ I X, Real.log n ≤ L

private theorem log_mem {X n : ℕ} {L : ℝ} (h : LogBound X L) (hn : n ∈ I X) :
    0 ≤ Real.log n ∧ Real.log n ≤ L := by
  have hp : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le X |>.trans_lt (Finset.mem_Ioc.mp hn).1)
  exact ⟨Real.log_nonneg (by exact_mod_cast hp), h n hn⟩

private theorem prod_range {x y L : ℝ} (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L) :
    0 ≤ x * y ∧ x * y ≤ L ^ 2 := by
  rw [sq]
  exact ⟨mul_nonneg hx.1 hy.1, mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩

private theorem dist_range {x y L : ℝ} (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L) :
    |x - y| ≤ L := by
  rw [abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

theorem twinWeight_bound {X : ℕ} {L : ℝ} (h : LogBound X L) (m : ℕ) (hm : m ∈ I X) :
    |twinWeight (I X) m| ≤ L ^ 2 := by
  unfold twinWeight
  split_ifs with hi
  · have hprod := prod_range (log_mem h hm) (log_mem h hi)
    rw [abs_of_nonneg hprod.1]
    exact hprod.2
  · rw [abs_zero]
    exact sq_nonneg L

private theorem scaled_f (R : Set ℕ) {X n : ℕ} {L x : ℝ} (h : LogBound X L) (hn : n ∈ I X)
    (hx : 0 ≤ x ∧ x ≤ 1) : 0 ≤ x * f (I X) R n ∧ x * f (I X) R n ≤ L := by
  obtain ⟨hlo, hhi⟩ := log_mem h hn
  by_cases hr : n ∈ R
  · rw [f, if_pos ⟨hn, hr⟩]
    exact ⟨mul_nonneg hx.1 hlo, (mul_le_of_le_one_left hlo hx.2).trans hhi⟩
  · simpa [f, hr] using hlo.trans hhi

theorem G_bound (R : Set ℕ) (cell : ℕ → ι) (a : ι → Label) {X n : ℕ} {L : ℝ}
    (h : LogBound X L) (hn : n ∈ I X) :
    0 ≤ G R cell a (I X) n ∧ G R cell a (I X) n ≤ L := by
  rw [G_local]
  apply scaled_f R h hn
  unfold selection
  split_ifs <;> norm_num

private theorem marginal_bound (R : Set ℕ) (cell : ℕ → ι) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) {X n : ℕ} {L : ℝ}
    (h : LogBound X L) (hn : n ∈ I X) :
    0 ≤ marginal R cell p (I X) n ∧ marginal R cell p (I X) n ≤ L := by
  apply scaled_f R h hn
  exact ⟨(hp _).1, (hp _).2.trans (by norm_num)⟩

private theorem sum_sparse {V : Finset ℕ} {b : ℕ} {F : ℕ → ℝ} {M : ℝ}
    (P : ℕ → Prop) [DecidablePred P] (hc : (V.filter P).card ≤ b) (hM : 0 ≤ M)
    (hz : ∀ n ∈ V, ¬ P n → F n = 0) (hf : ∀ n ∈ V, |F n| ≤ M) :
    |∑ n ∈ V, F n| ≤ (b : ℝ) * M := by
  have he : (∑ n ∈ V.filter P, F n) = ∑ n ∈ V, F n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    exact fun n hn h => hz n hn fun h' => h (Finset.mem_filter.mpr ⟨hn, h'⟩)
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ V.filter P, M := Finset.sum_le_sum fun n hn => hf n (Finset.mem_filter.mp hn).1
    _ = ((V.filter P).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM

section
variable [DecidableEq ι]

def Thin (R : Set ℕ) (cell : ℕ → ι) (V : Finset ℕ) (b : ℕ) : Prop :=
  ∀ i, (V.filter (fun n => n ∈ R ∧ cell (start n) = i)).card ≤ b

def collisions (R : Set ℕ) (cell : ℕ → ι) (X t : ℕ) :=
  ((D X t).filter (fun n => n ∈ R ∧ t - n ∈ R ∧ cell (start n) = cell (start (t - n)))).card

theorem bounded_total {R : Set ℕ} {cell : ℕ → ι} {V : Finset ℕ} {b : ℕ} {L : ℝ}
    (hthin : Thin R cell V b) (w : ℕ → ℝ) (hw : ∀ m ∈ V, |w m| ≤ L ^ 2) :
    Bounded (total R cell V w) (2 * (b : ℝ) * L ^ 2) := by
  intro i x y hxy
  unfold total
  rw [← Finset.sum_sub_distrib, show 2 * (b : ℝ) * L ^ 2 = b * (2 * L ^ 2) by ring]
  refine sum_sparse _ (hthin i) (by positivity) ?_ ?_
  · intro m _ hout
    by_cases he : Eligible R m
    · have hne : cell m ≠ i := fun h => hout ⟨he.2.1, by rw [(start_pair he.1).1, h]⟩
      have hmem : m ∈ W R cell x ↔ m ∈ W R cell y := by
        simp only [W, active, Set.mem_ofPred_eq, assign, Function.comp_apply, hxy _ hne]
      by_cases hx : m ∈ W R cell x
      · simp [term, hx, hmem.mp hx]
      · simp [term, hx, mt hmem.mpr hx]
    · simp [term, W, active, he]
  · intro m hm
    have ht (a : ι → Label) : |term R cell a m (w m)| ≤ L ^ 2 := by
      unfold term
      split
      · exact hw m hm
      · rw [abs_zero]
        exact sq_nonneg L
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (ht x) (ht y))

private theorem change_left {R : Set ℕ} {cell : ℕ → ι} {X b : ℕ} {L : ℝ}
    (hthin : Thin R cell (I X) b) (hlog : LogBound X L) (t : ℕ) (i : ι) (x y z : ι → Label)
    (hxy : ∀ k, k ≠ i → x k = y k) :
    |conv X (GX R cell x X) (GX R cell z X) t - conv X (GX R cell y X) (GX R cell z X) t| ≤
      (b : ℝ) * L ^ 2 := by
  simp only [conv, GX, Int.toNat_natCast]
  rw [← Finset.sum_sub_distrib]
  have hc : ((D X t).filter (fun n => n ∈ R ∧ cell (start n) = i)).card ≤ b := by
    refine (Finset.card_le_card ?_).trans (hthin i)
    intro n hn
    obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hp⟩
  refine sum_sparse _ hc (sq_nonneg _) ?_ ?_
  · intro n _ hout
    by_cases hr : n ∈ R
    · have hne : cell (start n) ≠ i := fun h => hout ⟨hr, h⟩
      simp only [G_local, hxy _ hne, sub_self]
    · simp [G_local, f, hr]
  · intro n hn
    obtain ⟨hl, hr⟩ := Finset.mem_filter.mp hn
    have hz := G_bound R cell z hlog hr
    exact dist_range (prod_range (G_bound R cell x hlog hl) hz)
      (prod_range (G_bound R cell y hlog hl) hz)

theorem bounded_conv {R : Set ℕ} {cell : ℕ → ι} {X b : ℕ} {L : ℝ}
    (hthin : Thin R cell (I X) b) (hlog : LogBound X L) (t : ℕ) :
    Bounded (fun a => conv X (GX R cell a X) (GX R cell a X) t) (4 * (b : ℝ) * L ^ 2) := by
  intro i x y hxy
  have hx := change_left hthin hlog t i x y x hxy
  have hy := change_left hthin hlog t i x y y hxy
  rw [conv_comm X (GX R cell x X) (GX R cell y X)] at hy
  refine (abs_sub_le _ (conv X (GX R cell y X) (GX R cell x X) t) _).trans ?_
  exact (add_le_add hx hy).trans (by nlinarith only [show 0 ≤ (b : ℝ) * L ^ 2 by positivity])

variable [Fintype ι]

theorem pair_error (R : Set ℕ) (cell : ℕ → ι) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) {X n m : ℕ} {L : ℝ} (hlog : LogBound X L)
    (hn : n ∈ I X) (hm : m ∈ I X) :
    |expect (law p) (fun a => G R cell a (I X) n * G R cell a (I X) m) -
      marginal R cell p (I X) n * marginal R cell p (I X) m| ≤ L ^ 2 := by
  have hprod (a : ι → Label) := prod_range (G_bound R cell a hlog hn) (G_bound R cell a hlog hm)
  refine dist_range ?_ (prod_range (marginal_bound R cell hp hlog hn) (marginal_bound R cell hp hlog hm))
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (weight_nonneg hp a) (hprod a).1
  · calc
      _ ≤ ∑ a, weight p a * L ^ 2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hprod a).2 (weight_nonneg hp a)
      _ = L ^ 2 := by rw [← Finset.sum_mul, weight_sum, one_mul]

theorem mean_conv_error (R : Set ℕ) (cell : ℕ → ι) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) {X : ℕ} {L : ℝ} (hlog : LogBound X L) (t : ℕ) :
    |expect (law p) (fun a => conv X (GX R cell a X) (GX R cell a X) t) -
      conv X (MX R cell p X) (MX R cell p X) t| ≤ (collisions R cell X t : ℝ) * L ^ 2 := by
  simp only [conv, GX, MX, Int.toNat_natCast]
  rw [exch, ← Finset.sum_sub_distrib]
  refine sum_sparse (fun n => n ∈ R ∧ t - n ∈ R ∧ cell (start n) = cell (start (t - n)))
    (le_refl _) (sq_nonneg _) ?_ ?_
  · intro n _ hout
    by_cases hn : n ∈ R
    · by_cases hm : t - n ∈ R
      · rw [mean_pair R cell p _ n (t - n) (fun h => hout ⟨hn, hm, h⟩), sub_self]
      · simp [G_local, marginal, f, hm, expect]
    · simp [G_local, marginal, f, hn, expect]
  · intro n hn
    obtain ⟨hl, hr⟩ := Finset.mem_filter.mp hn
    exact pair_error R cell hp hlog hl hr

set_option maxHeartbeats 600000 in
theorem simultaneous {H J : Type*} [Fintype H] [Fintype J]
    {R : Set ℕ} (hR : Mask R) (cell : ℕ → ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2)
    (V : H → Finset ℕ) (w : H → ℕ → ℝ) (X t : J → ℕ)
    {b : ℕ} {L U : ℝ} (hb : 0 < b) (hL : 1 ≤ L) (hU : 0 < U)
    (hv : ∀ u, Thin R cell (V u) b) (hw : ∀ u m, m ∈ V u → |w u m| ≤ L ^ 2)
    (hi : ∀ j, Thin R cell (I (X j)) b) (hl : ∀ j, LogBound (X j) L)
    (hsmall : 2 * (Fintype.card (H ⊕ H ⊕ J) : ℝ) *
      Real.exp (-U ^ 2 / (2 * (Fintype.card ι : ℝ) * (4 * (b : ℝ) * L ^ 2) ^ 2)) < 1) :
    ∃ a : ι → Label,
      (∀ u, |(((V u).filter (fun m => m ∈ W R cell a)).card : ℝ) -
        nominal R cell p (V u) (fun _ => 1)| ≤ U) ∧
      (∀ u, |total R cell (V u) (w u) a - nominal R cell p (V u) (w u)| ≤ U) ∧
      (∀ j, |conv (X j) (GX R cell a (X j)) (GX R cell a (X j)) (t j) -
        conv (X j) (MX R cell p (X j)) (MX R cell p (X j)) (t j)| ≤
        U + (collisions R cell (X j) (t j) : ℝ) * L ^ 2) := by
  let F : H ⊕ H ⊕ J → (ι → Label) → ℝ := Sum.elim
    (fun u => total R cell (V u) (fun _ => 1))
    (Sum.elim (fun u => total R cell (V u) (w u))
      (fun j a => conv (X j) (GX R cell a (X j)) (GX R cell a (X j)) (t j)))
  have hwt (u : H) (v : ℕ → ℝ) (h : ∀ m ∈ V u, |v m| ≤ L ^ 2) :
      Bounded (total R cell (V u) v) (4 * (b : ℝ) * L ^ 2) := by
    intro i x y hxy
    refine (bounded_total (hv u) v h i x y hxy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg _)) (sq_nonneg _)
  have hF : ∀ j, Bounded (F j) (4 * (b : ℝ) * L ^ 2) := by
    rintro (u | (u | j))
    · exact hwt u (fun _ => 1) (fun _ _ => by rw [abs_one]; exact one_le_pow₀ hL)
    · exact hwt u (w u) (hw u)
    · exact bounded_conv (hi j) (hl j) (t j)
  have hpos : 0 < 4 * (b : ℝ) * L ^ 2 := by
    have : 0 < L := lt_of_lt_of_le zero_lt_one hL
    positivity
  obtain ⟨a, ha⟩ := R06LabelsTail.simultaneous (law p)
    (fun i => mass_nonneg (hp i).1 (hp i).2) (fun i => mass_sum (p i)) F hpos hU hF hsmall
  have hk (j : H ⊕ H ⊕ J) : |F j a - expect (law p) (F j)| ≤ U := ha j
  refine ⟨a, ?_, ?_, ?_⟩
  · intro u
    rw [← total_one, ← mean_total hR]
    exact hk (.inl u)
  · intro u
    rw [← mean_total hR]
    exact hk (.inr (.inl u))
  · intro j
    refine (abs_sub_le _ (expect (law p) (F (.inr (.inr j)))) _).trans ?_
    exact add_le_add (hk (.inr (.inr j))) (mean_conv_error R cell hp (hl j) (t j))

end

def Short (R : Set ℕ) (cell : ℕ → ι) (V : Finset ℕ) (b : ℕ) : Prop :=
  ∀ n ∈ V, ∀ m ∈ V, n ∈ R → m ∈ R → cell (start n) = cell (start m) → n < m + b

private theorem card_span {V : Finset ℕ} {b : ℕ} (h : ∀ n ∈ V, ∀ m ∈ V, n < m + b) :
    V.card ≤ b := by
  by_cases hv : V.Nonempty
  · have hs : V ⊆ Finset.Ico (V.min' hv) (V.min' hv + b) := by
      intro n hn
      exact Finset.mem_Ico.mpr ⟨V.min'_le _ hn, h n hn _ (V.min'_mem hv)⟩
    simpa using Finset.card_le_card hs
  · simp [Finset.not_nonempty_iff_eq_empty.mp hv]

theorem thin_of_short [DecidableEq ι] {R : Set ℕ} {cell : ℕ → ι} {V : Finset ℕ} {b : ℕ}
    (h : Short R cell V b) : Thin R cell V b := by
  intro i
  apply card_span
  intro n hn m hm
  obtain ⟨hn, hr, hi⟩ := Finset.mem_filter.mp hn
  obtain ⟨hm, hs, hj⟩ := Finset.mem_filter.mp hm
  exact h n hn m hm hr hs (hi.trans hj.symm)

theorem collisions_le [DecidableEq ι] {R : Set ℕ} {cell : ℕ → ι} {X b : ℕ}
    (h : Short R cell (I X) b) (t : ℕ) : collisions R cell X t ≤ b := by
  apply card_span
  intro n hn m hm
  obtain ⟨hd, hr, hs, hi⟩ := Finset.mem_filter.mp hn
  obtain ⟨he, hu, hv, hj⟩ := Finset.mem_filter.mp hm
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_filter.mp hd
  obtain ⟨hm₁, hm₂⟩ := Finset.mem_filter.mp he
  have h₁ := h n hn₁ (t - n) hn₂ hr hs hi
  have h₂ := h (t - m) hm₂ m hm₁ hv hu hj.symm
  have h₃ := (Finset.mem_Ioc.mp hn₂).1
  omega

def blocks (N k m : ℕ) : Fin (N / k + 1) :=
  ⟨min (m / k) (N / k), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem blocks_short (R : Set ℕ) {N k : ℕ} (hk : 0 < k) {V : Finset ℕ}
    (hv : ∀ n ∈ V, n ≤ N) : Short R (blocks N k) V (k + 2) := by
  have hs (n : ℕ) : start n ≤ n ∧ n ≤ start n + 2 := by
    unfold start
    split <;> omega
  have he (n : ℕ) (hn : n ∈ V) : (blocks N k (start n)).val = start n / k :=
    min_eq_left (Nat.div_le_div_right ((hs n).1.trans (hv n hn)))
  intro n hn m hm _ _ h
  have eq : start n / k = start m / k :=
    (he n hn).symm.trans ((congrArg Fin.val h).trans (he m hm))
  have h₁ := Nat.mod_add_div (start n) k
  rw [eq] at h₁
  have h₂ := Nat.mod_add_div (start m) k
  have h₃ := Nat.mod_lt (start n) hk
  have h₄ := hs n
  have h₅ := hs m
  omega

end

end R06Coarse

namespace R06Cells
noncomputable section

open Finset

def scale (k : ℕ) : ℕ := 2 ^ k

def idx (n : ℕ) : ℕ := Nat.log 2 (n - 1)

def block (k : ℕ) : Finset ℕ := Ioc (scale k) (2 * scale k)

def blocks (X : ℕ) : Finset ℕ := {Nat.log 2 X, Nat.log 2 X + 1}

theorem scale_pos (k : ℕ) : 0 < scale k := Nat.two_pow_pos k

theorem scale_succ (k : ℕ) : scale (k + 1) = 2 * scale k := by
  rw [scale, pow_succ, mul_comm, scale]

theorem mem_block_iff {k n : ℕ} : n ∈ block k ↔ 2 ≤ n ∧ idx n = k := by
  rw [block, mem_Ioc]
  have hp := scale_pos k
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨by omega, Nat.log_eq_of_pow_le_of_lt_pow (show scale k ≤ n - 1 by omega) ?_⟩
    change n - 1 < scale (k + 1)
    rw [scale_succ]
    omega
  · rintro ⟨hn, rfl⟩
    have h₁ : scale (idx n) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    have h₂ : n - 1 < scale (idx n + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
    rw [scale_succ] at h₂
    omega

theorem mem_own_block {n : ℕ} (hn : 2 ≤ n) : n ∈ block (idx n) :=
  mem_block_iff.mpr ⟨hn, rfl⟩

theorem blocks_card (X : ℕ) : (blocks X).card = 2 := by
  simp [blocks]

theorem scale_bounds {X k : ℕ} (hX : 0 < X) (hk : k ∈ blocks X) :
    1 ≤ scale k ∧ X ≤ 2 * scale k ∧ scale k ≤ 2 * X := by
  have hl : scale (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 hX.ne'
  have hu : X < scale (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
  rw [scale_succ] at hu
  have hp := scale_pos (Nat.log 2 X)
  simp only [blocks, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · omega
  · rw [scale_succ]
    omega

theorem idx_mem_blocks {X n : ℕ} (hX : 0 < X) (hn : n ∈ Ioc X (2 * X)) :
    idx n ∈ blocks X := by
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hn
  have hx : X ≤ n - 1 := by omega
  have hl : Nat.log 2 X ≤ idx n := Nat.log_monotone hx
  have hu : X < scale (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hb : idx n < Nat.log 2 X + 1 + 1 := by
    apply Nat.log_lt_of_lt_pow (hX.trans_le hx).ne'
    change n - 1 < scale (Nat.log 2 X + 1 + 1)
    rw [scale_succ]
    omega
  simp only [blocks, mem_insert, mem_singleton]
  omega

theorem window_blocks_subset {X : ℕ} (hX : 0 < X) :
    (Ioc X (2 * X)).image idx ⊆ blocks X := by
  intro k hk
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
  exact idx_mem_blocks hX hn

theorem window_blocks_card {X : ℕ} (hX : 0 < X) :
    ((Ioc X (2 * X)).image idx).card ≤ 2 :=
  (card_le_card (window_blocks_subset hX)).trans (blocks_card X).le

def cell (N d n : ℕ) : ℕ := (n - N - 1) / d

def cells (N d : ℕ) : Finset ℕ := range ((N - 1) / d + 1)

def left (N d i : ℕ) : ℕ := N + i * d

def right (N d i : ℕ) : ℕ := min (2 * N) (left N d i + d)

def piece (N d i : ℕ) : Finset ℕ := Ioc (left N d i) (right N d i)

theorem cell_mem {N n : ℕ} (d : ℕ) (hn : n ∈ Ioc N (2 * N)) :
    cell N d n ∈ cells N d := by
  have h := (mem_Ioc.mp hn).2
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n - N - 1 ≤ N - 1)))

theorem mem_piece_iff {N d i n : ℕ} (hd : 0 < d) :
    n ∈ piece N d i ↔ n ∈ Ioc N (2 * N) ∧ cell N d n = i := by
  simp only [piece, right, left, mem_Ioc, le_min_iff, cell]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨by omega, h₂⟩, Nat.div_eq_of_lt_le (by omega) ?_⟩
    rw [Nat.add_mul, one_mul]
    omega
  · rintro ⟨⟨h₁, h₂⟩, rfl⟩
    have hl := Nat.div_mul_le_self (n - N - 1) d
    have hu := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n - N - 1) / d))
    rw [Nat.succ_mul] at hu
    omega

theorem piece_nonempty {N d i : ℕ} (hN : 0 < N) (hd : 0 < d) (hi : i ∈ cells N d) :
    (piece N d i).Nonempty := by
  have h : i ≤ (N - 1) / d := Nat.le_of_lt_succ (mem_range.mp hi)
  have hm := (Nat.le_div_iff_mul_le hd).mp h
  refine ⟨left N d i + 1, ?_⟩
  simp only [piece, right, left, mem_Ioc, le_min_iff]
  omega

theorem piece_disjoint {N d i j : ℕ} (hd : 0 < d) (h : i ≠ j) :
    Disjoint (piece N d i) (piece N d j) := by
  apply disjoint_left.mpr
  intro n hn hn'
  exact h (((mem_piece_iff hd).mp hn).2.symm.trans ((mem_piece_iff hd).mp hn').2)

theorem pieces_cover (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (cells N d).biUnion (piece N d) = Ioc N (2 * N) := by
  ext n
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ((mem_piece_iff hd).mp hi).1
  · intro hn
    exact ⟨_, cell_mem d hn, (mem_piece_iff hd).mpr ⟨hn, rfl⟩⟩

theorem piece_card_le (N d i : ℕ) : (piece N d i).card ≤ d := by
  rw [piece, Nat.card_Ioc, right]
  omega

theorem piece_dist {N d i n m : ℕ} (hn : n ∈ piece N d i) (hm : m ∈ piece N d i) :
    n < m + d ∧ m < n + d := by
  simp only [piece, right, mem_Ioc, le_min_iff] at hn hm
  omega

def width (N : ℕ) (a : ℝ) : ℕ := max 1 ⌊(N : ℝ) ^ a⌋₊

def coarse (N : ℕ) : ℕ := width N (99 / 100)

def fine (N : ℕ) : ℕ := width N (97 / 100)

theorem width_pos (N : ℕ) (a : ℝ) : 0 < width N a :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem coarse_pos (N : ℕ) : 0 < coarse N := width_pos N _

theorem fine_pos (N : ℕ) : 0 < fine N := width_pos N _

theorem width_eq_floor {N : ℕ} {a : ℝ} (hN : 0 < N) (ha : 0 ≤ a) :
    width N a = ⌊(N : ℝ) ^ a⌋₊ := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact max_eq_right (Nat.le_floor (by simpa using Real.one_le_rpow h ha))

theorem width_le {N : ℕ} {a : ℝ} (hN : 0 < N) (ha : 0 ≤ a) :
    (width N a : ℝ) ≤ (N : ℝ) ^ a := by
  rw [width_eq_floor hN ha]
  exact Nat.floor_le (by positivity)

theorem rpow_le_twice_width (N : ℕ) (a : ℝ) : (N : ℝ) ^ a ≤ 2 * width N a := by
  have h₁ : (⌊(N : ℝ) ^ a⌋₊ : ℝ) ≤ width N a := Nat.cast_le.mpr (le_max_right _ _)
  have h₂ : (1 : ℝ) ≤ width N a := by exact_mod_cast width_pos N a
  linarith [Nat.lt_floor_add_one ((N : ℝ) ^ a)]

theorem width_mono {N M : ℕ} {a : ℝ} (h : N ≤ M) (ha : 0 ≤ a) : width N a ≤ width M a :=
  max_le_max le_rfl (Nat.floor_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) ha))

theorem coarse_le {N : ℕ} (hN : 0 < N) : (coarse N : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) :=
  width_le hN (by norm_num)

theorem fine_le {N : ℕ} (hN : 0 < N) : (fine N : ℝ) ≤ (N : ℝ) ^ (97 / 100 : ℝ) :=
  width_le hN (by norm_num)

theorem fine_le_coarse {N : ℕ} (hN : 0 < N) : fine N ≤ coarse N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact max_le_max le_rfl (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h (by norm_num)))

theorem cells_card {N : ℕ} {a b : ℝ} (hN : 0 < N) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((cells N (width N a)).card : ℝ) ≤ 3 * (N : ℝ) ^ b := by
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₂ := Real.one_le_rpow h₁ hb
  let d := width N a
  have hd : (0 : ℝ) < d := by exact_mod_cast width_pos N a
  have hdiv : (((N - 1) / d : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ b := by
    apply le_of_mul_le_mul_right _ hd
    calc
      _ ≤ (N : ℝ) := by exact_mod_cast (Nat.div_mul_le_self (N - 1) d).trans (Nat.sub_le N 1)
      _ = (N : ℝ) ^ a * (N : ℝ) ^ b := by
        rw [← Real.rpow_add (by positivity), hab, Real.rpow_one]
      _ ≤ (2 * (d : ℝ)) * (N : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right (rpow_le_twice_width N a) (by positivity)
      _ = _ := by ring
  change ((cells N d).card : ℝ) ≤ _
  rw [cells, card_range, Nat.cast_add, Nat.cast_one]
  linarith

theorem coarse_cells_card {N : ℕ} (hN : 0 < N) :
    ((cells N (coarse N)).card : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 100 : ℝ) :=
  cells_card (a := 99 / 100) hN (by norm_num) (by norm_num)

theorem fine_cells_card {N : ℕ} (hN : 0 < N) :
    ((cells N (fine N)).card : ℝ) ≤ 3 * (N : ℝ) ^ (3 / 100 : ℝ) :=
  cells_card (a := 97 / 100) hN (by norm_num) (by norm_num)

theorem rpow_double_le {X : ℕ} {a : ℝ} (ha : a ≤ 1) :
    ((2 * X : ℕ) : ℝ) ^ a ≤ 2 * (X : ℝ) ^ a := by
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha

theorem blocks_biUnion_card {α : Type*} [DecidableEq α] {X : ℕ} (hX : 0 < X)
    {a C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hC : 0 ≤ C) (f : ℕ → Finset α)
    (hf : ∀ k ∈ blocks X, ((f k).card : ℝ) ≤ C * (scale k : ℝ) ^ a) :
    (((blocks X).biUnion f).card : ℝ) ≤ 4 * C * (X : ℝ) ^ a := by
  have hu (k : ℕ) (hk : k ∈ blocks X) : ((f k).card : ℝ) ≤ C * (2 * (X : ℝ) ^ a) := by
    apply (hf k hk).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (scale_bounds hX hk).2.2) ha).trans
      (rpow_double_le ha')
  calc
    _ ≤ ((∑ k ∈ blocks X, (f k).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ k ∈ blocks X, ((f k).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _k ∈ blocks X, C * (2 * (X : ℝ) ^ a) := sum_le_sum hu
    _ = _ := by rw [sum_const, blocks_card, nsmul_eq_mul]; push_cast; ring

def key (w : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  (idx n, cell (scale (idx n)) (w (scale (idx n))) n)

def coarseKey : ℕ → ℕ × ℕ := key coarse

def fineKey : ℕ → ℕ × ℕ := key fine

def windowKeys (w : ℕ → ℕ) (X : ℕ) : Finset (ℕ × ℕ) :=
  (blocks X).biUnion fun k => (cells (scale k) (w (scale k))).image (Prod.mk k)

theorem key_mem (w : ℕ → ℕ) {X n : ℕ} (hX : 0 < X) (hn : n ∈ Ioc X (2 * X)) :
    key w n ∈ windowKeys w X := by
  have hn' := (mem_Ioc.mp hn).1
  have hb := mem_own_block (n := n) (by omega)
  exact mem_biUnion.mpr ⟨_, idx_mem_blocks hX hn, mem_image_of_mem _ (cell_mem _ hb)⟩

theorem coarse_keys_card {X : ℕ} (hX : 0 < X) :
    ((windowKeys coarse X).card : ℝ) ≤ 12 * (X : ℝ) ^ (1 / 100 : ℝ) := by
  rw [show (12 : ℝ) = 4 * 3 by norm_num]
  apply blocks_biUnion_card hX (by norm_num) (by norm_num) (by norm_num)
  intro k _
  exact (Nat.cast_le.mpr card_image_le).trans (coarse_cells_card (scale_pos k))

theorem fine_keys_card {X : ℕ} (hX : 0 < X) :
    ((windowKeys fine X).card : ℝ) ≤ 12 * (X : ℝ) ^ (3 / 100 : ℝ) := by
  rw [show (12 : ℝ) = 4 * 3 by norm_num]
  apply blocks_biUnion_card hX (by norm_num) (by norm_num) (by norm_num)
  intro k _
  exact (Nat.cast_le.mpr card_image_le).trans (fine_cells_card (scale_pos k))

theorem mem_key_piece_iff {w : ℕ → ℕ} (hw : ∀ N, 0 < w N) {k i n : ℕ} :
    n ∈ piece (scale k) (w (scale k)) i ↔ 2 ≤ n ∧ key w n = (k, i) := by
  rw [mem_piece_iff (hw _), show Ioc (scale k) (2 * scale k) = block k from rfl, mem_block_iff]
  simp only [key, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hn, rfl⟩, hi⟩
    exact ⟨hn, rfl, hi⟩
  · rintro ⟨hn, rfl, hi⟩
    exact ⟨⟨hn, rfl⟩, hi⟩

theorem key_dist {w : ℕ → ℕ} (hw : ∀ N, 0 < w N) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : key w n = key w m) :
    n < m + w (scale (idx n)) ∧ m < n + w (scale (idx n)) := by
  apply piece_dist (i := (key w n).2) (N := scale (idx n))
  · exact (mem_key_piece_iff hw).mpr ⟨hn, rfl⟩
  · exact (mem_key_piece_iff hw).mpr ⟨hm, h.symm⟩

def ends (N d h : ℕ) : Finset ℕ :=
  (cells N d).biUnion fun i => Ioc (right N d i - h) (right N d i)

theorem ends_card (N d h : ℕ) : (ends N d h).card ≤ (cells N d).card * h := by
  apply card_biUnion_le_card_mul
  intro i _
  rw [Nat.card_Ioc]
  omega

theorem mem_ends_of_key_ne {w : ℕ → ℕ} (hw : ∀ N, 0 < w N) {n h : ℕ}
    (hn : 2 ≤ n) (hne : key w n ≠ key w (n + h)) :
    n ∈ ends (scale (idx n)) (w (scale (idx n))) h := by
  let N := scale (idx n)
  let i := cell N (w N) n
  have hi : i ∈ cells N (w N) := cell_mem _ (mem_own_block hn)
  have hp : n ∈ piece N (w N) i := (mem_key_piece_iff hw).mpr ⟨hn, rfl⟩
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hp
  have hu : right N (w N) i < n + h := by
    by_contra! hh
    have hm : n + h ∈ piece N (w N) i := mem_Ioc.mpr ⟨by omega, hh⟩
    exact hne ((mem_key_piece_iff hw).mp hm).2.symm
  have hl' : right N (w N) i - h < n := by omega
  exact mem_biUnion.mpr ⟨i, hi, mem_Ioc.mpr ⟨hl', hr⟩⟩

theorem crossing_card {X : ℕ} (hX : 0 < X) :
    (((Ioc X (2 * X)).filter fun n => coarseKey n ≠ coarseKey (n + 2)).card : ℝ) ≤
      24 * (X : ℝ) ^ (1 / 100 : ℝ) := by
  let f := fun k => ends (scale k) (coarse (scale k)) 2
  have hs : ((Ioc X (2 * X)).filter fun n => coarseKey n ≠ coarseKey (n + 2)) ⊆
      (blocks X).biUnion f := by
    intro n hn
    obtain ⟨hn, hne⟩ := mem_filter.mp hn
    have h₁ := (mem_Ioc.mp hn).1
    exact mem_biUnion.mpr ⟨_, idx_mem_blocks hX hn, mem_ends_of_key_ne coarse_pos (by omega) hne⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [show (24 : ℝ) = 4 * 6 by norm_num]
  apply blocks_biUnion_card hX (by norm_num) (by norm_num) (by norm_num)
  intro k _
  apply (Nat.cast_le.mpr (ends_card _ _ _)).trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [coarse_cells_card (scale_pos k)]

theorem reflection_dist {X n t : ℕ} (hX : 2 ≤ X) (hn : n ∈ Ioc X (2 * X))
    (ht : 2 * X < t) (he : coarseKey n = coarseKey (t - n)) :
    |2 * (n : ℤ) - t| < (coarse (scale (idx n)) : ℤ) := by
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hn
  have hi : idx n = idx (t - n) := congrArg Prod.fst he
  have h₃ : 1 ≤ idx n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega)
  have h₄ : idx (t - n) ≤ t - n - 1 := Nat.log_le_self _ _
  have hd := key_dist coarse_pos (n := n) (m := t - n) (by omega) (by omega) he
  rw [abs_lt]
  omega

theorem reflection_card {X t : ℕ} (hX : 2 ≤ X) (ht : 2 * X < t) :
    (((Ioc X (2 * X)).filter fun n => coarseKey n = coarseKey (t - n)).card : ℝ) ≤
      2 * (X : ℝ) ^ (99 / 100 : ℝ) := by
  let d := coarse (2 * X)
  have hs : ((Ioc X (2 * X)).filter fun n => coarseKey n = coarseKey (t - n)) ⊆
      Ioc ((t - d) / 2) ((t + d) / 2) := by
    intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    have hp : 0 < X := by omega
    have hl := (mem_Ioc.mp hn).1
    have hi := (scale_bounds hp (idx_mem_blocks hp hn)).2.2
    have hw : coarse (scale (idx n)) ≤ d := width_mono hi (by norm_num)
    have hd := abs_lt.mp (reflection_dist hX hn ht he)
    rw [mem_Ioc]
    omega
  have hc : (Ioc ((t - d) / 2) ((t + d) / 2)).card ≤ d := by
    rw [Nat.card_Ioc]
    omega
  exact (Nat.cast_le.mpr ((card_le_card hs).trans hc)).trans
    ((coarse_le (by omega : 0 < 2 * X)).trans (rpow_double_le (by norm_num)))

def boundaries (N d : ℕ) : Finset ℕ := insert N ((cells N d).image (right N d))

theorem left_mem_boundaries {N d i : ℕ} (hd : 0 < d) (hi : i ∈ cells N d) :
    left N d i ∈ boundaries N d := by
  cases i with
  | zero => simp [left, boundaries]
  | succ i =>
    have hl : i + 1 ≤ (N - 1) / d := Nat.le_of_lt_succ (mem_range.mp hi)
    have hm := (Nat.le_div_iff_mul_le hd).mp hl
    rw [Nat.add_mul, one_mul] at hm
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    simp only [right, left, Nat.succ_mul]
    omega

theorem right_mem_boundaries {N d i : ℕ} (hi : i ∈ cells N d) :
    right N d i ∈ boundaries N d := mem_insert_of_mem (mem_image_of_mem _ hi)

def near (N d r : ℕ) (s : ℤ) : Finset ℕ :=
  (boundaries N d).biUnion fun b => Icc ((b : ℤ) + s - r).toNat ((b : ℤ) + s + r).toNat

theorem mem_near {N d r n b : ℕ} {s : ℤ} (hb : b ∈ boundaries N d)
    (hn : |(n : ℤ) - (b + s)| ≤ r) : n ∈ near N d r s := by
  rw [abs_le] at hn
  exact mem_biUnion.mpr ⟨b, hb, mem_Icc.mpr (by omega)⟩

theorem near_card (N d r : ℕ) (s : ℤ) :
    (near N d r s).card ≤ ((cells N d).card + 1) * (2 * r + 1) := by
  have hb : (boundaries N d).card ≤ (cells N d).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  apply le_trans _ (Nat.mul_le_mul_right (2 * r + 1) hb)
  apply card_biUnion_le_card_mul
  intro b _
  rw [Nat.card_Icc]
  omega

theorem shifted_card {N : ℕ} (hN : 0 < N) (s : ℤ) :
    ((near N (coarse N) (fine N) s).card : ℝ) ≤ 12 * (N : ℝ) ^ (98 / 100 : ℝ) := by
  have hc := coarse_cells_card hN
  have hf := fine_le hN
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₂ := Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have h₃ := Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 97 / 100)
  apply (Nat.cast_le.mpr (near_card _ _ _ _)).trans
  push_cast
  calc
    _ ≤ (4 * (N : ℝ) ^ (1 / 100 : ℝ)) * (3 * (N : ℝ) ^ (97 / 100 : ℝ)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by
      rw [show (98 / 100 : ℝ) = 1 / 100 + 97 / 100 by norm_num, Real.rpow_add (by positivity)]
      ring

theorem window_shifted_card {X : ℕ} (hX : 0 < X) (s : ℤ) :
    (((blocks X).biUnion fun k => near (scale k) (coarse (scale k)) (fine (scale k)) s).card : ℝ)
      ≤ 48 * (X : ℝ) ^ (98 / 100 : ℝ) := by
  rw [show (48 : ℝ) = 4 * 12 by norm_num]
  apply blocks_biUnion_card hX (by norm_num) (by norm_num) (by norm_num)
  intro k _
  exact shifted_card (scale_pos k) s

end
end R06Cells

namespace R06Model
open Filter Finset Real R06Cells Ref06Edges
open TwinR06Terminal (I J Kernel conv S target)
open scoped Classical
noncomputable section

def mask : Set ℕ := {n | 3 < n ∧ n.Coprime 6 ∧
    coarseKey (start n) = coarseKey n ∧ coarseKey (start n + 2) = coarseKey n ∧
    n.Coprime (R06Rough.prim (scale (idx n)))}

def localMask (k : ℕ) : Set ℕ := {n | n ∈ mask ∧ n ∈ block k}

abbrev Box (k : ℕ) := ↥(cells (scale k) (coarse (scale k)))
abbrev Labels (k : ℕ) := Box k → Label
abbrev Family := (k : ℕ) → Labels k

def box (k n : ℕ) : Box k :=
  if h : n ∈ block k then ⟨_, cell_mem _ h⟩ else ⟨0, by simp [cells]⟩

def prob (k : ℕ) (i : Box k) : ℝ :=
  min (1 / 2) (max 0 ((R06Density.V (R06Rough.sieve (scale k)))⁻¹ /
    log (right (scale k) (coarse (scale k)) i.val)))

def tag (a : Family) (n : ℕ) := a (idx n) (box (idx n) n)
def activeSet (a : Family) := active mask (tag a)
def bgSet (a : Family) := background mask (tag a)
def G (a : Family) (X : ℕ) : Kernel := fun z => g (I X) (activeSet a) (bgSet a) z.toNat
def P (n : ℕ) := prob (idx n) (box (idx n) n)
def Mu (X : ℕ) : Kernel := fun z => P (start z.toNat) * f (I X) mask z.toNat
def U (X : ℕ) : Kernel := fun z => R06Rough.weight (scale (idx z.toNat)) z.toNat

def GW (k : ℕ) (a : Labels k) := R06Coarse.GX (localMask k) (box k) a
def MW (k : ℕ) := R06Coarse.MX (localMask k) (box k) (prob k)
def W (a : Family) (k : ℕ) : Finset ℕ := (block k).filter (fun m => m ∈ activeSet a)
def total (a : Family) (X : ℕ) := ∑ m ∈ (I X).filter (fun m => m ∈ activeSet a),
  R06Coarse.twinWeight (I X) m
def nominal (X : ℕ) := ∑ m ∈ (I X).filter (fun m => m + 2 ∈ I X),
  2 * Mu X m * Mu X (m + 2 : ℕ)
def ideal (X : ℕ) := ∑ m ∈ (I X).filter (fun m => m + 2 ∈ I X),
  2 * U X m * U X (m + 2 : ℕ)

def Near (k X : ℕ) : Prop := 2 ≤ X ∧ X ≤ 2 * scale k ∧ scale k ≤ 2 * X

def Row (a : Family) (k X t : ℕ) (m : ↥(W a k)) : ℝ :=
  R06Edits.logSite (I X) 0 m.val * G a X (t - m.val : ℕ)

def Approx (a : Family) (k : ℕ) : Prop :=
  ∃ E : Submodule ℝ (EuclideanSpace ℝ ↥(W a k)),
    (Module.finrank ℝ E : ℝ) ≤ (scale k : ℝ) ^ (0.08 : ℝ) / 8 ∧
    ∀ X t : ℕ, Near k X → t ∈ J X →
      ∃ e : ↥(W a k) → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ↥(W a k)) ∈ E ∧
        (∑ i, (Row a k X t i - e i) ^ 2) ≤ (scale k : ℝ) / (log (scale k)) ^ 4

def GoodLabels (a : Family) : Prop :=
  ∀ᶠ X : ℕ in atTop, |total a X - nominal X| ≤ (X : ℝ) ^ (0.999 : ℝ) ∧
    ∀ t ∈ J X, |conv X (G a X) (G a X) t - conv X (Mu X) (Mu X) t| ≤ (X : ℝ) ^ (0.999 : ℝ)

def MeanClose : Prop := ∀ C : ℝ, 0 < C → ∀ᶠ X : ℕ in atTop,
    |nominal X - ideal X| ≤ (X : ℝ) / log X ^ C ∧
    ∀ t ∈ J X, |conv X (Mu X) (Mu X) t - conv X (U X) (U X) t| ≤ (X : ℝ) / log X ^ C

def IdealClose : Prop := ∀ C : ℝ, 0 < C → ∀ᶠ X : ℕ in atTop,
    |ideal X - 2 * S * X| ≤ (X : ℝ) / log X ^ C ∧
    ∀ t ∈ J X, |conv X (U X) (U X) t - target X t| ≤ (X : ℝ) / log X ^ C

def Base (a : Family) : Prop := ∀ C : ℝ, 0 < C → ∀ᶠ X : ℕ in atTop,
    |total a X - 2 * S * X| ≤ (X : ℝ) / log X ^ C ∧
    ∀ t ∈ J X, |conv X (G a X) (G a X) t - target X t| ≤ (X : ℝ) / log X ^ C

abbrev Signs (a : Family) (k : ℕ) := ↥(W a k) → ℝ
abbrev Signing (a : Family) := (k : ℕ) → Signs a k

def sig {a : Family} (s : Signing a) (m : ℕ) := R06Edits.liftSign (s (idx m)) m
def dX {a : Family} (s : Signing a) (j X : ℕ) := R06Coarse.signedX (activeSet a) (sig s) X j
def part {a : Family} {k : ℕ} (s : Signs a k) (j X : ℕ) :=
  R06Coarse.signedX (W a k) (R06Edits.liftSign s) X j

def Unit {a : Family} {k : ℕ} (s : Signs a k) := ∀ i, |s i| = 1
def Valid (j : ℕ) := j = 0 ∨ j = 2

def Step (a : Family) (k : ℕ) (s : Signs a k) (p : Signs a (k-1)) (H : ℝ) : Prop :=
  R06Edited.LogBlock (W a k) s (H * (scale k : ℝ)^2) ∧
  (∀ X, Near k X →
    |∑ i : ↥(W a k), s i * (if i.val ∈ I X then R06Coarse.twinWeight (I X) i.val else 0)| ≤
      (scale k : ℝ) ^ (0.8 : ℝ)) ∧
  ∀ X t, Near k X → t ∈ J X →
    |conv X (G a X) (part s 0 X) t| ≤ 3 * sqrt (scale k) ∧
    |conv X (G a X) (part s 2 X) t| ≤ (scale k : ℝ) ^ (0.8 : ℝ) ∧
    ∀ j r, Valid j → Valid r →
      |conv X (part s j X) (part s r X) t| ≤ (scale k : ℝ) ^ (0.8 : ℝ) ∧
      |conv X (part s j X) (part p r X) t| ≤ (scale k : ℝ) ^ (0.8 : ℝ)

def Steps (a : Family) (s : Signing a) (H : ℝ) : Prop :=
    (∀ k, Unit (s k)) ∧ ∀ᶠ k : ℕ in atTop, Step a k (s k) (s (k-1)) H

def Sparse (a : Family) (C : ℝ) : Prop := ∀ᶠ k : ℕ in atTop,
    ((W a k).card : ℝ) ≤ C * scale k / (log (scale k)) ^ 2

end
end R06Model
