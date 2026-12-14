import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsKernel

/- Average translating steps a and offsets b. Fourier completion in b accommodates
the clipped ends, and the fibres of the dilation are bounded by the divisor
function. Integer scale choices include the extreme short ranges. -/

open Finset
noncomputable section
namespace KmsFkm.Shift

variable {q : ℕ} [Fact q.Prime]

def cut (a B t : ℕ) : ℕ := min B (if t = 0 then 0 else (t - 1) / a + 1)

lemma cut_le (a B t : ℕ) : cut a B t ≤ B := min_le_left _ _

lemma lt_cut {a : ℕ} (ha : 1 ≤ a) (B t b : ℕ) :
    b < cut a B t ↔ b < B ∧ a * b < t := by
  rw [cut, lt_min_iff]
  by_cases ht : t = 0
  · simp [ht]
  rw [ite_eq_right ht, Nat.lt_succ_iff, Nat.le_div_iff_mul_le ha, mul_comm b]
  omega

def window (N a B t : ℕ) := Ico (cut a B (N - t)) (cut a B (2 * N - t))

lemma window_eq {a : ℕ} (ha : 1 ≤ a) (B N t : ℕ) :
    window N a B t = (range B).filter (fun b => N ≤ t + a * b ∧ t + a * b < 2 * N) := by
  ext b
  rw [window, mem_Ico, ← not_lt, lt_cut ha, lt_cut ha, mem_filter, mem_range]
  omega

def origin (q N n₀ : ℕ) (c : ZMod q) (m t : ℕ) : ZMod q :=
  c * m * ((n₀ : ZMod q) + t - N)

def segment (k q N n₀ B : ℕ) (c : ZMod q) (m a t : ℕ) : ℂ :=
  ∑ b ∈ window N a B t,
    traceKl k q (origin q N n₀ c m t + c * ((a * m : ℕ) : ZMod q) * b)

lemma shift_one (k N n₀ : ℕ) (hn : 1 ≤ n₀) (c : ZMod q) (m a b : ℕ)
    (hab : a * b ≤ N) :
    (∑ t ∈ range (2 * N), if N ≤ t + a * b ∧ t + a * b < 2 * N then
      traceKl k q (origin q N n₀ c m t + c * ((a * m : ℕ) : ZMod q) * b) else 0) =
      row k q (Icc n₀ (n₀ + N - 1)) (c * m) := by
  rw [← sum_filter, row]
  refine sum_bij' (fun t _ => n₀ + (t + a * b - N)) (fun n _ => n - n₀ + N - a * b)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨_,h1,h2⟩ := mem_filter.mp ht
    rw [mem_Icc]
    omega
  · intro n h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    rw [mem_filter, mem_range]
    omega
  · intro t h
    obtain ⟨_,h1,h2⟩ := mem_filter.mp h
    omega
  · intro n h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    omega
  · intro t h
    have h1 := (mem_filter.mp h).2.1
    rw [origin, Nat.cast_add, Nat.cast_sub h1]
    push_cast
    congr 1
    ring

lemma shift_identity (k N n₀ B : ℕ) (hn : 1 ≤ n₀) (c : ZMod q) (m a : ℕ)
    (ha : 1 ≤ a) (hab : a * B ≤ N) :
    (∑ t ∈ range (2 * N), segment k q N n₀ B c m a t) =
      (B : ℂ) * row k q (Icc n₀ (n₀ + N - 1)) (c * m) := by
  simp only [segment, window_eq ha, sum_filter]
  rw [sum_comm]
  refine (sum_congr rfl fun b hb =>
    shift_one k N n₀ hn c m a b ((Nat.mul_le_mul_left a (mem_range.mp hb).le).trans hab)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

lemma avg_identity (k N n₀ A B : ℕ) (hn : 1 ≤ n₀) (c : ZMod q) (m : ℕ)
    (hab : A * B ≤ N) :
    (∑ a ∈ Icc 1 A, ∑ t ∈ range (2 * N), segment k q N n₀ B c m a t) =
      ((A : ℂ) * B) * row k q (Icc n₀ (n₀ + N - 1)) (c * m) := by
  refine (sum_congr rfl fun a ha => shift_identity k N n₀ B hn c m a (mem_Icc.mp ha).1
    ((Nat.mul_le_mul_right B (mem_Icc.mp ha).2).trans hab)).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]

end KmsFkm.Shift

end

open Finset
noncomputable section
namespace KmsFkm.Shift

variable {ι : Type*}

lemma weighted_sq (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 2 := by
  have hv := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * f i)
  simpa only [← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow, Real.sq_sqrt (hw _)] using hv

lemma weighted_four (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) ^ 4 ≤ (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * f i ^ 4 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (weighted_sq s w f hw) 2
  have h2 := weighted_sq s w (fun i => f i ^ 2) hw
  rw [← pow_mul, mul_pow] at h
  simp only [← pow_mul, show 2 * 2 = 4 by decide] at h2
  refine h.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_)
  ring

lemma fourth_sum (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖f i‖ ^ 4 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 4).trans ?_
  simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one] using
    weighted_four s (fun _ => 1) (fun i => ‖f i‖) (fun _ => zero_le_one)

variable {q : ℕ} [Fact q.Prime]

lemma shift_four (k M N n₀ A B : ℕ) (hn : 1 ≤ n₀) (c : ℤ) (hab : A * B ≤ N) :
    ((A : ℝ) * B) ^ 4 * rowsFourth k q M N n₀ c ≤
      (A : ℝ) ^ 3 * (2 * (N : ℝ)) ^ 3 *
      ∑ m ∈ Icc 1 M, ∑ a ∈ Icc 1 A, ∑ t ∈ range (2 * N),
        ‖segment k q N n₀ B (c : ZMod q) m a t‖ ^ 4 := by
  rw [rowsFourth, mul_sum, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have he := avg_identity k N n₀ A B hn (c : ZMod q) m hab
  have hv := fourth_sum (Icc 1 A)
    (fun a => ∑ t ∈ range (2 * N), segment k q N n₀ B (c : ZMod q) m a t)
  rw [he, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, mul_pow,
    Nat.card_Icc, Nat.add_sub_cancel] at hv
  refine hv.trans ?_
  rw [mul_assoc ((A : ℝ) ^ 3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := fourth_sum (range (2 * N)) (segment k q N n₀ B (c : ZMod q) m a)
  rwa [card_range, Nat.cast_mul, Nat.cast_ofNat] at h

end KmsFkm.Shift

end

open Finset Fkm2014Kl KcSqrtLogInterval KcSqrtLogCutoff
noncomputable section
namespace KmsFkm.Shift

variable {B : ℕ} [NeZero B]

def majorant (h : ZMod B) : ℝ := (B : ℝ)⁻¹ * kernelCap B (-h).val

lemma majorant_nn (h : ZMod B) : 0 ≤ majorant h :=
  mul_nonneg (by positivity) (kernelCap_pos (NeZero.pos B) (-h).val_lt).le

lemma majorant_sum :
    (∑ h : ZMod B, majorant h) ≤ 3 + 2 * Real.log (B : ℝ) := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast NeZero.pos B
  have hneg : ∑ h : ZMod B, kernelCap B (-h).val = ∑ h : ZMod B, kernelCap B h.val :=
    Equiv.sum_comp (Equiv.neg (ZMod B)) (fun h : ZMod B => kernelCap B h.val)
  unfold majorant
  rw [← mul_sum, hneg, inv_mul_le_iff₀ hB]
  exact cap_total

def mode (h : ZMod B) (f : ℕ → ℂ) := ∑ b ∈ range B, f b * ZMod.stdAddChar (h * (b : ZMod B))

lemma mode_eq (h : ZMod B) (f : ℕ → ℂ) :
    mode h f = ∑ y : ZMod B, f y.val * ZMod.stdAddChar (h * y) := by
  symm
  refine sum_bij (fun y _ => y.val) (fun y _ => mem_range.mpr y.val_lt)
    (fun _ _ _ _ he => ZMod.val_injective _ he) ?_ ?_
  · exact fun n hn => ⟨(n : ZMod B), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
  · intro y _
    rw [ZMod.natCast_zmod_val]

lemma complete_b (f : ℕ → ℂ) (U V : ℕ) (hV : V ≤ B) :
    ‖∑ b ∈ Ico U V, f b‖ ≤ ∑ h : ZMod B, majorant h * ‖mode h f‖ := by
  have h0 : (∑ b ∈ Ico U V, f b) = ∑ b ∈ Ico U V, f (b : ZMod B).val := by
    refine sum_congr rfl fun b hb => ?_
    rw [ZMod.val_natCast_of_lt ((mem_Ico.mp hb).2.trans_le hV)]
  rw [h0, interval_sum_eq_fourier U V hV (fun y => f y.val), norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [norm_mul, majorant, mode_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (intervalFourier_norm_le_cap B U (V - U) (by omega) _) (by positivity)) (norm_nonneg _)

variable {q : ℕ} [Fact q.Prime]

def line (k q : ℕ) (c : ZMod q) (s : ℕ) (x : ZMod q) (b : ℕ) : ℂ :=
  traceKl k q (x + c * (s : ZMod q) * (b : ZMod q))

def localFourth (k q : ℕ) [Fact q.Prime] (c : ZMod q) (s : ℕ) (h : ZMod B) :=
  ∑ x : ZMod q, ‖mode h (line k q c s x)‖ ^ 4

def moment (k q : ℕ) [Fact q.Prime] (c : ZMod q) (S : ℕ) (h : ZMod B) :=
  ∑ s ∈ Icc 1 S, localFourth k q c s h

omit [Fact q.Prime] in
lemma segment_bound (k N n₀ : ℕ) (c : ZMod q) (m a t : ℕ) :
    ‖segment k q N n₀ B c m a t‖ ^ 4 ≤ (∑ h : ZMod B, majorant h) ^ 3 *
      ∑ h : ZMod B, majorant h * ‖mode h (line k q c (a * m) (origin q N n₀ c m t))‖ ^ 4 := by
  let f := line k q c (a * m) (origin q N n₀ c m t)
  have ht := complete_b f (cut a B (N - t)) _ (cut_le a B (2 * N - t))
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 4).trans
    (weighted_four univ majorant (fun h : ZMod B => ‖mode h f‖) majorant_nn)

end KmsFkm.Shift

end

open Finset
noncomputable section
namespace KmsFkm.Shift

lemma factor_sum (M A : ℕ) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) {D : ℝ}
    (hd : ∀ s ∈ Icc 1 (A * M), (s.divisors.card : ℝ) ≤ D) :
    (∑ m ∈ Icc 1 M, ∑ a ∈ Icc 1 A, f (a * m)) ≤ D * ∑ s ∈ Icc 1 (A * M), f s := by
  let U := Icc 1 M ×ˢ Icc 1 A
  let g : ℕ × ℕ → ℕ := fun z => z.2 * z.1
  have hmap : ∀ z ∈ U, g z ∈ Icc 1 (A * M) := by
    rintro ⟨m,a⟩ h
    obtain ⟨hm,ha⟩ := mem_product.mp h
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hm).1,
      Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hm).2⟩
  have hcard : ∀ s ∈ Icc 1 (A * M), (U.filter (fun z => g z = s)).card ≤ s.divisors.card := by
    intro s hs
    have hs0 : s ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hs).1
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · rintro ⟨m,a⟩ h
      have hma : a * m = s := (mem_filter.mp h).2
      exact Nat.mem_divisors.mpr ⟨hma ▸ dvd_mul_left m a, hs0⟩
    · rintro ⟨m,a⟩ h ⟨m',a'⟩ h' he
      change m = m' at he
      subst m'
      have hm : 0 < m := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).1).1
      have heq : a * m = a' * m := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      exact Prod.ext rfl (Nat.mul_right_cancel hm heq)
  rw [← sum_product' _ _ (fun m a => f (a * m))]
  change ∑ z ∈ U, f (g z) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [sum_congr rfl (fun z (hz : z ∈ U.filter (fun t => g t = s)) =>
    congrArg f (mem_filter.mp hz).2), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hcard s hs) (hd s hs)) (hf s)

variable {q B : ℕ} [Fact q.Prime] [NeZero B]

lemma time_le {N : ℕ} (hN : N ≤ q) (n₀ : ℕ)
    {c : ZMod q} {m : ℕ} (hcm : c * (m : ZMod q) ≠ 0) (f : ZMod q → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ t ∈ range (2 * N), f (origin q N n₀ c m t)) ≤ 2 * ∑ x : ZMod q, f x := by
  have hh : ∀ j : ℕ, ∑ t ∈ range N, f (origin q N n₀ c m (j + t)) ≤ ∑ x, f x := by
    intro j
    let φ : ℕ → ZMod q := fun t => origin q N n₀ c m (j + t)
    have hi : Set.InjOn φ ↑(range N) := by
      intro x hx y hy he
      dsimp only [φ, origin] at he
      rw [mul_right_inj' hcm, sub_left_inj, add_right_inj, Nat.cast_add, Nat.cast_add, add_right_inj] at he
      exact cast_injective (range N) (fun i hi => (mem_range.mp hi).trans_le hN) hx hy he
    have hv := sum_le_univ_sum_of_nonneg (s := (range N).image φ) hf
    rwa [sum_image hi] at hv
  rw [two_mul, sum_range_add, two_mul]
  exact add_le_add (by simpa only [zero_add] using hh 0) (hh N)

def averaged (k q B : ℕ) [Fact q.Prime] [NeZero B] (c : ZMod q) (s : ℕ) :=
  ∑ h : ZMod B, majorant h * localFourth k q c s h

lemma avg_nn (k : ℕ) (c : ZMod q) (s : ℕ) : 0 ≤ averaged k q B c s := by
  refine sum_nonneg fun h _ => mul_nonneg (majorant_nn h) ?_
  unfold localFourth
  positivity

lemma avg_bound (k S : ℕ) (c : ZMod q) {U : ℝ} (hu : ∀ h : ZMod B, moment k q c S h ≤ U) :
    ∑ s ∈ Icc 1 S, averaged k q B c s ≤ (∑ h : ZMod B, majorant h) * U := by
  unfold averaged
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun h _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hu h) (majorant_nn h)

lemma time_segment (k : ℕ) {N : ℕ} (hN : N ≤ q) (n₀ a : ℕ)
    {c : ZMod q} {m : ℕ} (hcm : c * (m : ZMod q) ≠ 0) :
    (∑ t ∈ range (2 * N), ‖segment k q N n₀ B c m a t‖ ^ 4) ≤
      (∑ h : ZMod B, majorant h) ^ 3 * (2 * averaged k q B c (a * m)) := by
  refine (sum_le_sum (fun t _ => segment_bound k N n₀ c m a t)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sum_nonneg (fun _ _ => majorant_nn _)) _)
  unfold averaged
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [← mul_sum, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (time_le hN n₀ hcm
    (fun x => ‖mode h (line k q c (a * m) x)‖ ^ 4) (fun _ => by positivity)) (majorant_nn h)

end KmsFkm.Shift

end

open Finset
noncomputable section
namespace KmsFkm.Shift

variable {k M N A B q n₀ : ℕ} [Fact q.Prime] [NeZero B]

lemma summed_segment (k : ℕ) (hMq : M < q) (hN : N ≤ q) (n₀ : ℕ)
    {c : ZMod q} (hc : c ≠ 0) {D U : ℝ} (hD : 0 ≤ D)
    (hd : ∀ s ∈ Icc 1 (A * M), (s.divisors.card : ℝ) ≤ D)
    (hu : ∀ h : ZMod B, moment k q c (A * M) h ≤ U) :
    (∑ m ∈ Icc 1 M, ∑ a ∈ Icc 1 A, ∑ t ∈ range (2 * N),
        ‖segment k q N n₀ B c m a t‖ ^ 4) ≤
      2 * (∑ h : ZMod B, majorant h) ^ 4 * D * U := by
  let μ := ∑ h : ZMod B, majorant h
  have hμ : 0 ≤ μ := sum_nonneg (fun _ _ => majorant_nn _)
  have hh := (factor_sum M A _ (avg_nn (B := B) k c) hd).trans
    (mul_le_mul_of_nonneg_left (avg_bound k (A*M) c hu) hD)
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ∑ a ∈ Icc 1 A, μ ^ 3 * (2 * averaged k q B c (a * m)) := by
      refine sum_le_sum fun m hm => sum_le_sum fun a _ => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      have hm0 : (m : ZMod q) ≠ 0 := by
        intro h
        have ht := ZMod.val_natCast_of_lt (h2.trans_lt hMq)
        rw [h, ZMod.val_zero] at ht
        omega
      exact time_segment k hN n₀ a (mul_ne_zero hc hm0)
    _ ≤ _ := by
      simp only [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ μ ^ 3)).trans_eq ?_
      dsimp only [μ]
      ring

lemma shift_bound (hMq : M < q) (hN : N ≤ q) (hn : 1 ≤ n₀) (hab : A * B ≤ N)
    {c : ℤ} (hc : (c : ZMod q) ≠ 0) {D U : ℝ} (hD : 0 ≤ D)
    (hd : ∀ s ∈ Icc 1 (A * M), (s.divisors.card : ℝ) ≤ D)
    (hu : ∀ h : ZMod B, moment k q (c : ZMod q) (A * M) h ≤ U) :
    ((A : ℝ) * B) ^ 4 * rowsFourth k q M N n₀ c ≤
      (A : ℝ) ^ 3 * (2 * (N : ℝ)) ^ 3 * (2 * (∑ h : ZMod B, majorant h) ^ 4 * D * U) :=
  (shift_four k M N n₀ A B hn c hab).trans
    (mul_le_mul_of_nonneg_left (summed_segment k hMq hN n₀ hc hD hd hu) (by positivity))

lemma shift_simplify {a b n q L D U r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 ≤ q) (hd : 0 ≤ D) (hu : 0 ≤ U) (hN : n ≤ 2 * a * b)
    (h : (a * b) ^ 4 * r ≤ a ^ 3 * (2 * n) ^ 3 * (2 * L ^ 4 * D * (U * q * b ^ 4))) :
    r ≤ 32 * L ^ 4 * D * U * q * b * n ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (a * b) ^ 4 by positivity)
  refine h.trans ?_
  have hw : 0 ≤ 16 * a ^ 3 * n ^ 2 * L ^ 4 * D * U * q * b ^ 4 := by positivity
  convert mul_le_mul_of_nonneg_left hN hw using 1 <;> ring

end KmsFkm.Shift

end

namespace KmsFkm.Shift

structure Scales (q M N A B : ℕ) : Prop where
  a : 1 ≤ A
  b : 1 ≤ B
  bN : B ≤ N
  ab : A * B ≤ N
  twice : N ≤ 2 * A * B
  amp : A * M < q
  sq : A * M ≤ B ^ 2
  modsq : B ^ 2 ≤ 4 * q
  cube : B ^ 3 ≤ 8 * (M * N)

lemma choose_scales {q M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hm : M ≤ N ^ 2)
    (hb : (M : ℝ) * N < (q : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ A B : ℕ, Scales q M N A B := by
  have hmn : 0 < M * N := Nat.mul_pos hM hN
  have hsq : (M * N) ^ 2 < q ^ 3 := by
    have h := pow_lt_pow_left₀ hb (by positivity) (by norm_num : 2 ≠ 0)
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (q : ℝ)),
      show (3 / 2 : ℝ) * ↑(2 : ℕ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact_mod_cast h
  have hN3 : M * N ≤ N ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
    exact Nat.mul_le_mul_right _ hm
  have hex : ∃ b : ℕ, M * N ≤ b ^ 3 := ⟨N, hN3⟩
  let B := Nat.find hex
  let A := N / B
  have hb3 : M * N ≤ B ^ 3 := Nat.find_spec hex
  have hB : 1 ≤ B := by
    by_contra! hz
    have h0 : B = 0 := by omega
    rw [h0] at hb3
    norm_num at hb3
    omega
  have hBN : B ≤ N := Nat.find_min' hex hN3
  have hA : 1 ≤ A := (Nat.le_div_iff_mul_le hB).mpr (by simpa only [one_mul] using hBN)
  have hab : A * B ≤ N := Nat.div_mul_le_self _ _
  have htw : N ≤ 2 * A * B := by
    have h : N < B * (A + 1) := Nat.lt_mul_div_succ N hB
    rw [mul_comm B] at h
    exact h.le.trans (Nat.mul_le_mul_right B (by omega))
  have hceil : B ^ 3 ≤ 8 * (M * N) := by
    by_cases h1 : B = 1
    · rw [h1, one_pow]; omega
    have hsmall : (B - 1) ^ 3 < M * N :=
      lt_of_not_ge (Nat.find_min hex (show B - 1 < B by omega))
    calc
      _ ≤ (2 * (B - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * (B - 1) ^ 3 := by rw [mul_pow]; rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hsmall.le
  have hprod : A * M * B ≤ M * N := by
    rw [mul_right_comm, mul_comm]
    exact Nat.mul_le_mul_left _ hab
  have hqB : M * N < q * B := by
    have ht : (M * N) ^ 3 < (q * B) ^ 3 := by
      rw [pow_succ (M * N) 2, mul_pow q B]
      exact (Nat.mul_lt_mul_of_pos_right hsq hmn).trans_le (Nat.mul_le_mul_left _ hb3)
    exact lt_of_not_ge fun h => ht.not_ge (Nat.pow_le_pow_left h _)
  refine ⟨A, B, hA, hB, hBN, hab, htw, Nat.lt_of_mul_lt_mul_right (hprod.trans_lt hqB), ?_, ?_, hceil⟩
  · apply Nat.le_of_mul_le_mul_right _ hB
    rw [← pow_succ]
    exact hprod.trans hb3
  · have h6 : (B ^ 2) ^ 3 < (4 * q) ^ 3 := by
      calc
        _ = (B ^ 3) ^ 2 := by ring
        _ ≤ (8 * (M * N)) ^ 2 := Nat.pow_le_pow_left hceil _
        _ = 64 * (M * N) ^ 2 := by ring
        _ < 64 * q ^ 3 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
        _ = _ := by ring
    exact le_of_not_gt fun h => h6.not_ge (Nat.pow_le_pow_left h.le _)

end KmsFkm.Shift

open Finset
noncomputable section
namespace KmsFkm

def TypeOne (k : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [Fact q.Prime] (c : ℤ), c.natAbs.Coprime q →
    ∀ M N n₀ : ℕ, 1 ≤ M → 1 ≤ N → M ≤ N ^ 2 →
      1 ≤ n₀ → n₀ + N ≤ q → (M : ℝ) * N < (q : ℝ) ^ (3 / 2 : ℝ) →
      ∀ α : ℕ → ℂ, ‖kmsSum k q M N n₀ c α‖ ≤ kmsBound C ε q M N α

namespace Shift

def ShortFourth (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ P : ℝ, 0 < P ∧
    ∀ (q : ℕ) [Fact q.Prime] (c : ZMod q), c ≠ 0 →
    ∀ (B : ℕ) [NeZero B] (S : ℕ), B ≤ q → B ^ 2 ≤ 4 * q → S < q → S ≤ B ^ 2 →
    ∀ h : ZMod B, moment k q c S h ≤ P * (q : ℝ) ^ δ * q * (B : ℝ) ^ 4

lemma log_loss (B : ℕ) [NeZero B] {q : ℕ} (hb : B ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∑ h : ZMod B, majorant h ≤ (3 + 2 / δ) * (q : ℝ) ^ δ := by
  have hb1 : 1 ≤ B := NeZero.pos B
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hb1.trans hb
  have hlog := Real.log_le_log (show (0 : ℝ) < B by positivity)
    (show (B : ℝ) ≤ q by exact_mod_cast hb)
  have hg := Fkm2014Kl.log_le_inv_mul_rpow hδ hq1
  refine (majorant_sum (B := B)).trans ?_
  simp only [div_eq_mul_inv] at hg ⊢
  linarith [Real.one_le_rpow hq1 hδ.le]

lemma absorb_cube {q M N B R K ε δ : ℝ} (hq : 0 < q) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hK : 0 < K) (he : δ = 2 * ε / 3) (hr : 0 ≤ R)
    (hB : B ^ 3 ≤ 8 * (M * N))
    (h : R ≤ K * (q ^ δ) ^ 6 * q * B * N ^ 2) :
    R ^ 3 ≤ ((2 * max 1 K) * q ^ ε) ^ 12 * (q ^ 3 * M * N ^ 7) := by
  have hC : 8 * K ^ 3 ≤ (2 * max 1 K) ^ 12 := by
    have hk : 1 ≤ 2 * max 1 K := by linarith [le_max_left 1 K]
    calc
      _ = (2 * K) ^ 3 := by ring
      _ ≤ (2 * max 1 K) ^ 3 := by gcongr; exact le_max_right _ _
      _ ≤ _ := pow_le_pow_right₀ hk (by norm_num)
  have hpow : (q ^ δ) ^ 18 = (q ^ ε) ^ 12 := by
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast hq.le, he]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_left₀ hr h 3).trans ?_
  calc
    _ = K ^ 3 * (q ^ δ) ^ 18 * q ^ 3 * N ^ 6 * B ^ 3 := by ring
    _ ≤ K ^ 3 * (q ^ ε) ^ 12 * q ^ 3 * N ^ 6 * (8 * (M * N)) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 8 * K ^ 3 * ((q ^ ε) ^ 12 * (q ^ 3 * M * N ^ 7)) := by ring
    _ ≤ _ := by
      rw [mul_pow (2 * max 1 K), mul_assoc ((2 * max 1 K) ^ 12)]
      exact mul_le_mul_of_nonneg_right hC (by positivity)

lemma shift_divisor {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hd : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ D * (n : ℝ) ^ δ)
    {S q : ℕ} (hS : S < q) :
    ∀ s ∈ Icc 1 S, (s.divisors.card : ℝ) ≤ D * (q : ℝ) ^ δ := by
  intro s hs
  obtain ⟨h1,h2⟩ := mem_Icc.mp hs
  exact (hd s h1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Nat.cast_nonneg s) (by exact_mod_cast h2.trans hS.le) hδ.le) hD.le)

theorem typeOne_of_moment {k : ℕ} (h : ShortFourth k) {ε : ℝ} (he : 0 < ε) :
    TypeOne k ε := by
  let δ := 2 * ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D,hD,hd⟩ := Conjectures.Goldbach.DivisorCountSubpower δ hδ
  obtain ⟨P,hP,hp⟩ := h δ hδ
  let K := 32 * (3 + 2 / δ) ^ 4 * D * P
  have hK : 0 < K := by unfold K; positivity
  refine ⟨2 * max 1 K, by positivity, ?_⟩
  intro q _ c hc M N n₀ hM hN hm hn hB hb α
  have hq := (Fact.out : q.Prime).one_le
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hc0 : (c : ZMod q) ≠ 0 := by
    intro hc'
    exact ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm)
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp hc'))
  obtain ⟨A,B,hs⟩ := choose_scales hM hN hm hb
  have ha : (0 : ℝ) < A := by exact_mod_cast hs.a
  have hb0 : (0 : ℝ) < B := by exact_mod_cast hs.b
  have hBq : B ≤ q := hs.bN.trans (by omega)
  let _ : NeZero B := ⟨Nat.ne_of_gt hs.b⟩
  let t := (q : ℝ) ^ δ
  have ht : 0 < t := by unfold t; positivity
  have hu := hp q c hc0 B (A * M) hBq hs.modsq hs.amp hs.sq
  have hraw := shift_bound (m_lt_q hM hN hm hb) (by omega : N ≤ q) hn hs.ab hc0
    (by positivity : 0 ≤ D * t) (shift_divisor hδ hD hd hs.amp) hu
  have hz := shift_simplify ha hb0 hq0.le (by positivity : 0 ≤ D * t)
    (by positivity : 0 ≤ P * t) (by exact_mod_cast hs.twice : (N : ℝ) ≤ 2 * A * B) hraw
  apply kms_of_fourth (by positivity) hq hM hN
  apply absorb_cube hq0 (by positivity) (by positivity) hK (show δ = 2 * ε / 3 from rfl)
    (by unfold rowsFourth; positivity) (by exact_mod_cast hs.cube : (B : ℝ) ^ 3 ≤ 8 * (M * N))
  refine hz.trans ?_
  have hlog := log_loss B hBq hδ
  have hmj : 0 ≤ ∑ h : ZMod B, majorant h := sum_nonneg fun _ _ => majorant_nn _
  calc
    _ ≤ 32 * ((3 + 2 / δ) * (q : ℝ) ^ δ) ^ 4 * (D * t) * (P * t) * q * B * (N : ℝ) ^ 2 := by
      gcongr
    _ = _ := by unfold t K; ring

end Shift
end KmsFkm

end
