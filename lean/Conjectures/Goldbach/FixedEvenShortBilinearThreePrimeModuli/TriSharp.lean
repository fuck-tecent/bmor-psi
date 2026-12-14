import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOrig
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTriangle

/- TriSharp -/
section

/-! Recover both sharp cuts from the rectangular bound. First separate
the product window as a difference of two triangles. The outer triangle
only changes the weights on the two modulus variables. -/

namespace Tri
open Filter Finset
noncomputable section

namespace Sharp

private def digits (x : ℕ) : ℝ := (Nat.log 2 (2*x) : ℝ) + 1

private theorem digits_nonneg (x : ℕ) : 0 ≤ digits x := by
  unfold digits
  positivity

private theorem digits_bound {x : ℕ} (hx : 2 ≤ x) (hl : 4000000 ≤ L x) :
    digits x ≤ (L x)^2 := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hpow : (2:ℝ)^Nat.log 2 (2*x) ≤ 2*x := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 2*x ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hx'.ne'] at hlog
  have ha : Real.log (L x) = 0.000001 * Real.log x := Real.log_rpow hx' _
  have hb := Real.log_le_self (show 0 ≤ L x by linarith)
  have hc := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2*x)))
  have hd := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ L x)
  unfold digits
  linarith only [hlog, ha, hb, hc, hd, hl, Real.log_two_lt_d9]

private theorem small_scales {x D Q U : ℕ} (h : Scale x D Q U) :
    D ≤ x ∧ Q ≤ x ∧ U ≤ x := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x from le_trans (by decide) h.hx)
  exact ⟨Nat.cast_le.mp (h.dhi.trans (Real.rpow_le_self_of_one_le hx (by norm_num))),
    Nat.cast_le.mp (h.q_upper.trans (Real.rpow_le_self_of_one_le hx (by norm_num))),
    Nat.cast_le.mp (h.uhi.trans (Real.rpow_le_self_of_one_le hx (by norm_num)))⟩

private theorem product_cut {x z : ℕ} {I N : Finset ℕ} (f : ℕ → ℕ → ℂ)
    (hz : 0 < z) (hz' : z ≤ 2*x) (hi : I ⊆ Icc 1 (2*x)) (hn : ∀ n ∈ N, 0 < n)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (a b : ℕ → ℂ), (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ n ∈ N, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ I, ∑ n ∈ N, a m * b n * f m n‖ ≤ K) :
    ‖∑ m ∈ I, ∑ n ∈ N, if m*n < z then f m n else 0‖ ≤ digits x * K := by
  have hcut (n : ℕ) (_ : n ∈ N) : (z-1)/n + 1 ≤ 2*x := by
    have := Nat.div_le_self (z-1) n
    omega
  have hineq (m n : ℕ) (hn' : n ∈ N) : m < (z-1)/n + 1 ↔ m*n < z := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (hn n hn'), Nat.le_sub_one_iff_lt hz]
  have he :
      (∑ m ∈ I, ∑ n ∈ N, if m*n < z then f m n else 0) =
      ∑ m ∈ I, ∑ n ∈ N, if m < (z-1)/n + 1 then f m n else 0 := by
    refine sum_congr rfl fun m _ => sum_congr rfl fun n hn' => ?_
    simp only [hineq m n hn']
  rw [he]
  exact triangle (fun m => m) (fun n => (z-1)/n + 1) f
    (fun _ hm => (mem_Icc.mp (hi hm)).2) hcut hK h

private theorem window_cut {x y : ℕ} {I N : Finset ℕ} (f : ℕ → ℕ → ℂ)
    (hx : 0 < x) (hw : Window x y) (hi : I ⊆ Icc 1 (2*x)) (hn : ∀ n ∈ N, 0 < n)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (a b : ℕ → ℂ), (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ n ∈ N, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ I, ∑ n ∈ N, a m * b n * f m n‖ ≤ K) :
    ‖∑ m ∈ I, ∑ n ∈ N, if x ≤ m*n ∧ m*n < y then f m n else 0‖ ≤
      2 * (digits x * K) := by
  have h₁ := product_cut f (hx.trans_le hw.lo) (by have := hw.hi; omega) hi hn hK h
  have h₂ := product_cut f hx (by omega) hi hn hK h
  have he (m n : ℕ) :
      (if x ≤ m*n ∧ m*n < y then f m n else 0) =
      (if m*n < y then f m n else 0) - (if m*n < x then f m n else 0) := by
    have := hw.lo
    split_ifs <;> first | omega | simp
  simp_rw [he, sum_sub_distrib]
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

private def active (U : ℕ) (b : ℕ → ℝ) : Finset ℕ :=
  (Ico U (2*U)).filter fun n => b n ≠ 0

private def strip (x U : ℕ) : Finset ℕ :=
  (Icc 1 (2*x)).filter fun m => M x U / 2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2 * M x U

private theorem trim {x U y : ℕ} {b c : ℕ → ℝ} (g : ℕ → ℕ → ℂ)
    (hu : 0 < U) (hw : Window x y) :
    region x y U b c g = ∑ n ∈ active U b, ∑ m ∈ strip x U,
      if x ≤ m*n ∧ m*n < y then (b n:ℂ) * (c m:ℂ) * g n m else 0 := by
  unfold region
  have he : (∑ n ∈ Ico U (2*U), ∑ m ∈ Icc 1 (2*x),
        if x ≤ m*n ∧ m*n < y then (b n:ℂ) * (c m:ℂ) * g n m else 0) =
      ∑ n ∈ active U b, ∑ m ∈ Icc 1 (2*x),
        if x ≤ m*n ∧ m*n < y then (b n:ℂ) * (c m:ℂ) * g n m else 0 := by
    symm
    refine sum_subset (filter_subset _ _) fun n hn ho => ?_
    have h0 : b n = 0 := by
      by_contra hne
      exact ho (mem_filter.mpr ⟨hn, hne⟩)
    simp [h0]
  rw [he]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
  symm
  refine sum_subset (filter_subset _ _) fun m hm ho => ite_eq_right ?_
  rintro ⟨h₁,h₂⟩
  apply ho
  have hu' : (0:ℝ) < U := by exact_mod_cast hu
  have hl : (x:ℝ) ≤ m * ((2:ℝ)*U) := by
    exact_mod_cast h₁.trans (Nat.mul_le_mul_left m hn₂.le)
  have hh : (m:ℝ)*U ≤ 2*x := by
    have hm' : m*U < y := (Nat.mul_le_mul_left m hn₁).trans_lt h₂
    have := hw.hi
    exact_mod_cast (show m*U ≤ 2*x by omega)
  refine mem_filter.mpr ⟨hm, ?_, ?_⟩
  · rw [M, div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hu']
    linarith
  · rw [M, ← mul_div_assoc, le_div_iff₀ hu']
    exact hh

private theorem exchange (T S N I : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ T, ∑ s ∈ S, ∑ n ∈ N, ∑ m ∈ I, g q s n m) =
      ∑ m ∈ I, ∑ n ∈ N, ∑ q ∈ T, ∑ s ∈ S, g q s n m := by
  calc
    _ = ∑ p ∈ T ×ˢ S, ∑ z ∈ I ×ˢ N, g p.1 p.2 z.2 z.1 := by
      rw [sum_product]
      refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
      rw [sum_product, sum_comm]
    _ = _ := by rw [sum_comm]; simp only [sum_product]

private def inner (x : ℕ) (T S : Finset ℕ) (w a : ℕ → ℂ) (b c : ℕ → ℝ)
    (m n : ℕ) : ℂ :=
  ∑ q ∈ T, ∑ s ∈ S, w q * a s * ((b n:ℂ) * (c m:ℂ) * row (2*x) q s n m)

private theorem exchange_region {x U y : ℕ} (T S : Finset ℕ) (w a : ℕ → ℂ) (b c : ℕ → ℝ)
    (hu : 0 < U) (hw : Window x y) :
    (∑ q ∈ T, ∑ s ∈ S, w q * a s * region x y U b c (row (2*x) q s)) =
    ∑ m ∈ strip x U, ∑ n ∈ active U b,
      if x ≤ m*n ∧ m*n < y then inner x T S w a b c m n else 0 := by
  simp_rw [trim _ hu hw, mul_sum]
  rw [exchange]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases hp : x ≤ m*n ∧ m*n < y <;> simp [hp, inner]

private def normalized (x : ℕ) (b : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n * (b n : ℂ) / (L x : ℂ)

private theorem norm_normalized {x n : ℕ} {b : ℕ → ℝ} {a : ℕ → ℂ}
    (hl : 0 < L x) (hb : SmallCoeffs x b) (hn : n ∈ Icc 1 (2*x)) (ha : ‖a n‖ ≤ 1) :
    ‖normalized x b a n‖ ≤ 1 := by
  rw [normalized, norm_div, norm_mul, Complex.norm_of_nonneg hl.le, Complex.norm_real,
    Real.norm_eq_abs, div_le_one hl]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hb.bound n hn)

private theorem inner_rect {x D Q U : ℕ} (hs : Scale x D Q U) (hl : 0 < L x)
    {b c : ℕ → ℝ} (hb : SmallCoeffs x b) (hc : SmallCoeffs x c)
    (core : CoreAt x D Q U)
    {R : ℝ} (hr : ValidR x U R) {I T : Finset ℕ} (hi : I ⊆ Icc 1 (2*x))
    (hi' : I ⊆ mset R) (ht : T ⊆ qset x Q)
    {w a : ℕ → ℂ} (hw : ∀ q ∈ T, ‖w q‖ ≤ 1) (ha : ∀ s ∈ sset x D, ‖a s‖ ≤ 1)
    (am an : ℕ → ℂ) (ham : ∀ m ∈ I, ‖am m‖ ≤ 1)
    (han : ∀ n ∈ active U b, ‖an n‖ ≤ 1) :
    ‖∑ m ∈ I, ∑ n ∈ active U b, am m * an n * inner x T (sset x D) w a b c m n‖ ≤
      (L x)^2 * ((x:ℝ) / (L x)^50) := by
  have hn (n : ℕ) (hn' : n ∈ active U b) : n ∈ Icc 1 (2*x) := by
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_filter.mp hn').1
    have hu := hs.hu
    have hu' := (small_scales hs).2.2
    exact mem_Icc.mpr (by omega)
  have hbound := core R hr T (sset x D) (active U b) I ht (by rfl) (filter_subset _ _)
    (fun n h => hb.supp n (hn n h) (mem_filter.mp h).2) hi' w a
    (normalized x b an) (normalized x c am) hw ha
    (fun n h => norm_normalized hl hb (hn n h) (han n h))
    (fun m h => norm_normalized hl hc (hi h) (ham m h))
  have he :
      (∑ m ∈ I, ∑ n ∈ active U b, am m * an n * inner x T (sset x D) w a b c m n) =
      (L x:ℂ)^2 * xTotal x T (sset x D) (active U b) I w a
        (normalized x b an) (normalized x c am) := by
    unfold xTotal inner
    rw [exchange]
    simp only [mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ =>
      sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
    have hl' : (L x:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    unfold normalized
    field_simp
  rw [he, norm_mul, norm_pow, Complex.norm_of_nonneg hl.le]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

private theorem one_strip {x D Q U y : ℕ} (hs : Scale x D Q U) (hl : 0 < L x)
    (hy : Window x y) {b c : ℕ → ℝ} (hb : SmallCoeffs x b) (hc : SmallCoeffs x c)
    (core : CoreAt x D Q U) {T : Finset ℕ} (ht : T ⊆ qset x Q)
    {w a : ℕ → ℂ} (hw : ∀ q ∈ T, ‖w q‖ ≤ 1) (ha : ∀ s ∈ sset x D, ‖a s‖ ≤ 1)
    {R : ℝ} (hr : ValidR x U R) {I : Finset ℕ} (hi : I ⊆ strip x U) (hi' : I ⊆ mset R) :
    ‖∑ m ∈ I, ∑ n ∈ active U b,
        if x ≤ m*n ∧ m*n < y then inner x T (sset x D) w a b c m n else 0‖ ≤
      2 * (digits x * ((L x)^2 * ((x:ℝ) / (L x)^50))) := by
  have hi₀ : I ⊆ Icc 1 (2*x) := hi.trans (filter_subset _ _)
  have hp : 0 < x := by have := hs.hx; omega
  exact window_cut _ hp hy hi₀
    (fun n hn => hs.hu.trans_le (mem_Ico.mp (mem_filter.mp hn).1).1)
    (by positivity) (inner_rect hs hl hb hc core hr hi₀ hi' ht hw ha)

private theorem inside {x D Q U y : ℕ} (hs : Scale x D Q U) (hl : 0 < L x)
    (hy : Window x y) {b c : ℕ → ℝ} (hb : SmallCoeffs x b) (hc : SmallCoeffs x c)
    (core : CoreAt x D Q U) {T : Finset ℕ} (ht : T ⊆ qset x Q)
    {w a : ℕ → ℂ} (hw : ∀ q ∈ T, ‖w q‖ ≤ 1) (ha : ∀ s ∈ sset x D, ‖a s‖ ≤ 1) :
    ‖∑ q ∈ T, ∑ s ∈ sset x D, w q * a s * region x y U b c (row (2*x) q s)‖ ≤
      4 * (digits x * ((L x)^2 * ((x:ℝ) / (L x)^50))) := by
  -- Assign the common endpoint to the lower block, even when M is integral.
  let p (m : ℕ) := (m:ℝ) ≤ M x U
  have hhalf : M x U / 2 ≤ M x U := half_le_self hs.m_pos.le
  have hlo : ((strip x U).filter p) ⊆ mset (M x U / 2) := by
    intro m hm
    obtain ⟨hi,h₀⟩ := mem_filter.mp hm
    obtain ⟨hm',h₁,_⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm').1, Nat.le_floor ?_⟩, h₁⟩
    change (m:ℝ) ≤ M x U at h₀
    linarith only [h₀]
  have hhi : ((strip x U).filter fun m => ¬p m) ⊆ mset (M x U) := by
    intro m hm
    obtain ⟨hi,h₀⟩ := mem_filter.mp hm
    obtain ⟨hm',_,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm').1, Nat.le_floor h₂⟩,
      (lt_of_not_ge h₀).le⟩
  have h₁ := one_strip hs hl hy hb hc core ht hw ha ⟨le_rfl, hhalf⟩ (filter_subset _ _) hlo
  have h₂ := one_strip hs hl hy hb hc core ht hw ha ⟨hhalf, le_rfl⟩ (filter_subset _ _) hhi
  rw [exchange_region T (sset x D) w a b c hs.hu hy,
    ← sum_filter_add_sum_filter_not (strip x U) p]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem cost {x : ℕ} (hx : 2 ≤ x) (hl : 4000000 ≤ L x) :
    digits x * (4 * (digits x * ((L x)^2 * ((x:ℝ) / (L x)^50)))) ≤
      (x:ℝ) / (L x)^38 := by
  have hl' : 0 < L x := by linarith
  have h₀ := digits_nonneg x
  have h₁ := digits_bound hx hl
  have h₂ : (4:ℝ) ≤ (L x)^6 :=
    (show (4:ℝ) ≤ L x by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ (L x)^2 * ((L x)^6 * ((L x)^2 * ((L x)^2 * ((x:ℝ) / (L x)^50)))) := by
      gcongr
    _ = _ := by field_simp

end Sharp

open Sharp

/- The coprimality test in JointAt may be dropped here: CoreAt assumes
no restriction on pairs of moduli, so it applies to the full rectangle. -/
theorem sharp_at : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y : ℕ} {b c : ℕ → ℝ},
    Scale x D Q U → Window x y → SmallCoeffs x b → SmallCoeffs x c →
    CoreAt x D Q U → JointAt x D Q U y 38 b c (row (2*x)) := by
  filter_upwards [l_big 4000000] with x hl D Q U y b c hs hy hb hc core T ht w cut hw hcut _
  have hl' : 0 < L x := by linarith
  have hd := digits_nonneg x
  obtain ⟨hD,hQ,_⟩ := small_scales hs
  have hs' (s : ℕ) (hs₀ : s ∈ sset x D) : s ≤ 2*x := by
    have := (mem_Ico.mp (mem_filter.mp hs₀).1).2
    omega
  have hq' (q : ℕ) (hq₀ : q ∈ T) : cut q ≤ 2*x := by
    have := (mem_Ico.mp (mem_filter.mp (ht hq₀)).1).2
    exact (hcut q hq₀).trans (by omega)
  rw [sum_comm]
  refine le_trans (triangle (fun s => s) cut
    (fun s q => w q * region x y U b c (row (2*x) q s)) hs' hq' ?_ ?_) (cost hs.hx hl)
  · positivity
  intro a e ha he
  rw [sum_comm]
  have hw' (q : ℕ) (hq : q ∈ T) : ‖e q * w q‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he q hq)).trans (hw q hq)
  refine le_trans (le_of_eq (congrArg norm ?_)) (inside hs hl' hy hb hc core ht hw' ha)
  refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  ring

end
end Tri

end
