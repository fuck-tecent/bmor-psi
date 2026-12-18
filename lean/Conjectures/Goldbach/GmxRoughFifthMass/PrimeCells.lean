import Conjectures.Goldbach.GmxRoughFifthMass.ProductBounds

/-!
Prime cells in the reciprocal-product coordinate

Each odd prime q occupies [t q, t (q+1)]. Consecutive primes have contiguous
intervals since composite numbers do not affect V. The mass is additive at
every positive split point. At the fifth-root cutoff we keep the full final
cell even when its prime is exactly the fifth root.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Products
open Real
open Finset hiding val
open Conjectures.Goldbach.GmxRoughFifthMass.Directed
open scoped Topology

noncomputable def C : ℝ := 742/1000
noncomputable def t (q : ℕ) : ℝ := C / V q
noncomputable def cellMass (a b : ℝ) : ℝ := C * (b-a) / (a*b)

variable {p q r n : ℕ} {a b c U : ℝ}

theorem C_pos : 0 < C := by norm_num [C]
theorem t_pos (q : ℕ) : 0 < t q := div_pos C_pos (V_pos _)
theorem C_le_t (q : ℕ) : C ≤ t q := by
  rw [t, le_div_iff₀ (V_pos _)]
  exact mul_le_of_le_one_right C_pos.le (V_le_one _)

theorem t_mono : Monotone t :=
  fun _ _ h => div_le_div_of_nonneg_left C_pos.le (V_pos _) (V_antitone h)

theorem t_initial (hq : q ≤ 3) : t q = C := by rw [t, V_initial hq, div_one]

theorem t_mul_V (q : ℕ) : t q * V q = C := div_mul_cancel₀ _ (V_pos _).ne'

theorem C_div_t (q : ℕ) : C / t q = V q :=
  (div_eq_iff (t_pos q).ne').mpr (by rw [mul_comm, t_mul_V])

theorem t_succ (hq : 3 ≤ q) (hp : q.Prime) :
    t (q+1) = t q / (1 - g q) := by
  rw [t, t, V_succ hq hp, div_div, factor]

theorem t_ratio (hq : 3 ≤ q) (hp : q.Prime) :
    t q / t (q+1) = 1 - g q := by
  rw [t_succ hq hp, div_div_eq_mul_div, mul_div_cancel_left₀ _ (t_pos q).ne']

theorem t_width (hq : 3 ≤ q) (hp : q.Prime) :
    t (q+1) - t q = g q * t (q+1) := by
  have h := (div_eq_iff (t_pos _).ne').mp (t_ratio hq hp)
  linarith

theorem t_lt_succ (hq : 3 ≤ q) (hp : q.Prime) : t q < t (q+1) :=
  sub_pos.mp (by rw [t_width hq hp]; exact mul_pos (g_pos hq) (t_pos _))

theorem t_next (hqr : q < r) (hgap : ∀ p : ℕ, q < p → p < r → ¬p.Prime) :
    t (q+1) = t r := by
  rw [t, t, V_gap hqr (fun p _ hp hl hu => hgap p hl hu hp)]

theorem t_disjoint (hqr : q < r) : t (q+1) ≤ t r := t_mono hqr

/-- A factor in a squarefree support contributes at most this shift. -/
theorem log_shift_le_t (hq : 3 ≤ q) (hp : q.Prime) : log ((q:ℝ)-2) ≤ t q :=
  (le_div_iff₀' (V_pos _)).mpr (shifted_log hq hp)

theorem q_le_exp_t_add_two (hq : 3 ≤ q) (hp : q.Prime) : (q:ℝ) ≤ exp (t q) + 2 := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  exact sub_le_iff_le_add.mp ((Real.log_le_iff_le_exp (by linarith)).mp (log_shift_le_t hq hp))

theorem log_q_le (hq : 3 ≤ q) (hp : q.Prime) (ht : t q ≤ b) :
    log q ≤ b + 2 * exp (-b) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hh := (q_le_exp_t_add_two hq hp).trans (add_le_add_left (exp_le_exp.mpr ht) _)
  have he : exp b + 2 = exp b * (1 + 2*exp (-b)) := by
    rw [exp_neg]
    have := exp_pos b
    field_simp
  have h1 : 0 < 1 + 2 * exp (-b) := by positivity
  refine (Real.log_le_log hq' hh).trans ?_
  rw [he, log_mul (exp_pos _).ne' h1.ne', log_exp]
  linarith only [Real.log_le_sub_one_of_pos h1]

theorem exp_neg_t_le (hq : 3 ≤ q) (hp : q.Prime) : exp (-t q) ≤ 2*g q := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h : (q:ℝ) - 2 ≤ exp (t q) := sub_le_iff_le_add.mpr (q_le_exp_t_add_two hq hp)
  rw [exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le (by linarith) h).trans ?_
  have h1 : 0 < (q:ℝ)-1 := by linarith
  have h2 : 0 < (q:ℝ)-2 := by linarith
  unfold g
  field_simp
  linarith

theorem cellMass_sub (ha : 0 < a) (hb : 0 < b) : cellMass a b = C/a - C/b := by
  unfold cellMass
  field_simp

theorem cellMass_add (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cellMass a b + cellMass b c = cellMass a c := by
  rw [cellMass_sub ha hb, cellMass_sub hb hc, cellMass_sub ha hc]
  ring

theorem cellMass_nonneg (ha : 0 < a) (hab : a ≤ b) : 0 ≤ cellMass a b :=
  div_nonneg (mul_nonneg C_pos.le (sub_nonneg.mpr hab)) (mul_nonneg ha.le (ha.le.trans hab))

theorem cellMass_mono {u v : ℝ} (ha : 0 < a) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    cellMass u v ≤ cellMass a b := by
  have hu := ha.trans_le hau
  have hv := hu.trans_le huv
  have hb := hv.trans_le hvb
  rw [cellMass_sub hu hv, cellMass_sub ha hb]
  exact sub_le_sub (div_le_div_of_nonneg_left C_pos.le ha hau)
    (div_le_div_of_nonneg_left C_pos.le hv hvb)

theorem cellMass_integral (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, C / x^2) = cellMass a b := by
  have h0 : 0 ∉ Set.uIcc a b := fun h => (lt_min ha hb).not_ge h.1
  calc
    _ = ∫ x in a..b, C * x^(-2:ℤ) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp [div_eq_mul_inv]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩),
        cellMass_sub ha hb]
      norm_num
      ring

theorem gV_difference (hq : 3 ≤ q) (hp : q.Prime) :
    g q * V q = V q - V (q+1) := by
  rw [V_succ hq hp, factor]
  ring

theorem gV_mass (hq : 3 ≤ q) (hp : q.Prime) :
    g q * V q = cellMass (t q) (t (q+1)) := by
  rw [cellMass_sub (t_pos _) (t_pos _), C_div_t, C_div_t, gV_difference hq hp]

theorem interval_mass (hq : 3 ≤ q) (hp : q.Prime) :
    (∫ x in t q..t (q+1), (742/1000 : ℝ)/x^2) = g q * V q :=
  (cellMass_integral (t_pos _) (t_pos _)).trans (gV_mass hq hp).symm

theorem interval_mass_next (hq : 3 ≤ q) (hp : q.Prime) (hqr : q < r)
    (hgap : ∀ p : ℕ, q < p → p < r → ¬p.Prime) :
    (∫ x in t q..t r, (742/1000 : ℝ)/x^2) = g q * V q := by
  rw [← t_next hqr hgap, interval_mass hq hp]

/-- Telescoping across prime cells includes any intervening run of composites. -/
theorem sum_cells_before (F : ℝ → ℝ) (n : ℕ) :
    ∑ q ∈ before n, (F (t (q+1)) - F (t q)) = F (t n) - F C := by
  induction n with
  | zero => simp [before, t_initial (by decide : 0 ≤ 3)]
  | succ n ih =>
    by_cases h : 3 ≤ n ∧ n.Prime
    · have hn : n ∉ before n := fun hn => (mem_before.mp hn).2.1.false
      rw [before_succ h.1 h.2, sum_insert hn, ih]
      ring
    · have he : before (n+1) = before n := by
        refine Subset.antisymm ?_ (before_mono (Nat.le_succ n))
        intro p hp
        obtain ⟨h3,hp,hpr⟩ := mem_before.mp hp
        have hne : p ≠ n := by rintro rfl; exact h ⟨h3,hpr⟩
        exact mem_before.mpr ⟨h3,by omega,hpr⟩
      have ht : t (n+1) = t n := by rw [t, t, V, V, he]
      rw [he, ih, ht]

theorem sum_gV_before (n : ℕ) : ∑ q ∈ before n, g q * V q = 1 - V n := by
  have h := sum_cells_before (fun x => -(C/x)) n
  rw [C_div_t, div_self C_pos.ne', neg_sub_neg] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro q hq
  obtain ⟨h3,_,hp⟩ := mem_before.mp hq
  rw [C_div_t, C_div_t, neg_sub_neg, gV_difference h3 hp]

/-! ### The final closed endpoint -/

noncomputable def cutoff (n : ℕ) : ℝ := exp (log n / 5)
noncomputable def endV (n : ℕ) : ℝ := ∏ q ∈ Sieve.moduli n, factor q
noncomputable def endT (n : ℕ) : ℝ := C / endV n

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := exp_pos _

theorem cutoff_pow (hn : 0 < n) : cutoff n ^ 5 = n := by
  rw [cutoff, ← exp_nat_mul, show ((5:ℕ):ℝ) * (log n / 5) = log n by norm_num; ring,
    Real.exp_log (Nat.cast_pos.mpr hn)]

theorem pow5_le_iff (hn : 0 < n) : q^5 ≤ n ↔ (q:ℝ) ≤ cutoff n := by
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg q) (cutoff_pos n).le
    (by decide : 5 ≠ 0), cutoff_pow hn]
  exact_mod_cast Iff.rfl

theorem mem_moduli : q ∈ Sieve.moduli n ↔ 3 ≤ q ∧ q.Prime ∧ q^5 ≤ n := by
  rw [Sieve.moduli, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨h,_⟩,hp,hu⟩ => ⟨h,hp,hu⟩,
    fun ⟨h,hp,hu⟩ => ⟨⟨h,(Nat.le_self_pow (by decide) q).trans hu⟩,hp,hu⟩⟩

theorem five_log_le (hq : q ∈ Sieve.moduli n) : 5*log q ≤ log n := by
  obtain ⟨_,hp,hu⟩ := mem_moduli.mp hq
  have hd := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) 5)
    (show (q:ℝ)^5 ≤ n by exact_mod_cast hu)
  rw [Real.log_pow, Nat.cast_ofNat] at hd
  exact hd

/-- A right-open logarithmic row may omit the prime at the next cut.
The supplied cut is a *lower* bound on five times the logarithm. -/
theorem moduli_subset_of_cut {u : ℕ} (hq : 0 < q) (hn : log n < val u)
    (hc : u ≤ 5*(ln q).lo) : Sieve.moduli n ⊆ before q := by
  intro p hp
  obtain ⟨h3,hpr,_⟩ := mem_moduli.mp hp
  have hu := val_le_val.mpr hc
  rw [val_mul_left, Nat.cast_ofNat] at hu
  have hl : log p < log q := by
    linarith only [hu, hn, (log_enclosed hq).1, five_log_le hp]
  have hlt := (Real.log_lt_log_iff (Nat.cast_pos.mpr hpr.pos) (Nat.cast_pos.mpr hq)).mp hl
  exact mem_before.mpr ⟨h3, Nat.cast_lt.mp hlt, hpr⟩

theorem moduli_lt (hq : q ∈ Sieve.moduli n) :
    (Sieve.moduli n).filter (· < q) = before q := by
  ext p
  rw [mem_filter, mem_moduli, mem_before]
  exact ⟨fun ⟨⟨h3,hpr,_⟩,hl⟩ => ⟨h3,hl,hpr⟩,
    fun ⟨h3,hl,hpr⟩ => ⟨⟨h3,hpr,(Nat.pow_le_pow_left hl.le 5).trans
      (mem_moduli.mp hq).2.2⟩,hl⟩⟩

theorem moduli_before (hn : 0 < n) : Sieve.moduli n = before (⌊cutoff n⌋₊+1) := by
  ext q
  rw [mem_moduli, mem_before, Nat.lt_succ_iff, Nat.le_floor_iff (cutoff_pos n).le,
    pow5_le_iff hn, and_comm (a := q.Prime)]

theorem endV_pos (n : ℕ) : 0 < endV n :=
  prod_pos (fun _ hp => factor_pos (mem_moduli.mp hp).1)

theorem endT_pos (n : ℕ) : 0 < endT n := div_pos C_pos (endV_pos n)
theorem endT_mul_endV (n : ℕ) : endT n * endV n = C := div_mul_cancel₀ _ (endV_pos _).ne'

theorem endV_closed (hn : 0 < n) : endV n = closedV (cutoff n) := by
  rw [endV, moduli_before hn]
  rfl

theorem endT_eq (hn : 0 < n) : endT n = t (⌊cutoff n⌋₊+1) := by
  rw [endT, endV_closed hn]
  rfl

theorem final_right_limit (hn : 0 < n) :
    Filter.Tendsto (fun x => C/strictV x) (𝓝[>] (cutoff n)) (𝓝 (endT n)) := by
  rw [endT, endV_closed hn]
  exact tendsto_const_nhds.div (right_limit (cutoff_pos n).le) (closedV_pos _).ne'

theorem t_succ_le_endT (hq : q ∈ Sieve.moduli n) : t (q+1) ≤ endT n := by
  obtain ⟨h3,hpr,hqn⟩ := mem_moduli.mp hq
  have hn := (Nat.pow_pos hpr.pos : 0 < q^5).trans_le hqn
  rw [endT_eq hn]
  exact t_mono (Nat.add_le_add_right (Nat.le_floor ((pow5_le_iff hn).mp hqn)) 1)

theorem t_le_endT (hq : q ∈ Sieve.moduli n) : t q ≤ endT n :=
  (t_mono (Nat.le_succ q)).trans (t_succ_le_endT hq)

theorem sum_cells (hn : 0 < n) (F : ℝ → ℝ) :
    ∑ q ∈ Sieve.moduli n, (F (t (q+1)) - F (t q)) = F (endT n) - F C := by
  rw [moduli_before hn, endT_eq hn, sum_cells_before]

/-- Integrate any interval-integrable majorant over exactly the prime cells. -/
theorem sum_cell_integrals (hn : 0 < n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume C (endT n)) :
    (∑ q ∈ Sieve.moduli n, ∫ x in t q..t (q+1), f x) = ∫ x in C..endT n, f x := by
  have h := sum_cells hn (fun y => ∫ x in C..y, f x)
  rw [intervalIntegral.integral_same, sub_zero] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro q hq
  have h1 : t q ∈ Set.uIcc C (endT n) :=
    Set.Icc_subset_uIcc ⟨C_le_t q, t_le_endT hq⟩
  have h2 : t (q+1) ∈ Set.uIcc C (endT n) :=
    Set.Icc_subset_uIcc ⟨C_le_t _, t_succ_le_endT hq⟩
  exact eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h1))
    (hf.mono_set (Set.uIcc_subset_uIcc h1 h2)))

/-- Pushing both endpoints into [a,b] gives mass zero for a disjoint
prime cell and the exact overlap mass otherwise. -/
noncomputable def clip (a b x : ℝ) := max a (min b x)

theorem clip_pos (ha : 0 < a) (b x : ℝ) : 0 < clip a b x :=
  ha.trans_le (le_max_left _ _)

theorem clip_mono (a b : ℝ) : Monotone (clip a b) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

theorem sum_clipped_mass (hn : 0 < n) (ha : 0 < a) (b : ℝ) :
    ∑ q ∈ Sieve.moduli n, cellMass (clip a b (t q)) (clip a b (t (q+1))) =
      cellMass (clip a b C) (clip a b (endT n)) := by
  have h := sum_cells hn (fun y => -(C / clip a b y))
  simp only [neg_sub_neg, ← cellMass_sub (clip_pos ha b _) (clip_pos ha b _)] at h
  exact h

theorem endT_at_fifth_power (hq : 0 < q) : endT (q^5) = t (q+1) := by
  have hn := Nat.pow_pos (n := 5) hq
  have he : cutoff (q^5) = q := by
    apply (pow_left_inj₀ (cutoff_pos _).le (Nat.cast_nonneg q) (by decide : 5 ≠ 0)).mp
    rw [cutoff_pow hn, Nat.cast_pow]
  rw [endT_eq hn, he, Nat.floor_natCast]

theorem last_cell (hq : 3 ≤ q) (hp : q.Prime) (hn : q^5 = n) :
    (∫ x in t q..endT n, (742/1000 : ℝ)/x^2) = g q * V q := by
  rw [← hn, endT_at_fifth_power hp.pos, interval_mass hq hp]

theorem sum_gV (hn : 0 < n) : ∑ q ∈ Sieve.moduli n, g q * V q = 1 - endV n := by
  rw [moduli_before hn, sum_gV_before, endV_closed hn]
  rfl

theorem sum_g_le (n : ℕ) : ∑ q ∈ Sieve.moduli n, g q ≤ log (1/endV n) := by
  rw [one_div, Real.log_inv, endV,
    Real.log_prod (fun _ hp => (factor_pos (mem_moduli.mp hp).1).ne'), ← sum_neg_distrib]
  apply sum_le_sum
  intro q hq
  have h := Real.log_le_sub_one_of_pos (factor_pos (mem_moduli.mp hq).1)
  unfold factor at *
  linarith

/-- This transition also applies to the first upper grid endpoint above 50. -/
theorem log_transition : 5 * log 22027 ≤ 501/10 := by
  have h := (log_enclosed (n := 22027) (by decide)).2
  have hc : (ln 22027).hi ≤ 1002 * 10^22 := by decide +kernel
  have h' := h.trans (val_le_val.mpr hc)
  rw [Nat.cast_ofNat, show val (1002 * 10^22) = 1002/100 by norm_num [val,Q]] at h'
  linarith only [h']

theorem end_sandwich (hn : 0 < n) (hl : 5*log 22027 ≤ log n) :
    37/10 ≤ endV n * log n ∧ endV n * log n ≤ 371/100 := by
  have hc : 22027 ≤ cutoff n := (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith)
  obtain ⟨h1,h2⟩ := closed_product_sandwich hc
  rw [endV_closed hn]
  unfold cutoff at *
  rw [log_exp] at h1 h2
  constructor <;> linarith

theorem endV_lower (hn : 0 < n) (hl : 5*log 22027 ≤ log n) :
    (37/10)/log n ≤ endV n := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 22027)
  exact (div_le_iff₀ (by linarith : 0 < log n)).mpr (end_sandwich hn hl).1

/-- A grid upper endpoint U may pass the transition before the actual
cutoff does. First enlarge the closed product range to exp(U/5). -/
theorem endT_le_of_upper (hn : 0 < n) (hl : log n ≤ U) (hu : 5*log 22027 ≤ U) :
    endT n ≤ Tail.A U := by
  have hx : 22027 ≤ exp (U/5) := (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith)
  have hh := (closed_product_sandwich hx).1
  rw [log_exp] at hh
  have hm : closedV (exp (U/5)) ≤ endV n := by
    rw [endV_closed hn]
    exact closedV_antitone (exp_le_exp.mpr (by linarith))
  have hu0 : 0 ≤ U := by linarith [Real.log_pos (by norm_num : (1:ℝ) < 22027)]
  have hlo : 37/10 ≤ endV n * U := by linarith [mul_le_mul_of_nonneg_right hm hu0]
  rw [endT, Tail.A, div_le_div_iff₀ (endV_pos _) (by norm_num), C]
  linarith only [hlo]

theorem endT_le_A (hn : 0 < n) (hl : 5*log 22027 ≤ log n) : endT n ≤ Tail.A (log n) :=
  endT_le_of_upper hn le_rfl hl

theorem tail_cells (hn : 0 < n) (hl : 800 ≤ log n) (hq : q ∈ Sieve.moduli n) :
    t q < t (q+1) ∧ t (q+1) ≤ endT n ∧ endT n ≤ Tail.A (log n) := by
  obtain ⟨h3,hp,_⟩ := mem_moduli.mp hq
  exact ⟨t_lt_succ h3 hp, t_succ_le_endT hq, endT_le_A hn (by linarith [log_transition])⟩

theorem sum_g_le_log (hn : 0 < n) (hl : 5*log 22027 ≤ log n) :
    ∑ q ∈ Sieve.moduli n, g q ≤ log (log n / (37/10)) := by
  refine (sum_g_le n).trans (Real.log_le_log (one_div_pos.mpr (endV_pos n)) ?_)
  rw [div_le_div_iff₀ (endV_pos _) (by norm_num), one_mul, mul_comm (log _)]
  exact (end_sandwich hn hl).1

/-! ### Directed endpoints used by the medium grid -/

namespace Endpoint

def cNum := 742 * 10^21
def zNum := 740 * 10^21

theorem cNum_val : val cNum = C := by norm_num [val, cNum, C, Q]

/-- A right grid point supplies both bounds even if the prime cell
only partly overlaps the grid interval. -/
def beta (b : ℕ) := b + 2*(expNeg b).hi
def vLower (b : ℕ) := cNum*Q / b

theorem beta_spec {b : ℕ} (hq : 3 ≤ q) (hp : q.Prime) (ht : t q ≤ val b) :
    log q ≤ val (beta b) := by
  rw [beta, val_add, val_mul_left, Nat.cast_ofNat]
  exact (log_q_le hq hp ht).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (expNeg_enclosed b).2 (by norm_num)) _)

theorem vLower_spec {b : ℕ} (ht : t q ≤ val b) : val (vLower b) ≤ V q := by
  have hb : 0 < b := val_lt_val.mp (by rw [val_zero]; exact (t_pos q).trans_le ht)
  refine (div_lower cNum hb).trans ?_
  rw [cNum_val, ← C_div_t q]
  exact div_le_div_of_nonneg_left C_pos.le (t_pos q) ht

/-- Directed division of the mass between two grid points by a positive
scaled denominator. The endpoint z can be the end of a incomplete cell. -/
def massUpper (a z h : ℕ) := up (cNum*Q*Q*(z-a)) (a*z*h)

theorem massUpper_spec {a z h : ℕ} (ha : 0 < a) (haz : a ≤ z) (hh : 0 < h) :
    cellMass (val a) (val z) / val h ≤ val (massUpper a z h) := by
  have hz := ha.trans_le haz
  refine le_trans ?_ (scaled_arithmetic _ (Nat.mul_pos (Nat.mul_pos ha hz) hh)).2
  rw [cellMass, ← cNum_val, ← val_sub haz]
  simp only [val, Nat.cast_mul]
  have hQ := Q_pos_real
  exact le_of_eq (by field_simp)

def boundsT (q : ℕ) := (Bounds.point cNum).quot (prefixBounds q)

theorem boundsT_spec (hq : q ≤ 100001) : (boundsT q).Encloses (t q) := by
  have h := (Bounds.encloses_point cNum).quot (prefix_enclosed q) (prefix_lo_pos hq)
  rw [cNum_val] at h
  exact h

/-- The first grid point is rounded down, so no initial mass disappears. -/
def origin := (boundsT 101).lo

theorem origin_value : origin = 4662262511996282568867013 := by decide +kernel

theorem origin_spec : 0 < val origin ∧ val origin ≤ t 101 := by
  refine ⟨val_pos ?_, (boundsT_spec (q := 101) (by decide)).1⟩
  rw [origin_value]
  decide

/-- For a short row use the floor of the upper bound for exp(U/5).
The cap is redundant on this branch, and provides a uniform positive
denominator for the reciprocal product. -/
def shortCut (u : ℕ) := min 100000 ((expPos (up u 5)).hi / Q)

theorem shortCut_spec {u : ℕ} (hl : log n ≤ val u) (hu : val u ≤ 501/10) :
    ⌊cutoff n⌋₊ ≤ shortCut u := by
  have he : cutoff n ≤ exp (val (up u 5)) := by
    have h := (scaled_arithmetic u (by decide : 0 < 5)).2
    rw [Nat.cast_ofNat] at h
    exact exp_le_exp.mpr (by linarith)
  have ht := he.trans (expPos_enclosed (up u 5)).2
  refine le_min ?_ ?_
  · have hb : exp 11 ≤ 100000 := by
      rw [show (11:ℝ) = (11:ℕ)* (1:ℝ) by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 11).trans (by norm_num)
    have hc : cutoff n ≤ 100000 :=
      (exp_le_exp.mpr (show log n / 5 ≤ 11 by linarith)).trans hb
    exact_mod_cast (Nat.floor_le (cutoff_pos n).le).trans hc
  · rw [Nat.le_div_iff_mul_le Q_pos]
    have h := le_val_iff.mp ((Nat.floor_le (cutoff_pos n).le).trans ht)
    exact_mod_cast h

/-- All grid endpoints above 50 are at least 50.1. The slight overlap
in the two domains gives a total checker valid even between grid points. -/
def upper (u : ℕ) : ℕ :=
  if u < 501 * 10^23 then (boundsT (shortCut u + 1)).hi
  else up (cNum*u) (5*zNum)

private theorem upper_large (u : ℕ) : Tail.A (val u) ≤ val (up (cNum*u) (5*zNum)) := by
  refine le_trans ?_ (scaled_arithmetic (cNum*u) (by decide : 0 < 5*zNum)).2
  exact le_of_eq (by norm_num [Tail.A, val, cNum, zNum, Q]; ring)

theorem upper_spec {u : ℕ} (hn : 0 < n) (hl : log n ≤ val u) : endT n ≤ val (upper u) := by
  have he : val (501 * 10^23) = 501/10 := by norm_num [val, Q]
  unfold upper
  split
  · next hu =>
    have hb := (val_lt_val.mpr hu).le.trans_eq he
    have hq : shortCut u + 1 ≤ 100001 :=
      Nat.add_le_add_right (min_le_left _ _) 1
    rw [endT_eq hn]
    exact (t_mono (Nat.add_le_add_right (shortCut_spec hl hb) 1)).trans (boundsT_spec hq).2
  · next hu =>
    have hb := he.symm.trans_le (val_le_val.mpr (le_of_not_gt hu))
    exact (endT_le_of_upper hn hl (log_transition.trans hb)).trans (upper_large _)

theorem covers_cell {u : ℕ} (hn : 0 < n) (hl : log n ≤ val u)
    (hq : q ∈ Sieve.moduli n) (h101 : 101 ≤ q) :
    val origin ≤ t q ∧ t (q+1) ≤ val (upper u) :=
  ⟨origin_spec.2.trans (t_mono h101), (t_succ_le_endT hq).trans (upper_spec hn hl)⟩

/-- A block of grid endpoints. Short rows share the sieve through 22026.
Outside its range the general initial routine falls back to single rows. -/
private def query (u : ℕ) : ℕ := if u < 501*10^23 then shortCut u+1 else 22027

private def finish (u : ℕ) (z : Bounds) : ℕ :=
  if u < 501*10^23 then up (cNum*Q) z.lo else up (cNum*u) (5*zNum)

def upperMany (us : List ℕ) : List ℕ :=
  if us.all (501*10^23 ≤ ·) then us.map upper
  else us.zipWith finish (batchPrefixes 22026 (us.map query))

theorem upperMany_eq (us : List ℕ) : upperMany us = us.map upper := by
  unfold upperMany
  split
  · rfl
  · rw [batchPrefixes_eq, List.map_map, List.zipWith_map_right, List.zipWith_self]
    refine List.map_congr_left ?_
    intro u _
    simp only [Function.comp_apply, query, finish, upper]
    split <;> rfl

theorem upperMany_spec {u n : ℕ} {us : List ℕ} {i : ℕ}
    (hn : 0 < n) (hi : us[i]? = some u) (hl : log n ≤ val u) :
    ∃ b, (upperMany us)[i]? = some b ∧ endT n ≤ val b := by
  refine ⟨upper u, ?_, upper_spec hn hl⟩
  rw [upperMany_eq, List.getElem?_map, hi, Option.map_some]

end Endpoint
end Conjectures.Goldbach.GmxRoughFifthMass.Products
