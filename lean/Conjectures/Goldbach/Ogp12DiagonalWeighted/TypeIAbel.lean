import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIDeletion

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter Topology
noncomputable section

def firstTerms (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, f n

lemma firstTerms_succ (f : ℕ → ℝ) (N : ℕ) :
    firstTerms f (N + 1) = firstTerms f N + f (N + 1) := by
  rw [firstTerms, firstTerms, sum_Icc_succ_top (by omega)]

theorem abel_control (f w v : ℕ → ℝ) (a : ℝ) {N M : ℕ} (hm : N ≤ M)
    (h : ∀ n ≥ N, |(w n - w (n + 1)) * (firstTerms f n - a)| ≤ v n - v (n + 1)) :
    |firstTerms (fun n => w n * f n) M - firstTerms (fun n => w n * f n) N -
      w M * (firstTerms f M - a) + w N * (firstTerms f N - a)| ≤ v N - v M := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [firstTerms_succ, firstTerms_succ]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans
      ((add_le_add ih (h m hm)).trans_eq (by ring)))
    ring

def logWeight (k n : ℕ) : ℝ := Real.log n ^ k / n

lemma logWeight_bounds {n k : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) (hk : k ≤ 1) :
    |logWeight k n| ≤ Real.log n / n ∧
    |logWeight k n - logWeight k (n + 1)| ≤ Real.log n / (n * (n + 1 : ℝ)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl' : 0 < Real.log n := by linarith
  have hmono := Real.log_le_log hn' (show (n : ℝ) ≤ n + 1 by linarith)
  have hu : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn'.ne'] at h
    exact h.trans_eq (by field_simp; ring)
  unfold logWeight
  push_cast
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right ((pow_le_pow_right₀ hl hk).trans_eq (pow_one _)) hn'.le
  · rw [abs_le]
    interval_cases k <;> norm_num <;> constructor <;> field_simp <;>
      nlinarith [mul_le_mul_of_nonneg_left hmono hn'.le, (le_div_iff₀ hn').mp hu]

lemma logWeight_drop {n k J : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) (hk : k ≤ 1) :
    |logWeight k n - logWeight k (n + 1)| * (n / Real.log n ^ (J + 3)) ≤
      2 / Real.log n ^ J * (logInv n - logInv (n + 1)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl' : 0 < Real.log n := by linarith
  have hmono := Real.log_le_log hn' (show (n : ℝ) ≤ n + 1 by linarith)
  have hpos : 0 < Real.log ((n : ℝ) + 1) := hl'.trans_le hmono
  have hd : 1 / (n + 1 : ℝ) ≤ Real.log (n + 1) - Real.log n := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn'.ne', inv_div] at h
    exact le_trans (le_of_eq (by field_simp; ring)) h
  have hu : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    refine (Real.log_le_log (by positivity) (show (n : ℝ) + 1 ≤ 2 * n by
      linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn])).trans ?_
    rw [Real.log_mul (by norm_num) hn'.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_right (logWeight_bounds hn hl hk).2
    (by positivity : 0 ≤ (n : ℝ) / Real.log n ^ (J + 3))).trans ?_
  rw [pow_add, logInv, logInv]
  push_cast
  field_simp
  linarith only [hu, mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hd) hl'.le]

def rootSeries (a b q k : ℕ) : ℕ → ℝ := firstTerms fun n => logWeight k n * rootMu a b q n

set_option maxHeartbeats 600000 in
lemma rootSeries_tail {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) → ∀ k : ℕ, k ≤ 1 → ∀ M ≥ N,
        |rootSeries a b q k M - rootSeries a b q k N| ≤ 1 / Real.log N ^ J := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (rootMertens_uniform ha hb hab (J + 3))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (log_large 4)] with N ht hn hl
  intro q hq hqN k hk M hm
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < Real.log N := by linarith
  have hbound (n : ℕ) (h : N ≤ n) : |firstTerms (rootMu a b q) n| ≤ n / Real.log n ^ (J + 3) :=
    hT n (ht.trans h) q hq (hqN.trans (Real.rpow_le_rpow hn'.le (Nat.cast_le.mpr h) (by norm_num)))
  have hc (n : ℕ) (h : N ≤ n) := Real.log_le_log hn' (Nat.cast_le.mpr h)
  have hv (n : ℕ) (h : N ≤ n) : |logWeight k n * (firstTerms (rootMu a b q) n - 0)| ≤
      1 / Real.log N ^ (J + 1) := by
    have hln : 1 ≤ Real.log n := by linarith [hc n h]
    have hpn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hn.trans h)
    have hpl : 0 < Real.log n := by linarith
    rw [sub_zero, abs_mul]
    refine (mul_le_mul (logWeight_bounds (hn.trans h) hln hk).1 (hbound n h)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [pow_add, pow_succ (Real.log N)]
    field_simp
    have hc' := mul_le_mul (pow_le_pow_left₀ hL.le (hc n h) J)
      ((hc n h).trans (le_self_pow₀ hln (by decide : 2 ≠ 0))) hL.le (by positivity)
    linarith only [hc']
  let V := fun n => 2 / Real.log N ^ J * logInv n
  have he := abel_control (rootMu a b q) (logWeight k) V 0 hm (by
    intro n h
    have hln : 1 ≤ Real.log n := by linarith [hc n h]
    have hpl : 0 < Real.log n := by linarith
    rw [sub_zero, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hbound n h) (abs_nonneg _)).trans
      ((logWeight_drop (J := J) (hn.trans h) hln hk).trans ?_)
    unfold V
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hL.le (hc n h) J))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpl (Real.log_le_log
      (Nat.cast_pos.mpr (hn.trans h)) (Nat.cast_le.mpr (Nat.le_succ n)))))
  have hV : 0 ≤ V M := by
    have : 0 < Real.log M := hL.trans_le (hc M hm)
    unfold V logInv; positivity
  have hN : V N + 1 / Real.log N ^ (J + 1) + 1 / Real.log N ^ (J + 1) ≤ 1 / Real.log N ^ J := by
    unfold V logInv
    rw [pow_succ]; field_simp; linarith
  unfold rootSeries
  rw [abs_le] at he ⊢
  have h1 := abs_le.mp (hv M hm)
  have h2 := abs_le.mp (hv N le_rfl)
  constructor <;> linarith only [he, hV, hN, h1, h2]

def rootValue (a b q k : ℕ) : ℝ := limUnder atTop (rootSeries a b q k)

theorem rootValue_limit {a b q k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (hk : k ≤ 1) :
    Tendsto (rootSeries a b q k) atTop (𝓝 (rootValue a b q k)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hn)
  obtain ⟨N, he, hqN, ht⟩ := ((rootSeries_tail ha hb hab 1).and
    ((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 9)).comp hn).eventually
      (eventually_ge_atTop (q : ℝ))).and (hl.eventually (gt_mem_nhds hε)))).exists
  refine ⟨N, fun M hm => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (he q hq hqN k hk M hm) (by rwa [pow_one])

theorem rootValue_uniform {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) → ∀ k : ℕ, k ≤ 1 →
        |rootSeries a b q k N - rootValue a b q k| ≤ 1 / Real.log N ^ J := by
  filter_upwards [rootSeries_tail ha hb hab J] with N hn
  intro q hq hqN k hk
  rw [abs_sub_comm]
  apply le_of_tendsto (((rootValue_limit ha hb hab hq hk).sub_const (rootSeries a b q k N)).abs)
  filter_upwards [eventually_ge_atTop N] with M hm
  exact hn q hq hqN k hk M hm

def AbelWeight (w : ℝ → ℕ → ℝ) : Prop :=
  (∀ s > 1, ∀ n : ℕ, 1 ≤ n → 0 ≤ w s n ∧ w s n ≤ 1 ∧ w s (n + 1) ≤ w s n) ∧
  ∀ n : ℕ, 1 ≤ n → Tendsto (fun s => w s n) (𝓝[>] 1) (𝓝 1)

theorem abel_limit {f : ℕ → ℝ} {a : ℝ} {w : ℝ → ℕ → ℝ}
    (hf : Tendsto (firstTerms f) atTop (𝓝 a)) (hw : AbelWeight w) :
    Tendsto (fun r : ℝ × ℕ => firstTerms (fun n => w r.1 n * f n) r.2)
      ((𝓝[>] 1) ×ˢ atTop) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 5 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (Metric.tendsto_nhds.mp hf _ hp))
  have ht : Tendsto (fun s => firstTerms (fun n => w s n * f n) N) (𝓝[>] 1) (𝓝 (firstTerms f N)) := by
    unfold firstTerms
    refine tendsto_finsetSum _ fun n hn => ?_
    simpa using (hw.2 n (mem_Icc.mp hn).1).mul_const (f n)
  have hs' : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  refine eventually_prod_iff.mpr ⟨_, hs'.and (Metric.tendsto_nhds.mp ht _ hp), _,
    eventually_ge_atTop N, ?_⟩
  rintro s ⟨hs, hsN⟩ M hm
  have hb (n : ℕ) (hn : N ≤ n) : |firstTerms f n - a| ≤ ε / 5 := by
    rw [← Real.dist_eq]; exact (hN n hn).2.le
  have he := abel_control f (w s) (fun n => w s n * (ε / 5)) a hm (by
    intro n hn
    have hd := (hw.1 s hs n (hN n hn).1).2.2
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hd), ← sub_mul]
    exact mul_le_mul_of_nonneg_left (hb n hn) (sub_nonneg.mpr hd))
  have hW (n : ℕ) (hn : N ≤ n) : |w s n * (firstTerms f n - a)| ≤ w s n * (ε / 5) := by
    have h := (hw.1 s hs n (hN n hn).1).1
    rw [abs_mul, abs_of_nonneg h]; exact mul_le_mul_of_nonneg_left (hb n hn) h
  have h1 := abs_le.mp (hW N le_rfl)
  have h2 := abs_le.mp (hW M hm)
  have h3 := abs_le.mp (hb N le_rfl)
  have h4 := mul_le_of_le_one_left hp.le (hw.1 s hs N (hN N le_rfl).1).2.1
  change dist (firstTerms (fun n => w s n * f n) N) (firstTerms f N) < ε / 5 at hsN
  change dist (firstTerms (fun n => w s n * f n) M) a < ε
  rw [Real.dist_eq, abs_lt] at hsN ⊢
  rw [abs_le] at he
  constructor <;> linarith only [he, h1, h2, h3, h4, hsN, hε]

lemma abel_extract {F : ℝ × ℕ → ℝ} {a : ℝ} {g : ℝ → ℝ}
    (h : Tendsto F ((𝓝[>] 1) ×ˢ atTop) (𝓝 a))
    (hg : ∀ s > 1, Tendsto (fun N => F (s, N)) atTop (𝓝 (g s))) :
    Tendsto g (𝓝[>] 1) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp h _ (half_pos hε))
  filter_upwards [ha, (show ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s from self_mem_nhdsWithin)] with s hpa hs
  refine lt_of_le_of_lt (le_of_tendsto ((hg s hs).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  filter_upwards [hb] with N hn
  exact (hab hpa hn).le

def dirWeight (s : ℝ) (n : ℕ) : ℝ := Real.exp (Real.log n * (1 - s))

theorem dirWeight_abel : AbelWeight dirWeight := by
  constructor
  · intro s hs n hn
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hs' : 1 - s ≤ 0 := by linarith
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg hn') hs'), Real.exp_le_exp.mpr ?_⟩
    exact mul_le_mul_of_nonpos_right (Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.le_succ n))) hs'
  · intro n _
    have h : Tendsto (fun s => dirWeight s n) (𝓝 1) (𝓝 (dirWeight 1 n)) := by
      unfold dirWeight; exact (by fun_prop : Continuous fun s : ℝ => Real.exp (Real.log n * (1 - s))).continuousAt
    simpa [dirWeight] using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))

def diffWeight (s : ℝ) (n : ℕ) : ℝ := if n ≤ 1 then 1 else slope Real.exp 0 (Real.log n * (1 - s))

lemma diffWeight_small {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 < n) :
    0 ≤ diffWeight s n ∧ diffWeight s n ≤ 1 := by
  have hx := mul_neg_of_pos_of_neg (Real.log_pos (Nat.one_lt_cast.mpr hn : (1 : ℝ) < n))
    (sub_neg.mpr hs)
  rw [diffWeight, ite_eq_right hn.not_ge, slope_def_field, sub_zero, Real.exp_zero]
  constructor
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx.le)) hx.le
  · rw [div_le_iff_of_neg hx, one_mul]; linarith [Real.add_one_le_exp (Real.log n * (1 - s))]

theorem diffWeight_abel : AbelWeight diffWeight := by
  constructor
  · intro s hs n hn
    rcases hn.eq_or_lt with he | hlt
    · subst n
      simpa [diffWeight] using (diffWeight_small hs (by decide : 1 < (2 : ℕ))).2
    have ha := diffWeight_small hs hlt
    refine ⟨ha.1, ha.2, ?_⟩
    rw [diffWeight, diffWeight, ite_eq_right (by omega : ¬ n + 1 ≤ 1), ite_eq_right hlt.not_ge]
    have hl := Real.log_pos (Nat.one_lt_cast.mpr hlt : (1 : ℝ) < n)
    have hc := Real.log_le_log (Nat.cast_pos.mpr hn : (0 : ℝ) < n) (Nat.cast_le.mpr (Nat.le_succ n))
    exact (convexOn_exp.monotoneOn_slope_lt (Set.mem_univ (0 : ℝ)))
      ⟨Set.mem_univ _, mul_neg_of_pos_of_neg (hl.trans_le hc) (sub_neg.mpr hs)⟩
      ⟨Set.mem_univ _, mul_neg_of_pos_of_neg hl (sub_neg.mpr hs)⟩
      (mul_le_mul_of_nonpos_right hc (sub_neg.mpr hs).le)
  · intro n hn
    rcases hn.eq_or_lt with he | hlt
    · subst n; simp [diffWeight]
    have hl := Real.log_pos (Nat.one_lt_cast.mpr hlt : (1 : ℝ) < n)
    have ht : Tendsto (fun s : ℝ => Real.log n * (1 - s)) (𝓝[>] 1) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : Continuous (fun s : ℝ => Real.log n * (1 - s)) := by fun_prop
        simpa using h.continuousWithinAt (x := (1 : ℝ)) (s := Set.Ioi 1) |>.tendsto
      · filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s from self_mem_nhdsWithin] with s hs
        exact (mul_neg_of_pos_of_neg hl (sub_neg.mpr hs)).ne
    simpa only [diffWeight, ite_eq_right hlt.not_ge, Function.comp_def, Real.exp_zero] using
      (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)).comp ht

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
