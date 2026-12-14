import Mathlib

open Filter Finset Real
open scoped Topology Classical
noncomputable section
namespace RamanujanThreshold

def count (x : ℝ) : ℕ := ((Ioc 0 ⌊x⌋₊).filter Nat.Prime).card
def halfCount (n : ℕ) := ((Ioc (n/2) n).filter Nat.Prime).card

lemma count_pnt : Tendsto (fun x : ℝ => (count x : ℝ) * log x / x) atTop (𝓝 1) := by
  simpa [count, Nat.modEq_one] using
    Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0) (by simp)

lemma split_count (n : ℕ) : count (n:ℝ) = count ((n:ℝ)/2) + halfCount n := by
  unfold count halfCount
  rw [Nat.floor_div_ofNat, Nat.floor_natCast, ← Finset.card_union_of_disjoint, ← Finset.filter_union,
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)]
  refine disjoint_left.mpr (fun p hp h' => ?_)
  exact (mem_Ioc.mp (mem_filter.mp h').1).1.not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2

lemma normalized : Tendsto (fun n : ℕ => (halfCount n:ℝ)*log n/n) atTop (𝓝 (1/2:ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop := hn.atTop_div_const (by norm_num)
  have ht := count_pnt.comp hh
  have hlog : Tendsto (fun n : ℕ => log 2/log ((n:ℝ)/2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hh)
  have hdiff := (count_pnt.comp hn).sub ((ht.mul ((tendsto_const_nhds (x := (1:ℝ))).add hlog)).div_const 2)
  convert hdiff.congr' _ using 1
  · norm_num
  filter_upwards [eventually_ge_atTop 4] with n hn
  change (count (n:ℝ):ℝ)*log n/n - (count ((n:ℝ)/2):ℝ)*log ((n:ℝ)/2)/((n:ℝ)/2) *
    (1+log 2/log ((n:ℝ)/2))/2 = _
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log ((n:ℝ)/2) := log_pos (by linarith)
  have he : log ((n:ℝ)/2) = log (n:ℝ)-log 2 := Real.log_div hn'.ne' (by norm_num)
  rw [split_count, Nat.cast_add]
  field_simp
  rw [he]
  ring

lemma large (n : ℕ) : ∃ R : ℕ, ∀ x ≥ R, n ≤ halfCount x := by
  have hlog : Tendsto (fun x : ℕ => (n:ℝ) * (log x/(x:ℝ))) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (n:ℝ)
  apply eventually_atTop.mp
  filter_upwards [normalized.eventually_const_lt (show (1/4:ℝ)<1/2 by norm_num),
    hlog.eventually_lt_const (show (0:ℝ)<1/4 by norm_num), eventually_ge_atTop 2] with x h1 h2 hx
  by_contra! bad
  have hxr : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsmall : (halfCount x:ℝ) ≤ n := by exact_mod_cast bad.le
  have hm := mul_le_mul_of_nonneg_right hsmall (div_nonneg (log_pos hxr).le (Nat.cast_nonneg x))
  linarith only [h1, h2, show (halfCount x:ℝ)*log x/x ≤ (n:ℝ)*(log x/x) by rwa [mul_div_assoc]]

def threshold (n : ℕ) := Nat.find (large n)

lemma threshold_spec (n : ℕ) : ∀ x ≥ threshold n, n ≤ halfCount x := Nat.find_spec (large n)

lemma threshold_le (n r : ℕ) (hr : ∀ x ≥ r, n ≤ halfCount x) : threshold n ≤ r :=
  Nat.find_min' (large n) hr

lemma count_le_index (n : ℕ) : halfCount n ≤ n :=
  (card_filter_le _ _).trans ((Nat.card_Ioc _ _).le.trans (Nat.sub_le _ _))

lemma grows : Tendsto threshold atTop atTop :=
  tendsto_atTop_mono (fun n => (threshold_spec n _ le_rfl).trans (count_le_index _)) tendsto_id

lemma succ_bound (n : ℕ) : halfCount (n+1) ≤ halfCount n+1 := by
  have h : (Ioc ((n+1)/2) (n+1)).filter Nat.Prime ⊆ insert (n+1) ((Ioc (n/2) n).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    by_cases e : p=n+1
    · simp [e]
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp'⟩)
  exact (card_le_card h).trans (card_insert_le _ _)

lemma count_threshold (n : ℕ) : halfCount (threshold n) = n := by
  apply le_antisymm _ (threshold_spec n _ le_rfl)
  cases hR : threshold n with
  | zero => simp [halfCount]
  | succ r =>
    by_contra! hn
    have hr := succ_bound r
    have hm : ∀ x ≥ r, n ≤ halfCount x := by
      intro x hx
      rcases eq_or_lt_of_le hx with h|h
      · subst x; omega
      · exact threshold_spec n x (by omega)
    have := threshold_le n r hm
    omega

lemma inverse_limit : Tendsto (fun n : ℕ => (threshold n:ℝ)/(2*(n:ℝ)*log n)) atTop (𝓝 1) := by
  let R (n : ℕ) := (threshold n : ℝ)
  let w (n : ℕ) := (n:ℝ)*log (R n)/R n
  have hR : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp grows
  have hlog := Real.tendsto_log_atTop.comp hR
  have hw : Tendsto w atTop (𝓝 (1/2:ℝ)) := by
    simpa only [w,R,Function.comp_def,count_threshold] using normalized.comp grows
  have hlogw : Tendsto (fun n => log (w n)) atTop (𝓝 (log (1/2:ℝ))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hw
  have hll := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hn := ((tendsto_const_nhds (x := (1:ℝ))).sub hll).add (hlogw.div_atTop hlog)
  have hratio : Tendsto (fun n : ℕ => log n/log (R n)) atTop (𝓝 1) := by
    convert hn.congr' _ using 1
    · norm_num
    filter_upwards [hR.eventually_gt_atTop 1,eventually_ge_atTop 2] with n hr hn'
    change 1-log (log (R n))/log (R n)+log (w n)/log (R n) = _
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : 0 < log (R n) := Real.log_pos hr
    dsimp only [w]
    rw [Real.log_div (mul_pos hp hl).ne' (by linarith),Real.log_mul hp.ne' hl.ne']
    field_simp
    ring
  have hinv := ((hw.mul hratio).inv₀ (by norm_num)).div_const 2
  convert hinv.congr' _ using 1
  · norm_num
  filter_upwards [hR.eventually_gt_atTop 1,eventually_ge_atTop 2] with n hr hn'
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hp
  have hL := Real.log_pos hr
  change ((w n)*(log n/log (R n)))⁻¹/2 = R n/(2*(n:ℝ)*log n)
  unfold w
  field_simp

end RamanujanThreshold
end

theorem Conjectures.Goldbach.Ramanujan1919RamanujanPrimesAsymptotic : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ N0 : ℕ, 2 ≤ N0 ∧
    ∀ n : ℕ, N0 ≤ n →
      ∃ R : ℕ,
        (∀ x : ℕ, R ≤ x → n ≤ ((Finset.Ioc (x / 2) x).filter Nat.Prime).card) ∧
        (∀ R' : ℕ, (∀ x : ℕ, R' ≤ x → n ≤ ((Finset.Ioc (x / 2) x).filter Nat.Prime).card) → R ≤ R') ∧
        |(R : ℝ) / (2 * (n : ℝ) * Real.log (n : ℝ)) - 1| ≤ ε) := by
  intro ε hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp RamanujanThreshold.inverse_limit) ε hε)
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro n hn
  have hc (x : ℕ) : RamanujanThreshold.halfCount x = (@Finset.filter ℕ Nat.Prime (fun p => Classical.propDecidable (Nat.Prime p)) (Finset.Ioc (x/2) x)).card := by
    unfold RamanujanThreshold.halfCount
    congr 2
  refine ⟨RamanujanThreshold.threshold n, ?_, ?_, (hN n ((le_max_left _ _).trans hn)).le⟩
  · intro x hx
    rw [← hc]
    exact RamanujanThreshold.threshold_spec n x hx
  · intro r hr
    exact RamanujanThreshold.threshold_le n r (fun x hx => (hr x hx).trans_eq (hc x).symm)
