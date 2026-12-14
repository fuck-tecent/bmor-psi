import Conjectures.Goldbach.Ogp12ErdosDistinct.PrimesDedup
import Conjectures.Goldbach.Ogp12ErdosDistinct.PrimesIntegral
import Conjectures.Goldbach.Ogp12ErdosDistinct.PrimesWeights

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes

open Finset ArithmeticFunction Filter
open scoped Topology

noncomputable section

def weightedCount (bound : ℝ) (modulus residue : ℕ) : ℝ :=
  ∑ point ∈ points bound modulus residue, vonMangoldt (value point)

theorem mem_points {bound : ℝ} {modulus residue : ℕ} {point : ℕ × ℤ} :
    point ∈ points bound modulus residue ↔
      (value point : ℝ) ≤ bound ∧ value point % modulus = residue % modulus ∧ point.1.Prime := by
  constructor
  · intro hm
    exact ⟨value_le hm, (mem_filter.mp (mem_filter.mp hm).1).2.2, (mem_filter.mp hm).2⟩
  · rintro ⟨hle, he, hp⟩
    have hf := Nat.le_floor hle
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hf, he⟩, hp⟩
    rw [value_eq] at hf
    have hfirst : point.1 ≤ ⌊bound⌋₊ := by nlinarith [hp.two_le]
    have hsecond : point.2.natAbs ≤ ⌊bound⌋₊ := by
      have hh : point.2.natAbs ≤ point.2.natAbs ^ 2 := Nat.le_self_pow (by decide) _
      omega
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos, hfirst⟩, mem_Icc.mpr (by omega)⟩

theorem points_clip (bound cutoff : ℝ) (modulus residue : ℕ) :
    points (min bound cutoff) modulus residue = (points bound modulus residue).filter
      (fun point => (value point : ℝ) ≤ min bound cutoff) := by
  ext point
  rw [mem_filter, mem_points, mem_points, le_min_iff]
  tauto

theorem counts_zero {bound : ℝ} (hb : bound ≤ 3) (modulus residue : ℕ) :
    weightedCount bound modulus residue = 0 ∧ logCount bound modulus residue = 0 := by
  have hempty : points bound modulus residue = ∅ := by
    apply eq_empty_of_forall_notMem
    intro point hm
    have hle := (value_le hm).trans hb
    have hlt : (4 : ℝ) ≤ value point := by exact_mod_cast value_large (mem_points.mp hm).2.2
    linarith
  simp [weightedCount, logCount, hempty]

theorem counts_sandwich (bound : ℝ) (modulus residue : ℕ) {lower upper : ℝ}
    (hl : 3 ≤ lower) (hu : lower ≤ upper) : Sandwich lower upper
      (weightedCount (min bound upper) modulus residue - weightedCount (min bound lower) modulus residue)
      (logCount (min bound upper) modulus residue - logCount (min bound lower) modulus residue) := by
  simp only [weightedCount, logCount, points_clip bound, sum_filter, ← sum_sub_distrib, Sandwich,
    mul_sum]
  have hslice (point : ℕ × ℤ) := slice_sandwich (radius := (value point : ℝ)) bound hl hu
    (vonMangoldt_nonneg (n := value point))
  exact ⟨sum_nonneg fun point _ => (hslice point).1,
    sum_le_sum fun point _ => (hslice point).2.1, sum_le_sum fun point _ => (hslice point).2.2⟩

theorem step_rate {lower epsilon : ℝ} (hl : 3 ≤ lower) (he : 0 < epsilon) :
    rate lower - rate (lower * (1 + epsilon)) ≤ epsilon := by
  have hpl : 0 < lower := by linarith
  have hrat : 0 < 1 + epsilon := by linarith
  have hu : lower ≤ lower * (1 + epsilon) := le_mul_of_one_le_right hpl.le (by linarith)
  have hlog := log_lower hl
  have hlog' := log_lower (hl.trans hu)
  have hratio := Real.log_le_sub_one_of_pos hrat
  have hlp : 0 < Real.log lower := by linarith
  have hup : 0 < Real.log (lower * (1 + epsilon)) := by linarith
  unfold rate
  rw [div_sub_div _ _ hlp.ne' hup.ne', div_le_iff₀ (by positivity)]
  apply le_trans (b := epsilon)
  · rw [Real.log_mul hpl.ne' hrat.ne']
    linarith
  · exact le_mul_of_one_le_right he.le (one_le_mul_of_one_le_of_one_le hlog hlog')

theorem sandwich_error {lower upper mass count epsilon : ℝ}
    (hs : Sandwich lower upper mass count) (he : rate lower - rate upper ≤ epsilon) :
    |count - rate upper * mass| ≤ epsilon * mass := by
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2.1)]
  linarith [hs.2.2, mul_le_mul_of_nonneg_right he hs.1]

theorem geometric_select (bound epsilon : ℝ) (he : 0 < epsilon)
    (base target mass : ℝ → ℝ)
    (hzero : ∀ cutoff ≤ 3, base cutoff = 0 ∧ target cutoff = 0 ∧ mass cutoff = 0)
    (hstep : ∀ lower upper : ℝ, 3 ≤ lower → lower ≤ upper → rate lower - rate upper ≤ epsilon →
      let start := min bound lower
      let finish := min bound upper
      |(target finish - target start) - rate upper * (base finish - base start)| ≤
        epsilon * (mass finish - mass start)) :
    ∃ cutoff : ℝ, 3 ≤ cutoff ∧ |target bound| ≤ |base (min bound cutoff)| + epsilon * mass bound := by
  by_contra! hbad
  let budget := |target bound| - epsilon * mass bound
  have hbudget (cutoff : ℝ) (hc : 3 ≤ cutoff) : |base (min bound cutoff)| < budget := by
    dsimp [budget]
    linarith [hbad cutoff hc]
  have hpos := (abs_nonneg _).trans_lt (hbudget 3 le_rfl)
  let grid (index : ℕ) := (3 : ℝ) * (1 + epsilon) ^ index
  have hgrid (index : ℕ) : 3 ≤ grid index :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith))
  have hinv (index : ℕ) :
      let cutoff := min bound (grid index)
      |target cutoff - rate (grid index) * base cutoff| ≤
        (1 - rate (grid index)) * budget + epsilon * mass cutoff := by
    induction index with
    | zero =>
      obtain ⟨hb, ht, hm⟩ := hzero (min bound 3) (min_le_right _ _)
      have hr := (rate_bounds (le_refl 3)).2
      simpa only [grid, pow_zero, mul_one, hb, ht, hm, mul_zero, sub_zero, abs_zero, add_zero]
        using mul_nonneg (sub_nonneg.mpr hr) hpos.le
    | succ index ih =>
      let lower := grid index
      let upper := grid (index + 1)
      let start := min bound lower
      let finish := min bound upper
      have hl : 3 ≤ lower := hgrid index
      have heq : upper = lower * (1 + epsilon) := by dsimp [upper, lower, grid]; rw [pow_succ, mul_assoc]
      have hu : lower ≤ upper := by rw [heq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
      have hr : rate lower - rate upper ≤ epsilon := by rw [heq]; exact step_rate hl he
      have hdiff : 0 ≤ rate lower - rate upper := sub_nonneg.mpr (rate_anti hl hu)
      have hmid : |(rate lower - rate upper) * base start| ≤ (rate lower - rate upper) * budget := by
        rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hbudget lower hl).le hdiff
      have hinc := hstep lower upper hl hu hr
      change |target start - rate lower * base start| ≤
        (1 - rate lower) * budget + epsilon * mass start at ih
      change |target finish - rate upper * base finish| ≤
        (1 - rate upper) * budget + epsilon * mass finish
      calc
        _ = |(target start - rate lower * base start) + (rate lower - rate upper) * base start +
            ((target finish - target start) - rate upper * (base finish - base start))| := by
          congr 1
          ring
        _ ≤ _ := by
          refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
            (add_le_add ih hmid)) hinc).trans ?_)
          dsimp only [finish, start]
          exact le_of_eq (by ring)
  obtain ⟨steps, hsteps⟩ := pow_unbounded_of_one_lt bound (show 1 < 1 + epsilon by linarith)
  have htop : bound ≤ grid steps := hsteps.le.trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hind := hinv steps
  have hend := hbudget (grid steps) (hgrid steps)
  dsimp only at hind
  rw [min_eq_left htop] at hind hend
  have hrate : 0 < rate (grid steps) := one_div_pos.mpr
    (Real.log_pos (by linarith [hgrid steps]))
  have hstrict := mul_lt_mul_of_pos_left hend hrate
  have htri := abs_sub_abs_le_abs_sub (target bound) (rate (grid steps) * base bound)
  rw [abs_mul, abs_of_pos hrate] at htri
  dsimp only [budget] at hind hstrict
  linarith

theorem select_endpoint (bound density : ℝ) (modulus residue : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ cutoff : ℝ, 3 ≤ cutoff ∧
      |logCount bound modulus residue - density * disk true bound| ≤
        |weightedCount (min bound cutoff) modulus residue - density * disk false (min bound cutoff)| +
        epsilon * (weightedCount bound modulus residue + |density| * disk false bound) := by
  refine geometric_select bound epsilon he
    (fun endpoint => weightedCount endpoint modulus residue - density * disk false endpoint)
    (fun endpoint => logCount endpoint modulus residue - density * disk true endpoint)
    (fun endpoint => weightedCount endpoint modulus residue + |density| * disk false endpoint) ?_ ?_
  · intro cutoff hc
    obtain ⟨hb, ht⟩ := counts_zero hc modulus residue
    simp [hb, ht, disk_zero _ hc]
  · intro lower upper hl hu hr start finish
    have hcount := sandwich_error (counts_sandwich bound modulus residue hl hu) hr
    have hdisk := sandwich_error (disk_sandwich bound hl hu) hr
    let countError := (logCount finish modulus residue - logCount start modulus residue) -
      rate upper * (weightedCount finish modulus residue - weightedCount start modulus residue)
    let diskError := (disk true finish - disk true start) - rate upper * (disk false finish - disk false start)
    calc
      _ = |countError - density * diskError| := by
        congr 1
        dsimp only [countError, diskError]
        ring
      _ ≤ |countError| + |density| * |diskError| := by
        rw [← abs_mul]
        exact abs_sub _ _
      _ ≤ _ := by
        apply (add_le_add hcount (mul_le_mul_of_nonneg_left hdisk (abs_nonneg density))).trans
        dsimp only [start, finish]
        exact le_of_eq (by ring)

theorem remove_log (scale power limit : ℝ) (moduli : Finset ℕ)
    (residues : ℕ → ℕ) (density endpoints : ℕ → ℝ)
    (hb : ∀ modulus ∈ moduli, 0 ≤ endpoints modulus ∧ endpoints modulus ≤ scale)
    (hh : ∀ cut : ℕ → ℝ, (∀ modulus ∈ moduli, 0 ≤ cut modulus ∧ cut modulus ≤ scale) →
      (∑ modulus ∈ moduli, weight power modulus *
        |weightedCount (cut modulus) modulus (residues modulus) -
          density modulus * disk false (cut modulus)|) ≤ limit) :
    (∑ modulus ∈ moduli, weight power modulus *
      |logCount (endpoints modulus) modulus (residues modulus) -
        density modulus * disk true (endpoints modulus)|) ≤ limit := by
  let mass (modulus : ℕ) := weightedCount (endpoints modulus) modulus (residues modulus) +
    |density modulus| * disk false (endpoints modulus)
  let total := ∑ modulus ∈ moduli, weight power modulus * mass modulus
  have ht : Tendsto (fun epsilon : ℝ => limit + epsilon * total) (𝓝[>] 0) (𝓝 limit) := by
    simpa using (tendsto_const_nhds (x := limit)).add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const total)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  change 0 < epsilon at he
  choose cutoff hcut hselected using fun modulus =>
    select_endpoint (endpoints modulus) (density modulus) modulus (residues modulus) he
  let cut := fun modulus => min (endpoints modulus) (cutoff modulus)
  have hbound : ∀ modulus ∈ moduli, 0 ≤ cut modulus ∧ cut modulus ≤ scale := by
    intro modulus hm
    exact ⟨le_min (hb modulus hm).1 (by linarith [hcut modulus]),
      (min_le_left _ _).trans (hb modulus hm).2⟩
  calc
    _ ≤ ∑ modulus ∈ moduli, weight power modulus *
        |weightedCount (cut modulus) modulus (residues modulus) -
          density modulus * disk false (cut modulus)| +
        ∑ modulus ∈ moduli, epsilon * (weight power modulus * mass modulus) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun modulus _ => ?_
      rw [mul_left_comm epsilon, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hselected modulus) (weight_nonneg power modulus)
    _ ≤ _ := by
      rw [← mul_sum]
      exact add_le_add_left (hh cut hbound) _

end

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes
