import Mathlib
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Estimates

namespace R06Model
open Filter Finset R06Cells
open TwinR06Terminal (I J)
open scoped Classical
noncomputable section

abbrev fineBox (N : ℕ) := Fin ((N - 1) / R06Cells.fine N + 1)

def fineCell (N m : ℕ) : fineBox N :=
  if h : m ∈ Ioc N (2 * N) then
    ⟨cell N (fine N) m, mem_range.mp (cell_mem (fine N) h)⟩
  else 0

namespace FineWalls

theorem in_piece {k m : ℕ} (hm : m ∈ block k) :
    m ∈ piece (scale k) (fine (scale k)) (fineCell (scale k) m).val := by
  apply (mem_piece_iff (fine_pos _)).mpr
  refine ⟨hm, ?_⟩
  simp only [fineCell, dite_eq_left (show m ∈ Ioc (scale k) (2 * scale k) from hm)]

theorem fine_dist {k m n : ℕ} (hm : m ∈ block k) (hn : n ∈ block k)
    (he : fineCell (scale k) n = fineCell (scale k) m) :
    m < n + fine (scale k) ∧ n < m + fine (scale k) := by
  have hn' := in_piece hn
  rw [he] at hn'
  exact piece_dist (in_piece hm) hn'

def lo (a : ℕ × ℕ) := left (scale a.1) (coarse (scale a.1)) a.2
def hi (a : ℕ × ℕ) := right (scale a.1) (coarse (scale a.1)) a.2

def walls (X t : ℕ) : Finset ℕ :=
  insert X (insert (2 * X) (insert (t - X) (insert (t - 2 * X)
    ((windowKeys coarse X).biUnion fun a => {t - lo a, t - hi a}))))

def Touch (N X t m : ℕ) : Prop :=
  ∃ b ∈ walls X t, m ≤ b + fine N + 2 ∧ b ≤ m + fine N + 2

def Away (N X t m : ℕ) : Prop :=
  ∀ b ∈ walls X t, m + fine N + 2 < b ∨ b + fine N + 2 < m

def bad (k X t : ℕ) : Finset (fineBox (scale k)) :=
  ((block k).filter (Touch (scale k) X t)).image (fineCell (scale k))

theorem away_of_mem {k X t m : ℕ} (hm : m ∈ block k)
    (hg : fineCell (scale k) m ∉ bad k X t) : Away (scale k) X t m := by
  intro b hb
  by_contra h
  apply hg
  apply mem_image_of_mem
  exact mem_filter.mpr ⟨hm, b, hb, by omega⟩

theorem walls_card {k X : ℕ} (hX : Near k X) (t : ℕ) :
    ((walls X t).card : ℝ) ≤ 52 * (scale k : ℝ) ^ (1 / 100 : ℝ) := by
  have hc : (walls X t).card ≤ (windowKeys coarse X).card * 2 + 4 := by
    unfold walls
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply card_biUnion_le_card_mul
    intro a _
    exact (card_insert_le _ _).trans (by simp)
  have hp : 0 < X := lt_of_lt_of_le (by decide : 0 < 2) hX.1
  have hx : (X : ℝ) ^ (1 / 100 : ℝ) ≤ 2 * (scale k : ℝ) ^ (1 / 100 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hX.2.1) (by norm_num)).trans
      (rpow_double_le (by norm_num))
  have h₁ : (1 : ℝ) ≤ scale k := by exact_mod_cast scale_pos k
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  linarith [coarse_keys_card hp, Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 1 / 100)]

theorem bad_card {k X : ℕ} (hX : Near k X) (t : ℕ) :
    (((block k).filter (fun m => fineCell (scale k) m ∈ bad k X t)).card : ℝ) ≤
      10000 * (scale k : ℝ) ^ (0.98 : ℝ) := by
  let N := scale k
  let r := 2 * fine N + 2
  have hs : ((block k).filter (fun m => fineCell (scale k) m ∈ bad k X t)) ⊆
      (walls X t).biUnion (fun b => Icc (b - r) (b + r)) := by
    intro m hm
    obtain ⟨hm, hbad⟩ := mem_filter.mp hm
    obtain ⟨p, hp, he⟩ := mem_image.mp hbad
    obtain ⟨hp, hw⟩ := mem_filter.mp hp
    obtain ⟨b, hb, h₁, h₂⟩ := hw
    have hd := fine_dist hm hp he
    refine mem_biUnion.mpr ⟨b, hb, mem_Icc.mpr ?_⟩
    dsimp only [r, N]
    omega
  have hc : ((walls X t).biUnion (fun b => Icc (b - r) (b + r))).card ≤
      (walls X t).card * (2 * r + 1) := by
    apply card_biUnion_le_card_mul
    intro b _
    rw [Nat.card_Icc]
    omega
  have hN : 0 < N := scale_pos k
  have hr : ((2 * r + 1 : ℕ) : ℝ) ≤ 9 * (N : ℝ) ^ (97 / 100 : ℝ) := by
    dsimp only [r]
    push_cast
    have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [fine_le hN, Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 97 / 100)]
  apply (Nat.cast_le.mpr ((card_le_card hs).trans hc)).trans
  rw [Nat.cast_mul]
  calc
    _ ≤ (52 * (N : ℝ) ^ (1 / 100 : ℝ)) * (9 * (N : ℝ) ^ (97 / 100 : ℝ)) :=
      mul_le_mul (walls_card hX t) hr (by positivity) (by positivity)
    _ = 468 * (N : ℝ) ^ (0.98 : ℝ) := by
      rw [show (0.98 : ℝ) = 1 / 100 + 97 / 100 by norm_num, Real.rpow_add (by positivity)]
      ring
    _ ≤ 10000 * (N : ℝ) ^ (0.98 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem window_iff {N X t m n : ℕ} (hf : Away N X t m)
    (hd : m < n + fine N ∧ n < m + fine N) :
    (m ∈ I X ∧ t - m ∈ I X) ↔ (n ∈ I X ∧ t - n ∈ I X) := by
  apply and_congr
  · have h₁ := hf X (by simp [walls])
    have h₂ := hf (2 * X) (by simp [walls])
    simp only [I, mem_Ioc]
    omega
  · have h₁ := hf (t - X) (by simp [walls])
    have h₂ := hf (t - 2 * X) (by simp [walls])
    simp only [I, mem_Ioc]
    omega

set_option maxHeartbeats 600000 in
theorem key_eq {N X t m : ℕ} (hX : 6 ≤ X) (hr : t - m ∈ I X) (hf : Away N X t m)
    (u : ℕ) (hu : u ≤ t - m + fine N + 2 ∧ t - m ≤ u + fine N + 2) :
    coarseKey u = coarseKey (t - m) := by
  let a := coarseKey (t - m)
  have ha : a ∈ windowKeys coarse X := key_mem coarse (X := X) (by omega) hr
  have hm := (mem_Ioc.mp hr).1
  have hp : t - m ∈ piece (scale a.1) (coarse (scale a.1)) a.2 :=
    (mem_key_piece_iff coarse_pos).mpr ⟨by omega, rfl⟩
  have hb : lo a < t - m ∧ t - m ≤ hi a := mem_Ioc.mp hp
  have hl : lo a < u := by
    have hw : t - lo a ∈ walls X t := by
      unfold walls
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      exact mem_biUnion.mpr ⟨a, ha, by simp⟩
    have := hf _ hw
    omega
  have hh : u ≤ hi a := by
    have hw : t - hi a ∈ walls X t := by
      unfold walls
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      exact mem_biUnion.mpr ⟨a, ha, by simp⟩
    have := hf _ hw
    omega
  have hu' : u ∈ piece (scale a.1) (coarse (scale a.1)) a.2 := mem_Ioc.mpr ⟨hl, hh⟩
  exact ((mem_key_piece_iff coarse_pos).mp hu').2

theorem power_lower {k : ℕ} (hk : 50 ≤ k) : (2 : ℝ) ≤ (scale k : ℝ) ^ (2 / 100 : ℝ) := by
  have h : (2 : ℝ) ^ (50 : ℕ) ≤ (scale k : ℝ) := by
    exact_mod_cast (show 2 ^ 50 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
  calc
    (2 : ℝ) = ((2 : ℝ) ^ (50 : ℕ)) ^ (2 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem log_diff {N u v : ℕ} (hN : 0 < N) (hp : (2 : ℝ) ≤ (N : ℝ) ^ (2 / 100 : ℝ))
    (hu : N ≤ 2 * u) (hv : N ≤ 2 * v) (hd : u ≤ v + fine N) :
    Real.log u - Real.log v ≤ (N : ℝ) ^ (-(1 / 100) : ℝ) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hv' : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hf : (fine N : ℝ) ≤ (N : ℝ) ^ (-(1 / 100) : ℝ) * v := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
    calc
      2 * (fine N : ℝ) ≤ (N : ℝ) ^ (2 / 100 : ℝ) * (N : ℝ) ^ (97 / 100 : ℝ) :=
        mul_le_mul hp (fine_le hN) (by positivity) (by positivity)
      _ = (N : ℝ) ^ (-(1 / 100) : ℝ) * N := by
        rw [← Real.rpow_add (by positivity),
          show (2 / 100 : ℝ) + 97 / 100 = -(1 / 100) + 1 by norm_num,
          Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ (-(1 / 100) : ℝ) * (2 * (v : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity)
      _ = _ := by ring
  rw [← Real.log_div hu'.ne' hv'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hu' hv')).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hv']
  have hd' : (u : ℝ) ≤ v + (fine N : ℝ) := by exact_mod_cast hd
  linarith only [hd', hf]

end FineWalls

set_option maxHeartbeats 600000 in
theorem good_cells : ∀ᶠ k : ℕ in atTop, ∀ X t, Near k X → t ∈ J X →
    let N := scale k
    ∃ bad : Finset (fineBox N),
      (((block k).filter (fun m => fineCell N m ∈ bad)).card : ℝ) ≤
        10000 * (N : ℝ) ^ (0.98 : ℝ) ∧
      ∀ m ∈ block k, fineCell N m ∉ bad → ∀ n ∈ block k, fineCell N n = fineCell N m →
        ((m ∈ I X ∧ t - m ∈ I X) ↔ (n ∈ I X ∧ t - n ∈ I X)) ∧
        (m ∈ I X → t - m ∈ I X → 6 < t - m ∧
          coarseKey (t - m) = coarseKey (t - n) ∧
          coarseKey (t - m - 2) = coarseKey (t - m) ∧
          coarseKey (t - m + 2) = coarseKey (t - m) ∧
          |Real.log (t - m : ℕ) - Real.log (t - n : ℕ)| ≤ (N : ℝ) ^ (-(1 / 100) : ℝ)) := by
  filter_upwards [eventually_ge_atTop (50 : ℕ)] with k hk
  intro X t hX _
  refine ⟨FineWalls.bad k X t, FineWalls.bad_card hX t, ?_⟩
  intro m hm hg n hn he
  have hf := FineWalls.away_of_mem hm hg
  have hd := FineWalls.fine_dist hm hn he
  have hw := FineWalls.window_iff hf hd
  refine ⟨hw, ?_⟩
  intro hmi hr
  have hr' := (hw.mp ⟨hmi, hr⟩).2
  have hm' := (mem_Ioc.mp hr).1
  have hn' := (mem_Ioc.mp hr').1
  have hNX := hX.2.2
  have hx : 6 ≤ X := by
    have hs : 2 ^ 4 ≤ scale k := Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ k)
    omega
  have hs := FineWalls.key_eq hx hr hf
  refine ⟨by omega, (hs (t - n) (by omega)).symm, hs (t - m - 2) (by omega),
    hs (t - m + 2) (by omega), ?_⟩
  have hu : scale k ≤ 2 * (t - m) := by omega
  have hv : scale k ≤ 2 * (t - n) := by omega
  have hp := FineWalls.power_lower hk
  have hl := FineWalls.log_diff (scale_pos k) hp hv hu (by omega)
  rw [abs_le]
  exact ⟨by linarith only [hl], FineWalls.log_diff (scale_pos k) hp hu hv (by omega)⟩

end
end R06Model

namespace R06Model
open Filter R06Cells Ref06Edges
open TwinR06Terminal (I)
open scoped Classical
noncomputable section

namespace BgPatterns
open TwinR06Trunc (rough)

def allowed (j : ℕ) : Prop := j = 1 ∨ j = 5

def sideCoef (i : Label) (j : ℕ) : ℝ := if allowed j ∧ side j i then 1 else 0

def pairCoef (i : Label) (j : ℕ) : ℝ :=
  if allowed j ∧ Star i then 1 / 2 - sideCoef i j else 0

theorem coef_bounds (i : Label) (j : ℕ) : |sideCoef i j| ≤ 1 ∧ |pairCoef i j| ≤ 1 := by
  unfold pairCoef sideCoef
  split_ifs <;> norm_num

theorem eval_G (a : Family) (X y : ℕ) :
    G a X y = selection mask y (tag a (start y)) * f (I X) mask y :=
  g_local (I X) mask (tag a) y

theorem idx_eq {m n : ℕ} (h : coarseKey m = coarseKey n) : idx m = idx n :=
  congrArg Prod.fst h

theorem tag_eq (a : Family) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : coarseKey m = coarseKey n) : tag a m = tag a n := by
  have hi := idx_eq h
  have hc : cell (scale (idx m)) (coarse (scale (idx m))) m =
      cell (scale (idx n)) (coarse (scale (idx n))) n := congrArg Prod.snd h
  have hm' : m ∈ block (idx n) := mem_block_iff.mpr ⟨hm, hi⟩
  unfold tag
  rw [hi] at hc ⊢
  apply congrArg (a (idx n))
  apply Subtype.ext
  simpa only [box, dif_pos hm', dif_pos (mem_own_block hn)] using hc

theorem mask_iff {r n : ℕ} (hn : 3 < n) (hj : allowed (n % 6))
    (hk : coarseKey r = coarseKey n) (hs : coarseKey (start n) = coarseKey n)
    (ht : coarseKey (start n + 2) = coarseKey n) :
    n ∈ mask ↔ Nat.Coprime (R06Rough.prim (scale (idx r))) n := by
  have h6 : Nat.Coprime n 6 := by
    apply Nat.coprime_comm.mpr
    change Nat.gcd 6 n = 1
    rw [Nat.gcd_rec]
    rcases hj with h | h <;> rw [h] <;> decide
  rw [idx_eq hk]
  exact ⟨fun h => h.2.2.2.2.symm, fun h => ⟨hn, h6, hs, ht, h.symm⟩⟩

theorem pair_mask {r m : ℕ} (hm : 3 < m) (h5 : m % 6 = 5)
    (hk : coarseKey r = coarseKey m) (hp : coarseKey (m + 2) = coarseKey m) :
    (m ∈ mask ↔ Nat.Coprime (R06Rough.prim (scale (idx r))) m) ∧
    (m + 2 ∈ mask ↔ Nat.Coprime (R06Rough.prim (scale (idx r))) (m + 2)) := by
  obtain ⟨hs, ht, _⟩ := start_pair h5
  refine ⟨mask_iff hm (Or.inr h5) hk ?_ ?_,
    mask_iff (by omega) (Or.inl (by omega)) (hk.trans hp.symm) ?_ ?_⟩
  · rw [hs]
  · rw [hs, hp]
  · rw [ht, hp]
  · rw [ht]

theorem expand_pair {X y z P : ℕ} (i : Label) (hy : y ∈ I X) (hj : allowed (y % 6))
    (hp : y ∈ mask ↔ Nat.Coprime P y) (hq : z ∈ mask ↔ Nat.Coprime P z)
    (he : Eligible mask (start y) ↔ y ∈ mask ∧ z ∈ mask) :
    selection mask y i * f (I X) mask y = Real.log y *
      (sideCoef i (y % 6) * rough P y + pairCoef i (y % 6) * (rough P y * rough P z)) := by
  have hs : side (y % 6) i ↔ side y i := by simp only [side, Nat.mod_mod]
  simp only [selection, f, pairCoef, sideCoef, hj, hs, he, hy, true_and, rough, ← hp, ← hq]
  by_cases h : y ∈ mask
  · by_cases hz : z ∈ mask <;> by_cases hi : Star i <;> simp [h, hz, hi] <;> ring
  · simp [h]

end BgPatterns
open BgPatterns

theorem bg_bound (a : Family) (X y : ℕ) : |G a X y| ≤ Real.log y := by
  have h := Real.log_natCast_nonneg y
  rw [eval_G]
  unfold selection f
  split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> linarith only [h]

theorem bg_zero (a : Family) (X y : ℕ) (h : y ∉ I X) : G a X y = 0 := by
  rw [eval_G]
  simp [f, h]

theorem bg_pattern : ∀ᶠ X : ℕ in atTop, ∀ a : Family, ∀ r ∈ I X, 6 < r →
    ∃ c d : ℕ → ℝ, (∀ j, |c j| ≤ 1 ∧ |d j| ≤ 1) ∧ ∀ y ∈ I X, 6 < y →
      coarseKey r = coarseKey y → coarseKey (y - 2) = coarseKey y →
      coarseKey (y + 2) = coarseKey y →
      G a X y = Real.log y * (c (y % 6) * TwinR06Trunc.rough (R06Rough.prim (scale (idx r))) y +
        d (y % 6) * R06SpanApprox.pattern (R06Rough.prim (scale (idx r)))
          (R06Rough.prim (scale (idx r))) (if y % 6 = 5 then (2 : ℤ) else -2) y) := by
  apply Filter.Eventually.of_forall
  intro X a r _ hr
  refine ⟨sideCoef (tag a r), pairCoef (tag a r), coef_bounds _, ?_⟩
  intro y hy hy6 hk hm hp
  rw [eval_G]
  by_cases hj : allowed (y % 6)
  · by_cases h5 : y % 6 = 5
    · obtain ⟨hl, hu⟩ := pair_mask (by omega) h5 hk hp
      have ht := tag_eq a (show 2 ≤ y by omega) (show 2 ≤ r by omega) hk.symm
      have hs := (start_pair h5).1
      rw [hs, ht, if_pos h5, R06SpanApprox.plus_pattern]
      apply expand_pair _ hy hj hl hu
      simp [Eligible, hs, h5]
    · have hm5 : (y - 2) % 6 = 5 := by rcases hj with h | h <;> omega
      have he : y - 2 + 2 = y := Nat.sub_add_cancel (by omega)
      have hk' := hk.trans hm.symm
      have hp' : coarseKey (y - 2 + 2) = coarseKey (y - 2) := by rw [he, hm]
      obtain ⟨hl, hu⟩ := pair_mask (by omega) hm5 hk' hp'
      rw [he] at hu
      have ht := tag_eq a (show 2 ≤ y - 2 by omega) (show 2 ≤ r by omega) hk'.symm
      have hs : start y = y - 2 := by simp [start, h5]
      rw [hs, ht, if_neg h5, R06SpanApprox.minus_pattern]
      apply expand_pair _ hy hj hu hl
      simp [Eligible, hs, hm5, he, and_comm]
  · have hn : y ∉ mask := fun h => hj (residue (R := mask) (fun _ t => ⟨t.1, t.2.1⟩) h)
    simp [f, hn, pairCoef, sideCoef, hj]

end
end R06Model

namespace R06Model
open Filter Finset Real
noncomputable section

def truncR (N : ℕ) := ((4 * N : ℕ) : ℝ) ^ (1 / 100 : ℝ)
def truncD (N : ℕ) := ⌈6 * truncR N ^ 2⌉₊

namespace ApproxBudget

set_option maxHeartbeats 600000 in
theorem dim_bound {N : ℕ} (hN : 0 < N) (hR : 1 ≤ truncR N)
    (hpow : 4704 ≤ (N : ℝ) ^ (0.01 : ℝ)) :
    (((N - 1) / R06Cells.fine N + 1 : ℕ) : ℝ) * (truncD N : ℝ) ^ 2 ≤
      (N : ℝ) ^ (0.08 : ℝ) / 8 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hD : (truncD N : ℝ) ≤ 7 * truncR N ^ 2 := by
    unfold truncD
    have hs : 1 ≤ truncR N ^ 2 := one_le_pow₀ hR
    linarith only [hs, Nat.ceil_lt_add_one (show 0 ≤ 6 * truncR N ^ 2 by positivity)]
  have hR4 : truncR N ^ 4 ≤ 4 * (N : ℝ) ^ (0.04 : ℝ) := by
    unfold truncR
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ ((4 * N : ℕ) : ℝ)),
      show (1 / 100 : ℝ) * ((4 : ℕ) : ℝ) = 0.04 by norm_num, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) hn.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 4) (show (0.04 : ℝ) ≤ 1 by norm_num)
  have hc := R06Cells.fine_cells_card hN
  rw [R06Cells.cells, Finset.card_range] at hc
  calc
    _ ≤ 3 * (N : ℝ) ^ (3 / 100 : ℝ) * (7 * truncR N ^ 2) ^ 2 :=
      mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2) (by positivity) (by positivity)
    _ = 147 * (N : ℝ) ^ (3 / 100 : ℝ) * truncR N ^ 4 := by ring
    _ ≤ 147 * (N : ℝ) ^ (3 / 100 : ℝ) * (4 * (N : ℝ) ^ (0.04 : ℝ)) :=
      mul_le_mul_of_nonneg_left hR4 (by positivity)
    _ = 4704 * ((N : ℝ) ^ (3 / 100 : ℝ) * (N : ℝ) ^ (0.04 : ℝ)) / 8 := by ring
    _ ≤ (N : ℝ) ^ (0.01 : ℝ) * ((N : ℝ) ^ (3 / 100 : ℝ) * (N : ℝ) ^ (0.04 : ℝ)) / 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_add hn, ← Real.rpow_add hn,
        show (0.01 : ℝ) + (3 / 100 + 0.04) = 0.08 by norm_num]

set_option maxHeartbeats 600000 in
theorem tail_window : ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ 4 * M → M ≤ 4 * N →
    R06SpanApprox.divTail (R06Rough.prim M) (truncR N) ≤ 1 / (log N) ^ 12 := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((R06Rankin.rankin_uniform ((13 : ℕ) : ℝ)).and
    (R06Growth.logTop.eventually_ge_atTop (2 ^ 12)))
  filter_upwards [eventually_ge_atTop (4 * m), eventually_gt_atTop (1 : ℕ)] with N hn hN
  intro M hl hu
  obtain ⟨ht, hM⟩ := hm M (by omega)
  have hmp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hnp : 0 < log N := Real.log_pos (by exact_mod_cast hN)
  have hL : (2 : ℝ) ^ 12 ≤ log M := hM
  have hLM : log N ≤ 2 * log M := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < N)
      (show (N : ℝ) ≤ 4 * M by exact_mod_cast hl)
    rw [Real.log_mul (by norm_num) hmp.ne'] at h
    linarith only [h, hL, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hpow : log N ^ 12 ≤ log M ^ 13 := by
    calc
      _ ≤ (2 * log M) ^ 12 := pow_le_pow_left₀ hnp.le hLM _
      _ = 2 ^ 12 * log M ^ 12 := mul_pow _ _ _
      _ ≤ log M * log M ^ 12 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := (pow_succ' (log M) 12).symm
  have ha : (M : ℝ) ^ (1 / 100 : ℝ) ≤ truncR N :=
    Real.rpow_le_rpow hmp.le (Nat.cast_le.mpr hu) (by norm_num)
  have ht' : R06SpanApprox.divTail (R06Rough.prim M) ((M : ℝ) ^ (1 / 100 : ℝ)) ≤
      1 / (log M) ^ ((13 : ℕ) : ℝ) := by
    refine ht (R06Rough.sieve M) (R06Rough.sieve_prime M) ?_
    intro p hp
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp (mem_filter.mp hp).1).2
  rw [Real.rpow_natCast] at ht'
  refine le_trans ?_ (ht'.trans (one_div_le_one_div_of_le (pow_pos hnp 12) hpow))
  unfold R06SpanApprox.divTail
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  exact mem_filter.mpr ⟨(mem_filter.mp hd).1, ha.trans_lt (mem_filter.mp hd).2⟩

set_option maxHeartbeats 600000 in
theorem error_bound {x L : ℝ} (hx : 0 < x) (hL : 1000 ≤ L)
    (hlog : L ^ 12 ≤ x ^ (0.02 : ℝ)) :
    720 * (2 : ℝ) ^ 2 * 12 ^ 2 * L ^ 4 *
      (10000 * x ^ (0.98 : ℝ) + x ^ (1 - 2 / 100 : ℝ) + x * (2 / L ^ 12)) ≤ x / L ^ 4 := by
  have hp : 0 < L := by linarith only [hL]
  have hA : x ^ (0.98 : ℝ) ≤ x / L ^ 12 := by
    apply (le_div_iff₀ (by positivity : 0 < L ^ 12)).mpr
    calc
      _ ≤ x ^ (0.98 : ℝ) * x ^ (0.02 : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = x := by rw [← Real.rpow_add hx, show (0.98 : ℝ) + 0.02 = 1 by norm_num, Real.rpow_one]
  have hB : 10000 * x ^ (0.98 : ℝ) + x ^ (1 - 2 / 100 : ℝ) + x * (2 / L ^ 12) ≤
      10003 * (x / L ^ 12) := by
    rw [show (1 - 2 / 100 : ℝ) = 0.98 by norm_num, show x * (2 / L ^ 12) = 2 * (x / L ^ 12) by ring]
    linarith only [hA]
  have hC : 720 * (2 : ℝ) ^ 2 * 12 ^ 2 * 10003 ≤ L ^ 4 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hL 4)
    norm_num
  calc
    _ ≤ 720 * (2 : ℝ) ^ 2 * 12 ^ 2 * L ^ 4 * (10003 * (x / L ^ 12)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (720 * (2 : ℝ) ^ 2 * 12 ^ 2 * 10003) * (L ^ 4 * (x / L ^ 12)) := by ring
    _ ≤ L ^ 4 * (L ^ 4 * (x / L ^ 12)) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by field_simp

end ApproxBudget

theorem approx_budget : ∀ᶠ N : ℕ in atTop,
    1 ≤ truncR N ∧ 6 * truncR N ^ 2 ≤ (truncD N : ℝ) ∧
    (((N - 1) / R06Cells.fine N + 1 : ℕ) : ℝ) * (truncD N : ℝ) ^ 2 ≤
      (N : ℝ) ^ (0.08 : ℝ) / 8 ∧
    (∀ M : ℕ, N ≤ 4 * M → M ≤ 4 * N →
      R06SpanApprox.divTail (R06Rough.prim M) (truncR N) ≤ 1 / (Real.log N) ^ 12) ∧
    720 * (2 : ℝ) ^ 2 * 12 ^ 2 * Real.log N ^ 4 *
      (10000 * (N : ℝ) ^ (0.98 : ℝ) + (N : ℝ) ^ (1 - 2 / 100 : ℝ) +
        (N : ℝ) * (2 / Real.log N ^ 12)) ≤ (N : ℝ) / (Real.log N) ^ 4 := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in atTop, 4704 ≤ (N : ℝ) ^ (0.01 : ℝ) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.01 by norm_num)).comp hcast).eventually_ge_atTop _
  have hlog : ∀ᶠ N : ℕ in atTop, ‖(log N) ^ ((12 : ℕ) : ℝ)‖ ≤ ‖(N : ℝ) ^ (0.02 : ℝ)‖ :=
    hcast.eventually (isLittleO_log_rpow_rpow_atTop ((12 : ℕ) : ℝ)
      (show (0 : ℝ) < 0.02 by norm_num)).eventuallyLE
  filter_upwards [eventually_gt_atTop (0 : ℕ), hpow, ApproxBudget.tail_window,
    R06Growth.logTop.eventually_ge_atTop 1000, hlog] with N hN hP hT hl hL
  have hR : 1 ≤ truncR N := by
    unfold truncR
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 4 * N by omega)) (by norm_num)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hL
  exact ⟨hR, Nat.le_ceil _, ApproxBudget.dim_bound hN hR hP, hT,
    ApproxBudget.error_bound (Nat.cast_pos.mpr hN) hl hL⟩

end
end R06Model

namespace R06Model
open Filter Finset Real R06Cells R06SpanApprox
open TwinR06Terminal (I J)
open scoped Classical
noncomputable section

namespace FullApprox

abbrev Slot := ℕ × Fin 3

def slots (X : ℕ) : Finset Slot := (blocks X).product univ

def modulus (q : Slot) := R06Rough.prim (scale q.1)

def offset (q : Slot) : ℤ := if q.2 = 0 then 0 else if q.2 = 1 then 2 else -2

def twinSlot (b r : ℕ) : Slot := (b, if r = 5 then 1 else 2)

def coeff (b t : ℕ) (c d : ℕ → ℝ) (q : Slot) (j : ℕ) : ℝ :=
  (if (b, 0) = q then c ((t + 6 - j) % 6) else 0) +
  (if twinSlot b ((t + 6 - j) % 6) = q then d ((t + 6 - j) % 6) else 0)

theorem coeff_bound {c d : ℕ → ℝ} (hb : ∀ j, |c j| ≤ 1 ∧ |d j| ≤ 1)
    (b t : ℕ) (q : Slot) (j : ℕ) : |coeff b t c d q j| ≤ 2 := by
  let r := (t + 6 - j) % 6
  have h₁ : |if (b, 0) = q then c r else 0| ≤ 1 := by
    split
    · exact (hb r).1
    · norm_num
  have h₂ : |if twinSlot b r = q then d r else 0| ≤ 1 := by
    split
    · exact (hb r).2
    · norm_num
  unfold coeff
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

theorem spike (s : Finset Slot) (f : Slot → ℝ) (p : Slot) (hp : p ∈ s) (v : ℝ) :
    (∑ q ∈ s, (if p = q then v else 0) * f q) = v * f p := by
  rw [sum_eq_single_of_mem p hp]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]

theorem diag_pattern (P y : ℕ) : pattern P P 0 y = TwinR06Trunc.rough P y := by
  rw [pattern, show shift 0 y = y by unfold shift; omega]
  unfold TwinR06Trunc.rough
  split <;> simp

theorem coeff_sum {X b t m : ℕ} (hb : b ∈ blocks X) (hm : m < t) (c d : ℕ → ℝ) :
    (∑ q ∈ slots X, coeff b t c d q (m % 6) * pattern (modulus q) (modulus q) (offset q) (t - m)) =
      c ((t - m) % 6) * TwinR06Trunc.rough (R06Rough.prim (scale b)) (t - m) +
      d ((t - m) % 6) * pattern (R06Rough.prim (scale b)) (R06Rough.prim (scale b))
        (if (t - m) % 6 = 5 then (2 : ℤ) else -2) (t - m) := by
  have he : (t + 6 - m % 6) % 6 = (t - m) % 6 := by omega
  have h₀ : (b, 0) ∈ slots X := mem_product.mpr ⟨hb, mem_univ _⟩
  have h₁ : twinSlot b ((t - m) % 6) ∈ slots X := mem_product.mpr ⟨hb, mem_univ _⟩
  have hz : offset (twinSlot b ((t - m) % 6)) =
      if (t - m) % 6 = 5 then (2 : ℤ) else -2 := by
    by_cases h : (t - m) % 6 = 5 <;> norm_num [offset, twinSlot, h]
  simp only [coeff, he, add_mul, sum_add_distrib]
  rw [spike _ _ _ h₀, spike _ _ _ h₁, hz, show offset (b, 0) = 0 from rfl, diag_pattern]
  <;> rfl

theorem offset_bounds (q : Slot) : -2 ≤ offset q ∧ offset q ≤ 2 := by
  unfold offset
  split_ifs <;> norm_num

theorem slot_bounds (q : Slot) : 1 ≤ modulus q ∧ 1 ≤ modulus q ∧ offset q ≤ 2 := by
  have hp : 0 < modulus q := by
    unfold modulus R06Rough.prim
    exact prod_pos fun p hp => (R06Rough.sieve_prime _ p hp).pos
  exact ⟨hp, hp, (offset_bounds q).2⟩

theorem slot_count (X : ℕ) : ((slots X).card : ℝ) ≤ 12 := by
  norm_num [slots, card_product, blocks_card]

theorem slot_tail {k X : ℕ} (hX : Near k X)
    (hT : ∀ M : ℕ, scale k ≤ 4 * M → M ≤ 4 * scale k →
      divTail (R06Rough.prim M) (truncR (scale k)) ≤ 1 / log (scale k) ^ 12)
    (q : Slot) (hq : q ∈ slots X) :
    divTail (modulus q) (truncR (scale k)) + divTail (modulus q) (truncR (scale k)) ≤
      2 / log (scale k) ^ 12 := by
  obtain ⟨hX₀, hXN, hNX⟩ := hX
  obtain ⟨_, hl, hu⟩ := scale_bounds (X := X) (k := q.1) (by omega) (mem_product.mp hq).1
  have h := hT (scale q.1) (by omega) (by omega)
  exact (add_le_add h h).trans (le_of_eq (by ring))

def cut (a : Family) (k : ℕ) (bad : Finset (fineBox (scale k))) : Finset ↥(W a k) :=
  univ.filter (fun m : ↥(W a k) => fineCell (scale k) m.val ∈ bad)

theorem cut_card (a : Family) (k : ℕ) (bad : Finset (fineBox (scale k))) :
    ((cut a k bad).card : ℝ) ≤
      (((block k).filter (fun m => fineCell (scale k) m ∈ bad)).card : ℝ) := by
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun m : ↥(W a k) => m.val) ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp m.property).1, (mem_filter.mp hm).2⟩
  · intro m _ n _ he
    exact Subtype.ext he

theorem row_off {a : Family} {k X t : ℕ} (m : ↥(W a k))
    (h : ¬ (m.val ∈ I X ∧ t - m.val ∈ I X)) : Row a k X t m = 0 := by
  by_cases hm : m.val ∈ I X
  · have hn : t - m.val ∉ I X := fun hn => h ⟨hm, hn⟩
    rw [Row, bg_zero a X _ hn, mul_zero]
  · simp [Row, R06Edits.logSite, hm]

theorem row_bound {a : Family} {k X t : ℕ} (hN : 8 ≤ scale k) (hX : Near k X)
    (m : ↥(W a k)) : |Row a k X t m| ≤ 4 * (2 : ℝ) * log (scale k) ^ 2 := by
  have hL : 0 ≤ 2 * log (scale k) := mul_nonneg (by norm_num) (log_natCast_nonneg _)
  have hlog (n : ℕ) (hn : n ∈ I X) : |log n| ≤ 2 * log (scale k) := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    have hx := hX.2.1
    have hn₂ : n ≤ scale k ^ 2 := (show n ≤ 8 * scale k by omega).trans
      (by rw [sq]; exact Nat.mul_le_mul_right _ hN)
    rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
    have h := Real.log_le_log (Nat.cast_pos.mpr (show 0 < n by omega))
      (show (n : ℝ) ≤ (scale k : ℝ) ^ 2 by exact_mod_cast hn₂)
    simpa using h
  have hs := R06Edits.logSite_bound hL hlog 0 m.val
  have hg : |G a X (t - m.val : ℕ)| ≤ 2 * log (scale k) := by
    by_cases hm : t - m.val ∈ I X
    · exact (bg_bound a X _).trans ((le_abs_self _).trans (hlog _ hm))
    · rw [bg_zero a X _ hm, abs_zero]
      exact hL
  rw [Row, abs_mul]
  apply (mul_le_mul hs hg (abs_nonneg _) hL).trans
  nlinarith only [sq_nonneg (log (scale k))]

def Regular (k X t : ℕ) (bad : Finset (fineBox (scale k))) : Prop :=
  ∀ m ∈ block k, fineCell (scale k) m ∉ bad → ∀ n ∈ block k,
    fineCell (scale k) n = fineCell (scale k) m →
    ((m ∈ I X ∧ t - m ∈ I X) ↔ (n ∈ I X ∧ t - n ∈ I X)) ∧
    (m ∈ I X → t - m ∈ I X → 6 < t - m ∧
      coarseKey (t - m) = coarseKey (t - n) ∧
      coarseKey (t - m - 2) = coarseKey (t - m) ∧
      coarseKey (t - m + 2) = coarseKey (t - m) ∧
      |log (t - m : ℕ) - log (t - n : ℕ)| ≤ (scale k : ℝ) ^ (-(1 / 100) : ℝ))

def PatternAt (a : Family) (X : ℕ) : Prop :=
  ∀ r ∈ I X, 6 < r → ∃ c d : ℕ → ℝ, (∀ j, |c j| ≤ 1 ∧ |d j| ≤ 1) ∧
    ∀ y ∈ I X, 6 < y → coarseKey r = coarseKey y → coarseKey (y - 2) = coarseKey y →
      coarseKey (y + 2) = coarseKey y →
      G a X y = log y * (c (y % 6) * TwinR06Trunc.rough (R06Rough.prim (scale (idx r))) y +
        d (y % 6) * pattern (R06Rough.prim (scale (idx r))) (R06Rough.prim (scale (idx r)))
          (if y % 6 = 5 then (2 : ℤ) else -2) y)

def Fits (a : Family) (k X t : ℕ) (bad : Finset (fineBox (scale k)))
    (j : fineBox (scale k)) (u : Slot → ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ m : ↥(W a k), fineCell (scale k) m.val = j →
    (∀ q : Slot, u q (m.val % 6) ≠ 0 → m ∉ cut a k bad ∧ m.val < t ∧
      1 ≤ shift (offset q) (t - m.val) ∧ |u q (m.val % 6)| ≤ 2 ∧
      |log (t - m.val : ℕ) - v| ≤ (scale k : ℝ) ^ (-(1 / 100) : ℝ)) ∧
    (m ∉ cut a k bad → Row a k X t m = log m.val * log (t - m.val : ℕ) *
      ∑ q ∈ slots X, u q (m.val % 6) * pattern (modulus q) (modulus q) (offset q) (t - m.val))

set_option maxHeartbeats 800000 in
theorem fit_cell {a : Family} {k X t : ℕ} {bad : Finset (fineBox (scale k))}
    (hc : Regular k X t bad) (hp : PatternAt a X) (j : fineBox (scale k)) :
    ∃ u v, Fits a k X t bad j u v := by
  by_cases hs : ∃ n ∈ block k, fineCell (scale k) n = j ∧ j ∉ bad ∧ n ∈ I X ∧ t - n ∈ I X
  · obtain ⟨n, hn, hnj, hj, hx, hy⟩ := hs
    have hg : fineCell (scale k) n ∉ bad := by rwa [hnj]
    have hr := ((hc n hn hg n hn rfl).2 hx hy).1
    obtain ⟨c, d, hb, hform⟩ := hp (t - n) hy hr
    have hx' := mem_Ioc.mp hx
    have hi := idx_mem_blocks (X := X) (n := t - n) (by omega) hy
    refine ⟨coeff (idx (t - n)) t c d, log (t - n : ℕ), ?_⟩
    intro m hcell
    have hm : m.val ∈ block k := (mem_filter.mp m.property).1
    have hmg : fineCell (scale k) m.val ∉ bad := by rwa [hcell]
    have hmn := hc m.val hm hmg n hn (hnj.trans hcell.symm)
    obtain ⟨hmi, hyi⟩ := hmn.1.mpr ⟨hx, hy⟩
    obtain ⟨hy6, heq, hminus, hplus, hlog⟩ := hmn.2 hmi hyi
    have hmt : m.val < t := by omega
    constructor
    · intro q _
      refine ⟨?_, hmt, ?_, coeff_bound hb _ _ _ _, hlog⟩
      · simp [cut, hmg]
      · have hq := (offset_bounds q).1
        unfold shift
        omega
    · intro _
      have hG := hform _ hyi hy6 heq.symm hminus hplus
      rw [Row, R06Edits.logSite, Nat.add_zero, ite_eq_left hmi, hG, coeff_sum hi hmt]
      exact (mul_assoc _ _ _).symm
  · refine ⟨fun _ _ => 0, 0, ?_⟩
    intro m hcell
    constructor
    · intro q hq
      exact (hq rfl).elim
    · intro hmc
      have hj : j ∉ bad := by simpa only [cut, mem_filter, mem_univ, true_and, hcell] using hmc
      have hnot : ¬ (m.val ∈ I X ∧ t - m.val ∈ I X) :=
        fun h => hs ⟨m.val, (mem_filter.mp m.property).1, hcell, hj, h⟩
      simp [row_off m hnot]

theorem fit_all {a : Family} {k X t : ℕ} {bad : Finset (fineBox (scale k))}
    (hc : Regular k X t bad) (hp : PatternAt a X) :
    ∃ (c : Slot → fineBox (scale k) → ℕ → ℝ) (l : fineBox (scale k) → ℝ),
      Active (W a k) (fineCell (scale k)) (cut a k bad) (scale k) t 2 (slots X) offset c l ∧
      Agrees (W a k) (fineCell (scale k)) (cut a k bad) t (slots X) modulus modulus offset c
        (Row a k X t) := by
  choose u v huv using fit_cell hc hp
  exact ⟨fun q j => u j q, v, fun q _ m => (huv _ m rfl).1 q, fun m => (huv _ m rfl).2⟩

theorem scale_large (k : ℕ) : k < scale k := by
  induction k with
  | zero => exact scale_pos 0
  | succ k h => rw [scale_succ]; omega

end FullApprox
open FullApprox

set_option maxHeartbeats 800000 in
theorem all_approx (a : Family) : ∀ᶠ k : ℕ in atTop, Approx a k := by
  obtain ⟨n, hpat⟩ := eventually_atTop.mp bg_pattern
  obtain ⟨b, hbud⟩ := eventually_atTop.mp approx_budget
  filter_upwards [good_cells, eventually_ge_atTop (b + 2 * n + 8)] with k hg hk
  have hs := scale_large k
  have hN : 8 ≤ scale k := by omega
  obtain ⟨hR, hD, hdim, htail, herr⟩ := hbud (scale k) (by omega)
  refine ⟨R06Span.E (W a k) (truncD (scale k)) (fineCell (scale k)) (fun m => log m), ?_, ?_⟩
  · have h := R06Span.finrank_le (W a k) (truncD (scale k)) (fineCell (scale k)) (fun m => log m)
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hdim
  intro X t hX ht
  obtain ⟨bad, hbad, hc⟩ := hg X t hX ht
  have hNX := hX.2.2
  have hp : PatternAt a X := hpat X (by omega) a
  obtain ⟨c, l, ha, hf⟩ := fit_all (k := k) (t := t) (bad := bad) hc hp
  have hw : W a k ⊆ Icc 1 (2 * scale k) := by
    intro m hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (show m ∈ block k from (mem_filter.mp hm).1)
    exact mem_Icc.mpr ⟨by omega, hu⟩
  have htt : t ≤ 8 * scale k := by
    have ht' := (mem_Ioc.mp ht).2
    have := hX.2.1
    omega
  have hb : ∀ m ∈ cut a k bad, |Row a k X t m| ≤ 4 * (2 : ℝ) * log (scale k) ^ 2 :=
    fun m _ => row_bound hN hX m
  obtain ⟨e, hem, he⟩ := approx_uniform (K := 12) (T := 2 / log (scale k) ^ 12)
    (P := modulus) (Q := modulus) (z := offset) (s := slots X)
    hN hw htt hR hD (fun q _ => slot_bounds q) ha hf hb (by norm_num) (slot_count X)
    (by positivity) (slot_tail hX htail)
  refine ⟨e, hem, he.trans (le_trans ?_ herr)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add ((cut_card a k bad).trans hbad) le_rfl) le_rfl

end
end R06Model
