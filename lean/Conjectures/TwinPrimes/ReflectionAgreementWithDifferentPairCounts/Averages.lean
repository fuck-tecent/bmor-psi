import Mathlib
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Estimates

namespace R06Model
open Filter Finset Real R06Cells
open TwinR06Terminal (I J S sing conv target)
noncomputable section

namespace IdealWindow

def domain (X : ℕ) (f : ℕ → ℕ) := (I X).filter (fun n => f n ∈ I X)

def tile (X : ℕ) (f : ℕ → ℕ) (p : ℕ × ℕ) :=
  (domain X f).filter (fun n => (idx n, idx (f n)) = p)

lemma mem_cut {X n k : ℕ} (_hX : 0 < X) :
    n ∈ I X ∧ idx n = k ↔ max X (scale k) < n ∧ n ≤ min (2 * X) (2 * scale k) := by
  have hb := mem_block_iff (n := n) (k := k)
  rw [block, mem_Ioc] at hb
  rw [I, mem_Ioc, max_lt_iff, le_min_iff]
  omega

set_option maxHeartbeats 600000 in
lemma tile_Ioc {X u : ℕ} {f : ℕ → ℕ} (hX : 0 < X)
    (hf : f = (fun n => u - n) ∨ f = (fun n => n + u)) (i j : ℕ) :
    ∃ a b : ℕ, tile X f (i, j) = Ioc a b := by
  let a := max X (scale i)
  let b := min (2 * X) (2 * scale i)
  let c := max X (scale j)
  let d := min (2 * X) (2 * scale j)
  have hm (n : ℕ) : n ∈ tile X f (i, j) ↔
      (a < n ∧ n ≤ b) ∧ (c < f n ∧ f n ≤ d) := by
    simp only [tile, domain, mem_filter, Prod.mk.injEq, a, b, c, d, ← mem_cut hX]
    tauto
  clear_value a b c d
  rcases hf with rfl | rfl
  · refine ⟨max a (u - d - 1), min b (u - c - 1), ?_⟩
    ext n
    simp only [hm, mem_Ioc, max_lt_iff, le_min_iff]
    omega
  · refine ⟨max a (c - u), min b (d - u), ?_⟩
    ext n
    simp only [hm, mem_Ioc, max_lt_iff, le_min_iff]
    omega

lemma split_sum {X : ℕ} (hX : 0 < X) (f : ℕ → ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ domain X f, g n) =
      ∑ p ∈ blocks X ×ˢ blocks X, ∑ n ∈ tile X f p, g n := by
  simp only [tile, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
  have hp : (idx n, idx (f n)) ∈ blocks X ×ˢ blocks X :=
    mem_product.mpr ⟨idx_mem_blocks hX hn₁, idx_mem_blocks hX hn₂⟩
  rw [sum_eq_single_of_mem _ hp]
  · simp
  · intro q _ hq
    exact ite_eq_right (Ne.symm hq)

lemma reassemble {X : ℕ} (hX : 0 < X) (f : ℕ → ℕ) (g : ℕ → ℝ) (m E : ℝ)
    (h : ∀ p ∈ blocks X ×ˢ blocks X,
      |(∑ n ∈ tile X f p, g n) - (tile X f p).card * m| ≤ 2 * E) :
    |(∑ n ∈ domain X f, g n) - (domain X f).card * m| ≤ 8 * E := by
  have he (t : Finset ℕ) : (∑ n ∈ t, (g n - m)) = (∑ n ∈ t, g n) - t.card * m := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [← he, split_sum hX]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ blocks X ×ˢ blocks X, 2 * E := by
      refine sum_le_sum fun p hp => ?_
      rw [he]
      exact h p hp
    _ = 8 * E := by
      rw [sum_const, nsmul_eq_mul, card_product, blocks_card]
      norm_num
      ring

lemma estimate {r L X p q d : ℝ} (hL : 0 ≤ L) (hLX : L ≤ X)
    (hr : |r - L * p| ≤ X / d) (hs : |p - q| ≤ 1 / d) :
    |r - L * q| ≤ 2 * (X / d) := by
  calc
    _ ≤ |r - L * p| + |L * p - L * q| := abs_sub_le _ _ _
    _ ≤ X / d + X * (1 / d) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hL]
      exact add_le_add hr (mul_le_mul hLX hs (abs_nonneg _) (hL.trans hLX))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma window (A : ℝ) (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ u : ℕ, 1 ≤ u → u ≤ 4 * X → ∀ f : ℕ → ℕ,
      (f = (fun n => u - n) ∨ f = (fun n => n + u)) →
      |(∑ n ∈ domain X f, U X n * U X (f n)) - (domain X f).card * sing u| ≤
        8 * ((X : ℝ) / log X ^ A) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), R06Rough.uniform A,
    R06Sing.singular_tail A hA] with X hX hR hS
  intro u hu hu' f hf
  refine reassemble hX f (fun n => U X n * U X (f n)) (sing u) ((X : ℝ) / log X ^ A) ?_
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  obtain ⟨_, hi₁, hi₂⟩ := scale_bounds hX hi
  obtain ⟨_, hj₁, hj₂⟩ := scale_bounds hX hj
  obtain ⟨a, b, hab⟩ := tile_Ioc hX hf i j
  have hm (n : ℕ) (hn : n ∈ Ioc a b) :
      (n ∈ I X ∧ f n ∈ I X) ∧ idx n = i ∧ idx (f n) = j := by
    rw [← hab] at hn
    simpa only [tile, domain, mem_filter, Prod.mk.injEq] using hn
  have inc : I X ⊆ Icc 1 (4 * X) := by
    intro n hn
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr (by omega)
  have h₁ : Ioc a b ⊆ I X := by
    intro n hn
    exact (hm n hn).1.1
  have h₂ : ∀ n ∈ Ioc a b, f n ∈ Icc 1 (4 * X) := fun n hn => inc (hm n hn).1.2
  have hc : b - a ≤ X := by
    have h := card_le_card h₁
    rw [I, Nat.card_Ioc, Nat.card_Ioc] at h
    omega
  have hw : (∑ n ∈ Ioc a b, U X n * U X (f n)) =
      ∑ n ∈ Ioc a b, R06Rough.weight (scale i) n * R06Rough.weight (scale j) (f n) := by
    refine sum_congr rfl fun n hn => ?_
    simp only [U, Int.toNat_natCast, (hm n hn).2.1, (hm n hn).2.2]
  have hr := hR (scale i) (scale j) hi₁ hi₂ hj₁ hj₂ a b u (h₁.trans inc)
  have hs := hS (scale i) (scale j) hi₁ hi₂ hj₁ hj₂ u hu hu'
  rw [hab, hw, Nat.card_Ioc]
  refine estimate (by positivity) (Nat.cast_le.mpr hc) ?_ hs
  rcases hf with rfl | rfl
  · exact hr.1 h₂
  · exact hr.2 h₂

lemma card_shift {X : ℕ} (hX : 2 ≤ X) :
    ((domain X (fun n => n + 2)).card : ℝ) = (X : ℝ) - 2 := by
  have hd : domain X (fun n => n + 2) = Ioc X (2 * X - 2) := by
    ext n
    simp only [domain, I, mem_filter, mem_Ioc]
    omega
  rw [hd, Nat.card_Ioc, show 2 * X - 2 - X = X - 2 by omega, Nat.cast_sub hX, Nat.cast_ofNat]

lemma ideal_eq (X : ℕ) : ideal X = 2 *
    ∑ n ∈ domain X (fun n => n + 2), U X n * U X (n + 2 : ℕ) := by
  simp only [ideal, domain, mul_sum, mul_assoc]

lemma twice_error {r s x E : ℝ} (hr : |r - (x - 2) * s| ≤ 8 * E) (hs : 4 * |s| ≤ E) :
    |2 * r - 2 * s * x| ≤ 17 * E := by
  rw [abs_le] at hr ⊢
  have h := abs_le.mp (le_refl |s|)
  constructor <;> linarith only [hr.1, hr.2, h.1, h.2, hs]

lemma room (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    4 * |S| ≤ (X : ℝ) / log X ^ (C + 1) ∧
    17 * ((X : ℝ) / log X ^ (C + 1)) ≤ (X : ℝ) / log X ^ C := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), TwinR06Terminal.absorb (C + 1 + 1),
    R06Growth.logTop.eventually_ge_atTop (4 * |S|), R06Growth.logTop.eventually_ge_atTop 17]
    with X hX ha hs hl
  have hp : 0 < log X := by linarith only [hl]
  have cancel (a : ℝ) : log X * ((X : ℝ) / log X ^ (a + 1)) = (X : ℝ) / log X ^ a := by
    rw [Real.rpow_add hp, Real.rpow_one]
    field_simp
  constructor
  · have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have he : 1 ≤ TwinR06Terminal.power X := Real.one_le_rpow hx (by norm_num)
    exact hs.trans ((le_mul_of_one_le_right hp.le (he.trans ha)).trans (cancel (C + 1)).le)
  · exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (cancel C).le

end IdealWindow

theorem ideal_close : IdealClose := by
  intro C hC
  filter_upwards [eventually_ge_atTop (2 : ℕ), IdealWindow.window (C + 1) (by linarith),
    IdealWindow.room C] with X hX he hb
  constructor
  · have h := he 2 (by norm_num) (by omega) (fun n => n + 2) (Or.inr rfl)
    rw [R06Sing.sing_two, IdealWindow.card_shift hX] at h
    rw [IdealWindow.ideal_eq]
    exact (IdealWindow.twice_error h hb.1).trans hb.2
  · intro t ht
    obtain ⟨ht₁, ht₂⟩ := mem_Ioc.mp ht
    have h := he t (by omega) ht₂ (fun n => t - n) (Or.inl rfl)
    rw [target, mul_comm (sing t)]
    exact h.trans ((show 8 * ((X : ℝ) / log X ^ (C + 1)) ≤ 17 * ((X : ℝ) / log X ^ (C + 1))
      by linarith only [hb.1, abs_nonneg S]).trans hb.2)

end
end R06Model

namespace R06Model
open Filter Finset Real R06Cells Ref06Edges
open TwinR06Terminal (I J D conv)
open scoped Classical
noncomputable section

namespace MeanWindow

def amp (N : ℕ) := (R06Growth.V (R06Growth.cut N))⁻¹

def Ready (X : ℕ) : Prop := 4 ≤ X ∧ 1 ≤ log X ∧ ∀ N : ℕ, X ≤ 2 * N →
    3 ≤ R06Growth.cut N ∧ amp N ≤ 1 / 2 * log N

theorem ready_top : ∀ᶠ X : ℕ in atTop, Ready X := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((R06Growth.tendsto_cut.eventually_ge_atTop 3).and
    (R06Growth.inv_V_cut_le (1 / 2) (by norm_num)))
  filter_upwards [eventually_ge_atTop (2 * M), eventually_ge_atTop (4 : ℕ),
    R06Growth.logTop.eventually_ge_atTop 1] with X hm hX hl
  refine ⟨hX, hl, fun N hN => ?_⟩
  obtain ⟨hc, _, hv⟩ := hM N (by omega)
  exact ⟨hc, hv⟩

theorem Ready.pos {X : ℕ} (hX : Ready X) : 0 < X := lt_of_lt_of_le (by decide) hX.1

theorem Ready.log_nonneg {X : ℕ} (hX : Ready X) : 0 ≤ log X := zero_le_one.trans hX.2.1

theorem amp_pos (N : ℕ) : 0 < amp N := inv_pos.mpr (R06Growth.V_pos _)

theorem six {N n : ℕ} (hc : 3 ≤ R06Growth.cut N) (h : n.Coprime (R06Rough.prim N)) :
    n.Coprime 6 := by
  have h3 : 3 ≤ ⌊R06Growth.cut N⌋₊ := Nat.le_floor (by simpa using hc)
  have hp : ∀ p ∈ R06Rough.sieve N, p.Coprime n := Nat.coprime_prod_left_iff.mp h.symm
  have ha := hp 2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩)
  have hb := hp 3 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, h3⟩, Nat.prime_three⟩)
  exact (ha.mul_left hb).symm

def cross (X : ℕ) := (I X).filter (fun n => coarseKey n ≠ coarseKey (n + 2))

def bad (X : ℕ) := cross X ∪ (cross X).image (fun n => n + 2) ∪ Ioc X (X + 2)

theorem bad_card {X : ℕ} (hX : 0 < X) :
    ((bad X).card : ℝ) ≤ 50 * (X : ℝ) ^ (99 / 100 : ℝ) := by
  have hc : ((cross X).card : ℝ) ≤ 24 * (X : ℝ) ^ (1 / 100 : ℝ) := crossing_card hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hr := rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 100 : ℝ) ≤ 99 / 100)
  have h1 := one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 99 / 100)
  have hi : (Ioc X (X + 2)).card = 2 := by rw [Nat.card_Ioc]; omega
  have hd : (bad X).card ≤ (cross X).card + (cross X).card + 2 := by
    unfold bad
    apply (card_union_le _ _).trans
    rw [hi]
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) _
  apply (Nat.cast_le.mpr hd).trans
  push_cast
  linarith only [hc, hr, h1]

theorem in_mask {X n : ℕ} (hX : Ready X) (hn : n ∈ I X) (hb : n ∉ bad X)
    (hp : n.Coprime (R06Rough.prim (scale (idx n)))) : n ∈ mask := by
  have h4 := hX.1
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  have hN := (scale_bounds hX.pos (idx_mem_blocks hX.pos hn)).2.1
  have hc := (hX.2.2 _ hN).1
  simp only [bad, mem_union, not_or] at hb
  have hbig : X + 2 < n := by
    by_contra! he
    exact hb.2 (mem_Ioc.mpr ⟨hl, he⟩)
  have hfront : coarseKey n = coarseKey (n + 2) := by
    by_contra h
    exact hb.1.1 (mem_filter.mpr ⟨hn, h⟩)
  have hback : coarseKey (n - 2) = coarseKey n := by
    by_contra h
    have he : n - 2 + 2 = n := by omega
    have hk : n - 2 ∈ cross X := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by rw [he]; exact h⟩
    exact hb.1.2 (mem_image.mpr ⟨n - 2, hk, he⟩)
  refine ⟨by omega, six hc hp, ?_, ?_, hp⟩
  · unfold start
    split
    · rfl
    · exact hback
  · unfold start
    split
    · exact hfront.symm
    · rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]

def endpoint (e : ℕ × ℕ) := right (scale e.1) (coarse (scale e.1)) e.2

def price (e : ℕ × ℕ) := min (1 / 2) (max 0 (amp (scale e.1) / log (endpoint e)))

theorem price_eq {n : ℕ} (hn : 2 ≤ n) : P n = price (coarseKey n) := by
  unfold P prob box
  rw [dite_eq_left (mem_own_block hn)]
  rfl

theorem price_bounds (n : ℕ) : 0 ≤ P n ∧ P n ≤ 1 := by
  unfold P prob
  exact ⟨le_min (by norm_num) (le_max_left _ _), (min_le_left _ _).trans (by norm_num)⟩

theorem mu_nat {X n : ℕ} (hn : n ∈ I X) :
    Mu X n = if n ∈ mask then P n * log n else 0 := by
  by_cases hm : n ∈ mask
  · have h3 := hm.1
    have hk := hm.2.2.1
    have hs : 2 ≤ start n := by unfold start; split <;> omega
    have he : P (start n) = P n := by rw [price_eq hs, hk, ← price_eq (by omega : 2 ≤ n)]
    simp [Mu, f, hn, hm, he]
  · simp [Mu, f, hn, hm]

theorem u_nat (X n : ℕ) : U X n = if n.Coprime (R06Rough.prim (scale (idx n))) then
    amp (scale (idx n)) else 0 := by
  simp only [U, Int.toNat_natCast, R06Rough.weight, TwinR06Trunc.rough]
  by_cases h : n.Coprime (R06Rough.prim (scale (idx n)))
  · rw [ite_eq_left h.symm, ite_eq_left h, one_div]
    rfl
  · have h' : ¬ (R06Rough.prim (scale (idx n))).Coprime n := fun w => h w.symm
    rw [ite_eq_right h', ite_eq_right h, zero_div]

theorem edge_le {X n : ℕ} (hX : 0 < X) (hn : n ∈ I X) :
    n ≤ endpoint (coarseKey n) ∧
    (endpoint (coarseKey n) : ℝ) - n ≤ 2 * (X : ℝ) ^ (99 / 100 : ℝ) := by
  have hl := (mem_Ioc.mp hn).1
  have hp : n ∈ piece (scale (idx n)) (coarse (scale (idx n))) (coarseKey n).2 :=
    (mem_key_piece_iff coarse_pos).mpr ⟨by omega, rfl⟩
  refine ⟨(mem_Ioc.mp hp).2, ?_⟩
  have hr : endpoint (coarseKey n) ≤ n + coarse (scale (idx n)) :=
    (min_le_right _ _).trans (Nat.add_le_add_right (mem_Ioc.mp hp).1.le _)
  have hN := (scale_bounds hX (idx_mem_blocks hX hn)).2.2
  calc
    _ ≤ (coarse (scale (idx n)) : ℝ) := sub_le_iff_le_add'.mpr (by exact_mod_cast hr)
    _ ≤ (scale (idx n) : ℝ) ^ (99 / 100 : ℝ) := coarse_le (scale_pos _)
    _ ≤ ((2 * X : ℕ) : ℝ) ^ (99 / 100 : ℝ) :=
      rpow_le_rpow (by positivity) (Nat.cast_le.mpr hN) (by norm_num)
    _ ≤ _ := rpow_double_le (by norm_num)

theorem log_gap {X n : ℕ} (hX : 0 < X) (hn : n ∈ I X) :
    0 ≤ log (endpoint (coarseKey n)) - log n ∧
    log (endpoint (coarseKey n)) - log n ≤ 2 * (X : ℝ) ^ (99 / 100 : ℝ) / X := by
  obtain ⟨hr, hd⟩ := edge_le hX hn
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hxn : (X : ℝ) ≤ n := Nat.cast_le.mpr (mem_Ioc.mp hn).1.le
  have hn' := hx.trans_le hxn
  have he : (n : ℝ) ≤ endpoint (coarseKey n) := Nat.cast_le.mpr hr
  have he' := hn'.trans_le he
  refine ⟨sub_nonneg.mpr (log_le_log hn' he), ?_⟩
  rw [← log_div he'.ne' hn'.ne']
  calc
    _ ≤ (endpoint (coarseKey n) : ℝ) / n - 1 := log_le_sub_one_of_pos (by positivity)
    _ = ((endpoint (coarseKey n) : ℝ) - n) / n := by rw [sub_div, div_self hn'.ne']
    _ ≤ 2 * (X : ℝ) ^ (99 / 100 : ℝ) / n := div_le_div_of_nonneg_right hd hn'.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hx hxn

theorem price_eval {X n : ℕ} (hX : Ready X) (hn : n ∈ I X) :
    P n * log (endpoint (coarseKey n)) = amp (scale (idx n)) := by
  have h4 := hX.1
  have hl := (mem_Ioc.mp hn).1
  have hn' : 2 ≤ n := by omega
  have hN := (scale_bounds hX.pos (idx_mem_blocks hX.pos hn)).2.1
  have hnN := (mem_Ioc.mp (mem_own_block hn')).1
  have hr := (edge_le hX.pos hn).1
  have he : 0 < log (endpoint (coarseKey n)) :=
    log_pos (by exact_mod_cast (show 1 < endpoint (coarseKey n) by omega))
  have hv : amp (scale (idx n)) / log (endpoint (coarseKey n)) ≤ 1 / 2 := by
    apply (div_le_iff₀ he).mpr
    apply (hX.2.2 _ hN).2.trans
    exact mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr (scale_pos _)) (Nat.cast_le.mpr (hnN.le.trans hr))) (by norm_num)
  rw [price_eq hn']
  change min (1 / 2) (max 0 (amp (scale (idx n)) / log (endpoint (coarseKey n)))) * _ = _
  rw [max_eq_right (div_nonneg (amp_pos _).le he.le), min_eq_right hv, div_mul_cancel₀ _ he.ne']

theorem caps {X n : ℕ} (hX : Ready X) (hn : n ∈ I X) :
    0 ≤ Mu X n ∧ Mu X n ≤ U X n ∧ U X n ≤ log X := by
  have hN := (scale_bounds hX.pos (idx_mem_blocks hX.pos hn)).2
  have hu : amp (scale (idx n)) ≤ log X := by
    have hl := R06Growth.log_window (Nat.cast_pos.mpr (scale_pos (idx n))) (Nat.cast_pos.mpr hX.pos)
      (by exact_mod_cast hN.2)
    linarith only [hl, hX.2.1, (hX.2.2 _ hN.1).2]
  rw [mu_nat hn, u_nat]
  by_cases hm : n ∈ mask
  · rw [ite_eq_left hm, ite_eq_left hm.2.2.2.2]
    refine ⟨mul_nonneg (price_bounds n).1 (log_natCast_nonneg n), ?_, hu⟩
    rw [← price_eval hX hn]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (log_gap hX.pos hn).1) (price_bounds n).1
  · rw [ite_eq_right hm]
    split
    · exact ⟨le_rfl, (amp_pos _).le, hu⟩
    · exact ⟨le_rfl, le_rfl, hX.log_nonneg⟩

theorem good_error {X n : ℕ} (hX : Ready X) (hn : n ∈ I X) (hb : n ∉ bad X) :
    |Mu X n - U X n| ≤ 2 * (X : ℝ) ^ (99 / 100 : ℝ) / X := by
  rw [mu_nat hn, u_nat]
  by_cases hc : n.Coprime (R06Rough.prim (scale (idx n)))
  · obtain ⟨hd, he⟩ := log_gap hX.pos hn
    rw [ite_eq_left (in_mask hX hn hb hc), ite_eq_left hc, ← price_eval hX hn,
      abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg (price_bounds n).1 hd)]
    exact (mul_le_of_le_one_left hd (price_bounds n).2).trans he
  · have hm : n ∉ mask := fun h => hc h.2.2.2.2
    rw [ite_eq_right hm, ite_eq_right hc, sub_zero, abs_zero]
    positivity

def err (X : ℕ) := ∑ n ∈ I X, |Mu X n - U X n|

theorem err_le {X : ℕ} (hX : Ready X) :
    err X ≤ 52 * (X : ℝ) ^ (99 / 100 : ℝ) * log X := by
  let d := 2 * (X : ℝ) ^ (99 / 100 : ℝ) / X
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX.pos
  have hd : 0 ≤ d := by unfold d; positivity
  have hI : (I X).card = X := by rw [I, Nat.card_Ioc]; omega
  have hb : (((I X).filter (fun n => n ∈ bad X)).card : ℝ) ≤ 50 * (X : ℝ) ^ (99 / 100 : ℝ) := by
    apply le_trans _ (bad_card hX.pos)
    exact Nat.cast_le.mpr (card_le_card fun n hn => (mem_filter.mp hn).2)
  calc
    _ ≤ ∑ n ∈ I X, (d + if n ∈ bad X then log X else 0) := by
      apply sum_le_sum
      intro n hn
      by_cases h : n ∈ bad X
      · obtain ⟨ha, hc, hu⟩ := caps hX hn
        rw [ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr hc)]
        linarith only [ha, hu, hd]
      · rw [ite_eq_right h, add_zero]
        exact good_error hX hn h
    _ = (X : ℝ) * d + (((I X).filter (fun n => n ∈ bad X)).card : ℝ) * log X := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hI]
    _ ≤ 2 * (X : ℝ) ^ (99 / 100 : ℝ) + 50 * (X : ℝ) ^ (99 / 100 : ℝ) * log X := by
      have he : (X : ℝ) * d = 2 * (X : ℝ) ^ (99 / 100 : ℝ) := by
        unfold d
        rw [mul_div_cancel₀ _ hx.ne']
      rw [he]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hX.log_nonneg)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hX.2.1
        (show 0 ≤ (X : ℝ) ^ (99 / 100 : ℝ) by positivity)]

theorem corr {X : ℕ} (hX : Ready X) (s : Finset ℕ) (T : ℕ → ℕ)
    (hs : s ⊆ I X) (ht : ∀ n ∈ s, T n ∈ I X) (hi : Set.InjOn T ↑s) :
    |(∑ n ∈ s, Mu X n * Mu X (T n)) - (∑ n ∈ s, U X n * U X (T n))| ≤
      104 * (X : ℝ) ^ (99 / 100 : ℝ) * (log X) ^ 2 := by
  have hs' : (∑ n ∈ s, |Mu X n - U X n|) ≤ err X :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have ht' : (∑ n ∈ s, |Mu X (T n) - U X (T n)|) ≤ err X := by
    have hsub : s.image T ⊆ I X := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact ht n hn
    calc
      _ = ∑ m ∈ s.image T, |Mu X m - U X m| := (sum_image hi).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ s, (|Mu X n - U X n| + |Mu X (T n) - U X (T n)|) * log X := by
      apply sum_le_sum
      intro n hn
      obtain ⟨ha, hb, hc⟩ := caps hX (hs hn)
      obtain ⟨hd, he, hf⟩ := caps hX (ht n hn)
      rw [show Mu X n * Mu X (T n) - U X n * U X (T n) =
        (Mu X n - U X n) * Mu X (T n) + (Mu X (T n) - U X (T n)) * U X n by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg (ha.trans hb), add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (he.trans hf) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    _ = ((∑ n ∈ s, |Mu X n - U X n|) + ∑ n ∈ s, |Mu X (T n) - U X (T n)|) * log X := by
      rw [← sum_mul, sum_add_distrib]
    _ ≤ (err X + err X) * log X :=
      mul_le_mul_of_nonneg_right (add_le_add hs' ht') hX.log_nonneg
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (err_le hX) hX.log_nonneg]

theorem pairs_le {X : ℕ} (hX : Ready X) :
    |nominal X - ideal X| ≤ 208 * (X : ℝ) ^ (99 / 100 : ℝ) * (log X) ^ 2 := by
  have h := corr hX ((I X).filter (fun m => m + 2 ∈ I X)) (fun m => m + 2)
    (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)
    (by intro m _ n _ he; exact Nat.add_right_cancel he)
  simp only [nominal, ideal, mul_assoc, ← mul_sum, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

theorem conv_le {X t : ℕ} (hX : Ready X) (ht : t ∈ J X) :
    |conv X (Mu X) (Mu X) t - conv X (U X) (U X) t| ≤
      208 * (X : ℝ) ^ (99 / 100 : ℝ) * (log X) ^ 2 := by
  have hi : Set.InjOn (fun n : ℕ => t - n) ↑(D X t) := by
    intro n hn m hm he
    have hn' : n ≤ 2 * X := (mem_Ioc.mp (mem_filter.mp (show n ∈ D X t from hn)).1).2
    have hm' : m ≤ 2 * X := (mem_Ioc.mp (mem_filter.mp (show m ∈ D X t from hm)).1).2
    have ht' := (mem_Ioc.mp ht).1
    change t - n = t - m at he
    omega
  apply (corr hX (D X t) (fun n => t - n) (filter_subset _ _)
    (fun _ hn => (mem_filter.mp hn).2) hi).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (sq_nonneg _)

theorem absorb (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    208 * (X : ℝ) ^ (99 / 100 : ℝ) * (log X) ^ 2 ≤ (X : ℝ) / log X ^ C := by
  have he : ∀ᶠ X : ℕ in atTop,
      ‖(log X) ^ (2 + C : ℝ)‖ ≤ 1 / 208 * ‖(X : ℝ) ^ (1 / 100 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop (2 + C) (by norm_num : (0 : ℝ) < 1 / 100)).bound
        (by norm_num : (0 : ℝ) < 1 / 208))
  filter_upwards [he, eventually_gt_atTop (1 : ℕ)] with X h hX
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hl _), Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hx' _)] at h
  apply (le_div_iff₀ (rpow_pos_of_pos hl C)).mpr
  calc
    _ = 208 * (X : ℝ) ^ (99 / 100 : ℝ) * (log X) ^ (2 + C : ℝ) := by
      rw [rpow_add hl, rpow_two, mul_assoc (208 * _)]
    _ ≤ 208 * (X : ℝ) ^ (99 / 100 : ℝ) * (1 / 208 * (X : ℝ) ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (X : ℝ) ^ (99 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) := by ring
    _ = _ := by rw [← rpow_add hx', show (99 / 100 : ℝ) + 1 / 100 = 1 by norm_num, rpow_one]

end MeanWindow

theorem mean_close : MeanClose := by
  intro C _
  filter_upwards [MeanWindow.ready_top, MeanWindow.absorb C] with X hX h
  exact ⟨(MeanWindow.pairs_le hX).trans h, fun _ ht => (MeanWindow.conv_le hX ht).trans h⟩

end
end R06Model

namespace R06Model
open Filter Finset Real R06Cells Ref06Edges
open TwinR06Terminal (I J D Kernel conv)
open scoped Classical
noncomputable section

namespace LabelLocal
open R06LabelsTail (Bounded expect)
open R06Coarse (GX MX law marginal twinWeight LogBound Thin Short collisions)

variable {ι : Type} [DecidableEq ι]

theorem cross_bound {R : Set ℕ} {c : ℕ → ι} {X b : ℕ} {L : ℝ}
    (hthin : Thin R c (I X) b) (hlog : LogBound X L) (t : ℕ) (K : Kernel)
    (hK : ∀ n ∈ I X, |K n| ≤ L) :
    Bounded (fun a => conv X (GX R c a X) K t) (4 * (b : ℝ) * L ^ 2) := by
  intro i x y hxy
  simp only [conv, GX, Int.toNat_natCast]
  rw [← sum_sub_distrib]
  let V := (D X t).filter (fun n => n ∈ R ∧ c (start n) = i)
  let F := fun n : ℕ => R06Coarse.G R c x (I X) n * K ↑(t - n) -
    R06Coarse.G R c y (I X) n * K ↑(t - n)
  change |∑ n ∈ D X t, F n| ≤ _
  have hc : V.card ≤ b := by
    refine (card_le_card ?_).trans (hthin i)
    intro n hn
    obtain ⟨hu, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1, hp⟩
  have he : (∑ n ∈ V, F n) = ∑ n ∈ D X t, F n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hout
    by_cases hr : n ∈ R
    · have hne : c (start n) ≠ i := fun h => hout (mem_filter.mpr ⟨hn, hr, h⟩)
      simp only [F, R06Coarse.G_local, hxy _ hne, sub_self]
    · simp [F, R06Coarse.G_local, f, hr]
  have hf (n : ℕ) (hn : n ∈ V) : |F n| ≤ 4 * L ^ 2 := by
    obtain ⟨hl, hr⟩ := mem_filter.mp (mem_filter.mp hn).1
    have hu (a : ι → Label) : |R06Coarse.G R c a (I X) n * K ↑(t - n)| ≤ L ^ 2 := by
      obtain ⟨hp, hq⟩ := R06Coarse.G_bound R c a hlog hl
      rw [abs_mul, abs_of_nonneg hp, sq]
      exact mul_le_mul hq (hK _ hr) (abs_nonneg _) (hp.trans hq)
    exact (abs_sub _ _).trans ((add_le_add (hu x) (hu y)).trans (by linarith [sq_nonneg L]))
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ V, 4 * L ^ 2 := sum_le_sum hf
    _ = (V.card : ℝ) * (4 * L ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (b : ℝ) * (4 * L ^ 2) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
    _ = _ := by ring

variable [Fintype ι]

theorem cross_mean (R : Set ℕ) (c : ℕ → ι) (p : ι → ℝ) (X t : ℕ) (K : Kernel) :
    expect (law p) (fun a => conv X (GX R c a X) K t) = conv X (MX R c p X) K t := by
  simp only [conv, GX, MX, Int.toNat_natCast, R06LabelsTail.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact congrArg (fun z : ℝ => z * K ↑(t - n)) (R06Coarse.mean_G R c p (I X) n)

abbrev Tests (Q : Type) := Q ⊕ Q ⊕ Q ⊕ Q

set_option maxHeartbeats 800000 in
theorem simultaneous {Q : Type} [Fintype Q] {R : Set ℕ} (hR : Mask R) (c : ℕ → ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) (X t : Q → ℕ) (u v : ℕ → Kernel)
    {b : ℕ} {L U T : ℝ} (hb : 0 < b) (hL : 0 < L) (hU : 0 < U)
    (hs : ∀ j, Short R c (I (X j)) b) (hl : ∀ j, LogBound (X j) L)
    (hu : ∀ j, ∀ n ∈ I (X j), |u (X j) n| ≤ L)
    (hv : ∀ j, ∀ n ∈ I (X j), |v (X j) n| ≤ L)
    (hbudget : U + (b : ℝ) * L ^ 2 ≤ T)
    (hsmall : 2 * (Fintype.card (Tests Q) : ℝ) *
      exp (-U ^ 2 / (2 * (Fintype.card ι : ℝ) * (4 * (b : ℝ) * L ^ 2) ^ 2)) < 1) :
    ∃ a : ι → Label, ∀ j,
      let Y := X j
      let g := GX R c a Y
      let m := MX R c p Y
      |R06Coarse.total R c (I Y) (twinWeight (I Y)) a -
        R06Coarse.nominal R c p (I Y) (twinWeight (I Y))| ≤ T ∧
      |conv Y g g (t j) - conv Y m m (t j)| ≤ T ∧
      |conv Y g (u Y) (t j) - conv Y m (u Y) (t j)| ≤ T ∧
      |conv Y g (v Y) (t j) - conv Y m (v Y) (t j)| ≤ T := by
  let F : Tests Q → (ι → Label) → ℝ := Sum.elim
    (fun j => R06Coarse.total R c (I (X j)) (twinWeight (I (X j))))
    (Sum.elim (fun j a => conv (X j) (GX R c a (X j)) (GX R c a (X j)) (t j))
      (Sum.elim (fun j a => conv (X j) (GX R c a (X j)) (u (X j)) (t j))
        (fun j a => conv (X j) (GX R c a (X j)) (v (X j)) (t j))))
  have hi (j : Q) := R06Coarse.thin_of_short (hs j)
  have hF : ∀ j, Bounded (F j) (4 * (b : ℝ) * L ^ 2) := by
    rintro (j | (j | (j | j)))
    · intro i x y hxy
      refine (R06Coarse.bounded_total (hi j) (twinWeight (I (X j)))
        (R06Coarse.twinWeight_bound (hl j)) i x y hxy).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (Nat.cast_nonneg _)) (sq_nonneg _)
    · exact R06Coarse.bounded_conv (hi j) (hl j) (t j)
    · exact cross_bound (hi j) (hl j) (t j) (u (X j)) (hu j)
    · exact cross_bound (hi j) (hl j) (t j) (v (X j)) (hv j)
  have hpos : 0 < 4 * (b : ℝ) * L ^ 2 := by positivity
  obtain ⟨a, ha⟩ := R06LabelsTail.simultaneous (law p)
    (fun i => mass_nonneg (hp i).1 (hp i).2) (fun i => mass_sum (p i)) F hpos hU hF hsmall
  have hk (j : Tests Q) : |F j a - expect (law p) (F j)| ≤ U := ha j
  have hUT : U ≤ T := (le_add_of_nonneg_right (by positivity : 0 ≤ (b : ℝ) * L ^ 2)).trans hbudget
  refine ⟨a, fun j => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← R06Coarse.mean_total hR]
    exact (hk (.inl j)).trans hUT
  · refine (abs_sub_le _ (expect (law p) (F (.inr (.inl j)))) _).trans ?_
    refine (add_le_add (hk (.inr (.inl j))) (R06Coarse.mean_conv_error R c hp (hl j) (t j))).trans ?_
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (R06Coarse.collisions_le (hs j) (t j))) (sq_nonneg _))).trans hbudget
  · rw [← cross_mean R c p (X j) (t j) (u (X j))]
    exact (hk (.inr (.inr (.inl j)))).trans hUT
  · rw [← cross_mean R c p (X j) (t j) (v (X j))]
    exact (hk (.inr (.inr (.inr j)))).trans hUT

theorem prob_bound (k : ℕ) (i : Box k) : 0 ≤ prob k i ∧ prob k i ≤ 1 / 2 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem key_start {k n : ℕ} (hn : n ∈ localMask k) :
    coarseKey n = (k, (box k (start n)).val) := by
  have he : coarseKey (start n) = coarseKey n := hn.1.2.2.1
  have hs : idx (start n) = k :=
    (show idx (start n) = idx n from congrArg Prod.fst he).trans (mem_block_iff.mp hn.2).2
  have hl : 2 ≤ start n := by
    have h : 3 < n := hn.1.1
    unfold start
    split <;> omega
  rw [← he, box, dif_pos (mem_block_iff.mpr ⟨hl, hs⟩)]
  simp only [coarseKey, key, hs]

theorem short (k X : ℕ) : Short (localMask k) (box k) (I X) (coarse (scale k)) := by
  intro n _ m _ hn hm he
  have h : coarseKey n = coarseKey m := by rw [key_start hn, key_start hm, he]
  have hd := (key_dist coarse_pos (mem_block_iff.mp hn.2).1 (mem_block_iff.mp hm.2).1 h).1
  rwa [(mem_block_iff.mp hn.2).2] at hd

theorem gw_bound (k : ℕ) (a : Labels k) {X : ℕ} {L : ℝ} (h : LogBound X L) :
    ∀ n ∈ I X, |GW k a X n| ≤ L := by
  intro n hn
  obtain ⟨hp, hq⟩ := R06Coarse.G_bound (localMask k) (box k) a h hn
  simp only [GW, GX, Int.toNat_natCast, abs_of_nonneg hp]
  exact hq

theorem mw_bound (k : ℕ) {X : ℕ} {L : ℝ} (h : LogBound X L) :
    ∀ n ∈ I X, |MW k X n| ≤ L := by
  intro n hn
  have hp := prob_bound k (box k (start n))
  have hn' : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le X).trans_lt (mem_Ioc.mp hn).1)
  have hl := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn')
  have hu := h n hn
  simp only [MW, MX, Int.toNat_natCast, marginal]
  by_cases hr : n ∈ localMask k
  · rw [f, if_pos ⟨hn, hr⟩, abs_of_nonneg (mul_nonneg hp.1 hl)]
    exact (mul_le_of_le_one_left hl (hp.2.trans (by norm_num))).trans hu
  · simpa [f, hr] using hl.trans hu

abbrev Rows (N : ℕ) := Fin (2 * N + 1) × Fin (8 * N + 1)

theorem log_bound (N : ℕ) (j : Rows N) : LogBound j.1.val (log (4 * (N : ℝ))) := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  have hx := j.1.isLt
  have h : n ≤ 4 * N := by omega
  exact log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast h)

theorem test_card {N : ℕ} (hn : 0 < N) :
    2 * (Fintype.card (Tests (Rows N)) : ℝ) ≤ (4 * (N : ℝ)) ^ 4 := by
  have hx : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hr : (Fintype.card (Rows N) : ℝ) ≤ (3 * (N : ℝ)) * (9 * (N : ℝ)) := by
    simp only [Rows, Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  calc
    _ ≤ 216 * (N : ℝ) ^ 2 := by
      simp only [Tests, Fintype.card_sum, Nat.cast_add]
      linarith only [hr]
    _ ≤ 256 * (N : ℝ) ^ 4 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hx (by decide)) (by positivity) (by norm_num)
    _ = _ := by ring

theorem tendsto_four : Tendsto (fun x : ℝ => 4 * x) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with x h1 h2
  linarith

theorem log_small (r : ℕ) {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log (4 * x) ^ r ≤ c * x ^ d := by
  have he := tendsto_four.eventually ((isLittleO_log_rpow_rpow_atTop (r : ℝ) hd).bound
    (show 0 < c / (4 : ℝ) ^ d by positivity))
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with x h hx
  change ‖log (4 * x) ^ (r : ℝ)‖ ≤ c / (4 : ℝ) ^ d * ‖(4 * x) ^ d‖ at h
  rw [rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (4 * x) ^ d), mul_rpow (by norm_num) hx.le,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at h
  exact (le_abs_self _).trans h

theorem budget {x L b : ℝ} (hx : 0 < x) (hb : b ≤ x ^ (99 / 100 : ℝ))
    (h0 : L ^ 0 ≤ 1 / 2 * x ^ (0.0005 : ℝ)) (h2 : L ^ 2 ≤ 1 / 2 * x ^ (0.008 : ℝ)) :
    x ^ (0.9975 : ℝ) + b * L ^ 2 ≤ x ^ (0.998 : ℝ) := by
  calc
    _ = x ^ (0.9975 : ℝ) * L ^ 0 + b * L ^ 2 := by rw [pow_zero, mul_one]
    _ ≤ x ^ (0.9975 : ℝ) * (1 / 2 * x ^ (0.0005 : ℝ)) +
        x ^ (99 / 100 : ℝ) * (1 / 2 * x ^ (0.008 : ℝ)) :=
      (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
        (mul_le_mul hb h2 (sq_nonneg _) (by positivity)))
    _ = 1 / 2 * (x ^ (0.9975 : ℝ) * x ^ (0.0005 : ℝ)) +
        1 / 2 * (x ^ (99 / 100 : ℝ) * x ^ (0.008 : ℝ)) := by ring
    _ = _ := by
      rw [← rpow_add hx, ← rpow_add hx, show (0.9975 : ℝ) + 0.0005 = 0.998 by norm_num,
        show (99 / 100 : ℝ) + 0.008 = 0.998 by norm_num]
      ring

set_option maxHeartbeats 500000 in
theorem small {x b c : ℝ} (hx : 0 < x) (hb : 0 < b) (hc : 0 < c)
    (hb' : b ≤ x ^ (99 / 100 : ℝ)) (hc' : c ≤ 3 * x ^ (1 / 100 : ℝ))
    (hL : 0 < log (4 * x)) (h5 : log (4 * x) ^ 5 ≤ 1 / 768 * x ^ (0.005 : ℝ)) :
    (4 * x) ^ 4 * exp (-(x ^ (0.9975 : ℝ)) ^ 2 / (2 * c * (4 * b * log (4 * x) ^ 2) ^ 2)) < 1 := by
  let L := log (4 * x)
  have hd : 0 < 2 * c * (4 * b * L ^ 2) ^ 2 := by unfold L; positivity
  have he : (4 * x) ^ 4 = exp (4 * L) := by
    unfold L
    rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, exp_nat_mul, exp_log (by positivity)]
  rw [he, ← exp_add, ← exp_zero, exp_lt_exp, neg_div, ← sub_eq_add_neg, sub_neg, lt_div_iff₀ hd]
  calc
    _ = 128 * c * b ^ 2 * L ^ 5 := by unfold L; ring
    _ ≤ 128 * (3 * x ^ (1 / 100 : ℝ)) * (x ^ (99 / 100 : ℝ)) ^ 2 *
        (1 / 768 * x ^ (0.005 : ℝ)) := by
      unfold L
      gcongr
    _ = 1 / 2 * (x ^ (1 / 100 : ℝ) * (x ^ (99 / 100 : ℝ)) ^ 2 * x ^ (0.005 : ℝ)) := by ring
    _ = 1 / 2 * (x ^ (0.9975 : ℝ)) ^ 2 := by
      simp only [sq, ← Real.rpow_add hx]
      norm_num
    _ < _ := mul_lt_of_lt_one_left (by positivity) (by norm_num)

set_option maxHeartbeats 500000 in
theorem estimates : ∀ᶠ k : ℕ in atTop,
    let x := (scale k : ℝ)
    let b := (coarse (scale k) : ℝ)
    let L := log (4 * x)
    let U := x ^ (0.9975 : ℝ)
    0 < L ∧ U + b * L ^ 2 ≤ x ^ (0.998 : ℝ) ∧
    2 * (Fintype.card (Tests (Rows (scale k))) : ℝ) *
      exp (-U ^ 2 / (2 * (Fintype.card (Box k) : ℝ) * (4 * b * L ^ 2) ^ 2)) < 1 := by
  have ht : Tendsto scale atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (show k < 2 ^ k from Nat.lt_two_pow_self).le
  have hcast : Tendsto (fun k => (scale k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [hcast.eventually ((tendsto_log_atTop.comp tendsto_four).eventually
      (eventually_gt_atTop (0 : ℝ))),
    hcast.eventually (log_small 0 (show (0 : ℝ) < 0.0005 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)),
    hcast.eventually (log_small 2 (show (0 : ℝ) < 0.008 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)),
    hcast.eventually (log_small 5 (show (0 : ℝ) < 0.005 by norm_num) (show (0 : ℝ) < 1 / 768 by norm_num))]
    with k hL h0 h2 h5
  have hn := scale_pos k
  have hx : 0 < (scale k : ℝ) := Nat.cast_pos.mpr hn
  have hc : 0 < (Fintype.card (Box k) : ℝ) := by
    have : Nonempty (Box k) := ⟨box k 0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hc' : (Fintype.card (Box k) : ℝ) ≤ 3 * (scale k : ℝ) ^ (1 / 100 : ℝ) := by
    change (Fintype.card ↥(cells (scale k) (coarse (scale k))) : ℝ) ≤ _
    rw [Fintype.card_coe]
    exact coarse_cells_card hn
  refine ⟨hL, budget hx (coarse_le hn) h0 h2, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (test_card hn) (exp_pos _).le)
    (small hx (Nat.cast_pos.mpr (coarse_pos _)) hc (coarse_le hn) hc' hL h5)

end LabelLocal

set_option maxHeartbeats 800000 in
theorem local_labels : ∀ᶠ k : ℕ in atTop, ∀ p : Labels (k - 1), ∃ a : Labels k,
    (∀ X, Near k X →
      |R06Coarse.total (localMask k) (box k) (I X) (R06Coarse.twinWeight (I X)) a -
        R06Coarse.nominal (localMask k) (box k) (prob k) (I X) (R06Coarse.twinWeight (I X))| ≤
        (scale k : ℝ) ^ (0.998 : ℝ)) ∧
    ∀ X t, Near k X → t ∈ J X →
      let g := GW k a X
      let m := MW k X
      let u := GW (k - 1) p X
      let v := MW (k + 1) X
      |conv X g g t - conv X m m t| ≤ (scale k : ℝ) ^ (0.998 : ℝ) ∧
      |conv X g u t - conv X m u t| ≤ (scale k : ℝ) ^ (0.998 : ℝ) ∧
      |conv X g v t - conv X m v t| ≤ (scale k : ℝ) ^ (0.998 : ℝ) := by
  filter_upwards [LabelLocal.estimates] with k hk
  obtain ⟨hL, hbudget, hsmall⟩ := hk
  intro p
  have hR : Mask (localMask k) := fun _ h => ⟨h.1.1, h.1.2.1⟩
  have hU : 0 < (scale k : ℝ) ^ (0.9975 : ℝ) := rpow_pos_of_pos (Nat.cast_pos.mpr (scale_pos k)) _
  obtain ⟨a, ha⟩ := LabelLocal.simultaneous hR (box k) (prob k) (LabelLocal.prob_bound k)
    (fun j : LabelLocal.Rows (scale k) => j.1.val) (fun j => j.2.val) (GW (k - 1) p) (MW (k + 1))
    (coarse_pos _) hL hU (fun _ => LabelLocal.short k _) (LabelLocal.log_bound _)
    (fun j => LabelLocal.gw_bound _ p (LabelLocal.log_bound _ j))
    (fun j => LabelLocal.mw_bound _ (LabelLocal.log_bound _ j)) hbudget hsmall
  refine ⟨a, ?_, ?_⟩
  · intro X hx
    exact (ha (⟨X, Nat.lt_succ_of_le hx.2.1⟩, ⟨0, Nat.zero_lt_succ _⟩)).1
  · intro X t hx ht
    have hx' := hx.2.1
    have ht' := (mem_Ioc.mp ht).2
    exact (ha (⟨X, Nat.lt_succ_of_le hx'⟩, ⟨t, by omega⟩)).2

end
end R06Model

namespace R06Model
open Filter Finset R06Cells Ref06Edges
open TwinR06Terminal (I J Kernel conv conv_comm)
open scoped Classical
noncomputable section

namespace LabelJoin

def T (k : ℕ) (a : Labels k) (X : ℕ) :=
  R06Coarse.total (localMask k) (box k) (I X) (R06Coarse.twinWeight (I X)) a

def M (k X : ℕ) :=
  R06Coarse.nominal (localMask k) (box k) (prob k) (I X) (R06Coarse.twinWeight (I X))

def bound (k : ℕ) := (scale k : ℝ) ^ (0.998 : ℝ)

def Tests (k : ℕ) (p : Labels (k-1)) (a : Labels k) : Prop :=
  (∀ X, Near k X → |T k a X - M k X| ≤ bound k) ∧
  ∀ X t, Near k X → t ∈ J X →
    let g := GW k a X
    let m := MW k X
    let u := GW (k-1) p X
    let v := MW (k+1) X
    |conv X g g t - conv X m m t| ≤ bound k ∧
    |conv X g u t - conv X m u t| ≤ bound k ∧
    |conv X g v t - conv X m v t| ≤ bound k

theorem connect (h : ∀ᶠ k : ℕ in atTop, ∀ p : Labels (k-1), ∃ a : Labels k, Tests k p a) :
    ∃ a : Family, ∀ᶠ k : ℕ in atTop, Tests k (a (k-1)) (a k) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  have hall : ∀ k (p : Labels k), ∃ b : Labels (k+1), K ≤ k+1 → Tests (k+1) p b := by
    intro k p
    by_cases hk : K ≤ k+1
    · obtain ⟨b, hb⟩ := hK (k+1) hk p
      exact ⟨b, fun _ => hb⟩
    · exact ⟨fun _ => 0, fun ht => (hk ht).elim⟩
  choose nextL hs using hall
  let a : Family := Nat.rec (motive := Labels) (fun _ => 0) nextL
  refine ⟨a, eventually_atTop.mpr ⟨K+1, ?_⟩⟩
  rintro (_ | k) hk
  · omega
  · exact hs k (a k) (by omega)

theorem mask_ok : Mask mask := fun _ hn => ⟨hn.1, hn.2.1⟩

theorem start_idx {n : ℕ} (hn : n ∈ mask) : idx (start n) = idx n :=
  congrArg Prod.fst hn.2.2.1

theorem pair_idx {n : ℕ} (hn : n ∈ mask) (hp : n + 2 ∈ mask) : idx (n + 2) = idx n := by
  have hs := start_idx hp
  rw [(start_pair (pair_residue mask_ok hn hp)).2.1] at hs
  exact hs.symm

theorem mem_local (k n : ℕ) : n ∈ localMask k ↔ n ∈ mask ∧ idx n = k := by
  constructor
  · intro h
    exact ⟨h.1, (mem_block_iff.mp h.2).2⟩
  · rintro ⟨hm, hk⟩
    have := (mask_ok _ hm).1
    exact ⟨hm, mem_block_iff.mpr ⟨by omega, hk⟩⟩

theorem eligible_local (k m : ℕ) :
    Eligible (localMask k) m ↔ Eligible mask m ∧ idx m = k := by
  simp only [Eligible, mem_local]
  constructor
  · rintro ⟨hr, ⟨h0, hi⟩, h2, _⟩
    exact ⟨⟨hr, h0, h2⟩, hi⟩
  · rintro ⟨⟨hr, h0, h2⟩, hi⟩
    exact ⟨hr, ⟨h0, hi⟩, h2, (pair_idx h0 h2).trans hi⟩

theorem tag_on (a : Family) {k n : ℕ} (h : idx n = k) : tag a n = a k (box k n) := by
  subst k
  rfl

theorem prob_on {k n : ℕ} (h : idx n = k) : P n = prob k (box k n) := by
  subst k
  rfl

theorem active_at (a : Family) (k m : ℕ) :
    m ∈ R06Coarse.W (localMask k) (box k) (a k) ↔ m ∈ activeSet a ∧ idx m = k := by
  change (Eligible (localMask k) m ∧ Ref06Edges.Star (a k (box k m))) ↔
    (Eligible mask m ∧ Ref06Edges.Star (tag a m)) ∧ idx m = k
  by_cases hi : idx m = k
  · simp [eligible_local, hi, tag_on a hi]
  · simp [eligible_local, hi]

theorem kernel_at (a : Family) (k X : ℕ) (z : ℤ) :
    GW k (a k) X z = (if idx z.toNat = k then G a X z else 0) ∧
    MW k X z = (if idx z.toNat = k then Mu X z else 0) := by
  simp only [GW, R06Coarse.GX, R06Coarse.G_local, G, activeSet, bgSet, g_local,
    MW, R06Coarse.MX, R06Coarse.marginal, Mu]
  by_cases hr : z.toNat ∈ mask
  · by_cases hk : idx z.toNat = k
    · have hi := (start_idx hr).trans hk
      simp [selection, eligible_local, hi, tag_on a hi, prob_on hi, f, mem_local, hk]
    · simp [f, mem_local, hk]
  · simp [f, mem_local, hr]

theorem nominal_at (k : ℕ) {X m : ℕ} (hm : m ∈ I X) :
    2 * prob k (box k m) ^ 2 * (f (I X) (localMask k) m * f (I X) (localMask k) (m + 2)) =
      if idx m = k then
        (if m + 2 ∈ I X then 2 * Mu X m * Mu X (m + 2 : ℕ) else 0)
      else 0 := by
  simp only [Mu, Int.toNat_natCast]
  by_cases h0 : m ∈ mask
  · by_cases h2 : m + 2 ∈ mask
    · obtain ⟨s0, s2, _⟩ := start_pair (pair_residue mask_ok h0 h2)
      have hj := pair_idx h0 h2
      by_cases hk : idx m = k
      · by_cases ht : m + 2 ∈ I X
        · simp [f, mem_local, hj, hk, ht, h0, h2, hm, s0, s2, prob_on hk]
          ring
        · simp [f, ht]
      · simp [f, mem_local, hk]
    · simp [f, mem_local, h2]
  · simp [f, mem_local, h0]

theorem cover {X n : ℕ} (hX : 0 < X) (hn : n ∈ I X) :
    idx n = Nat.log 2 X ∨ idx n = Nat.log 2 X + 1 := by
  simpa only [blocks, mem_insert, mem_singleton] using idx_mem_blocks hX hn

theorem total_split (a : Family) {X : ℕ} (hX : 0 < X) :
    total a X = T (Nat.log 2 X) (a (Nat.log 2 X)) X +
      T (Nat.log 2 X + 1) (a (Nat.log 2 X + 1)) X := by
  simp only [total, sum_filter, T, R06Coarse.total, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  rcases cover hX hm with e | e <;> simp [R06Coarse.term, active_at a, e]

theorem nominal_split {X : ℕ} (hX : 0 < X) :
    nominal X = M (Nat.log 2 X) X + M (Nat.log 2 X + 1) X := by
  simp only [nominal, sum_filter, M, R06Coarse.nominal_twins, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  rw [nominal_at (Nat.log 2 X) hm, nominal_at (Nat.log 2 X + 1) hm]
  rcases cover hX hm with e | e <;> simp [e]

theorem kernels_split (a : Family) {X : ℕ} (hX : 0 < X) :
    G a X = GW (Nat.log 2 X) (a (Nat.log 2 X)) X +
      GW (Nat.log 2 X + 1) (a (Nat.log 2 X + 1)) X ∧
    Mu X = MW (Nat.log 2 X) X + MW (Nat.log 2 X + 1) X := by
  let k := Nat.log 2 X
  have step (z : ℤ) :
      G a X z = GW k (a k) X z + GW (k+1) (a (k+1)) X z ∧
      Mu X z = MW k X z + MW (k+1) X z := by
    obtain ⟨hg, hm⟩ := kernel_at a k X z
    obtain ⟨hg', hm'⟩ := kernel_at a (k+1) X z
    rw [hg, hg', hm, hm']
    by_cases hz : z.toNat ∈ I X
    · rcases cover hX hz with e | e <;> simp [e, k]
    · simp [G, activeSet, bgSet, g_local, Mu, f, hz]
  exact ⟨funext fun z => (step z).1, funext fun z => (step z).2⟩

theorem conv_sq (X t : ℕ) (u v : Kernel) :
    conv X (u + v) (u + v) t = conv X u u t + conv X v v t + 2 * conv X v u t := by
  have he : conv X (u + v) (u + v) t = conv X u u t + conv X v v t +
      (conv X u v t + conv X v u t) := by
    simp only [conv, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  rw [he, conv_comm X u v t]
  ring

theorem sum_error {x y x' y' b c : ℝ} (hx : |x - x'| ≤ b) (hy : |y - y'| ≤ c) :
    |x + y - (x' + y')| ≤ b + c := by
  rw [show x + y - (x' + y') = (x - x') + (y - y') by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem four_error {x y x' y' u v w b c : ℝ}
    (hx : |x - x'| ≤ b) (hy : |y - y'| ≤ c) (hf : |v - w| ≤ b) (hb : |u - v| ≤ c) :
    |x + y + 2 * u - (x' + y' + 2 * w)| ≤ 3 * (b + c) := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  obtain ⟨hf₁, hf₂⟩ := abs_le.mp hf
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem conv_error {X t : ℕ} {g m u v : Kernel} {b c : ℝ}
    (hg : |conv X g g t - conv X m m t| ≤ b)
    (hu : |conv X u u t - conv X v v t| ≤ c)
    (hf : |conv X g v t - conv X m v t| ≤ b)
    (hb : |conv X u g t - conv X v g t| ≤ c) :
    |conv X (g + u) (g + u) t - conv X (m + v) (m + v) t| ≤ 3 * (b + c) := by
  rw [conv_comm X g v t, conv_comm X m v t] at hf
  rw [conv_sq X t g u, conv_sq X t m v]
  exact four_error hg hu hf hb

theorem costs {k X : ℕ} (hl : Near k X) (hu : Near (k+1) X)
    (hp : (12 : ℝ) ≤ (X : ℝ) ^ (0.001 : ℝ)) :
    bound k + bound (k+1) ≤ (X : ℝ) ^ (0.999 : ℝ) ∧
    3 * (bound k + bound (k+1)) ≤ (X : ℝ) ^ (0.999 : ℝ) := by
  have hx : 0 < X := lt_of_lt_of_le (by decide : 0 < 2) hl.1
  have hb (j : ℕ) (hj : Near j X) : bound j ≤ 2 * (X : ℝ) ^ (0.998 : ℝ) := by
    unfold bound
    exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hj.2.2)
      (by norm_num : (0 : ℝ) ≤ 0.998)).trans (rpow_double_le (by norm_num))
  have hs : 3 * (bound k + bound (k+1)) ≤ (X : ℝ) ^ (0.999 : ℝ) := by
    calc
      _ ≤ 12 * (X : ℝ) ^ (0.998 : ℝ) := by linarith only [hb k hl, hb (k+1) hu]
      _ ≤ (X : ℝ) ^ (0.001 : ℝ) * (X : ℝ) ^ (0.998 : ℝ) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by positivity), show (0.001 : ℝ) + 0.998 = 0.999 by norm_num]
  have hn : 0 ≤ bound k + bound (k+1) := by unfold bound; positivity
  exact ⟨by linarith only [hn, hs], hs⟩

theorem finish (a : Family) (ha : ∀ᶠ k : ℕ in atTop, Tests k (a (k-1)) (a k)) :
    GoodLabels a := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp ha
  have hp : Tendsto (fun X : ℕ => (X : ℝ) ^ (0.001 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).comp tendsto_natCast_atTop_atTop
  unfold GoodLabels
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (scale K),
    hp.eventually (eventually_ge_atTop 12)] with X hX hKX hpow
  let k := Nat.log 2 X
  have hx : 0 < X := by omega
  have hk : K ≤ k := by
    calc
      K = Nat.log 2 (scale K) := by
        symm
        apply Nat.log_eq_of_pow_le_of_lt_pow (show scale K ≤ scale K from le_rfl)
        change scale K < scale (K + 1)
        rw [scale_succ]
        have := scale_pos K
        omega
      _ ≤ k := Nat.log_monotone hKX
  have hl : Near k X := ⟨hX, (scale_bounds hx (show k ∈ blocks X by simp [blocks, k])).2⟩
  have hu : Near (k+1) X :=
    ⟨hX, (scale_bounds hx (show k+1 ∈ blocks X by simp [blocks, k])).2⟩
  have L := hK k hk
  have R := hK (k+1) (by omega)
  obtain ⟨ht, hc⟩ := costs hl hu hpow
  constructor
  · rw [total_split a hx, nominal_split hx]
    exact (sum_error (L.1 X hl) (R.1 X hu)).trans ht
  · intro t hj
    obtain ⟨hg, hm⟩ := kernels_split a hx
    rw [hg, hm]
    obtain ⟨ls, _, lf⟩ := L.2 X t hl hj
    obtain ⟨rs, rb, _⟩ := R.2 X t hu hj
    exact (conv_error ls rs lf rb).trans hc

end LabelJoin

theorem global_labels (h : ∀ᶠ k : ℕ in atTop, ∀ p : Labels (k-1), ∃ a : Labels k,
    (∀ X, Near k X → |R06Coarse.total (localMask k) (box k) (I X)
      (R06Coarse.twinWeight (I X)) a - R06Coarse.nominal (localMask k) (box k) (prob k)
      (I X) (R06Coarse.twinWeight (I X))| ≤ (scale k : ℝ) ^ (0.998 : ℝ)) ∧
    ∀ X t, Near k X → t ∈ J X →
      let g := GW k a X
      let m := MW k X
      let u := GW (k-1) p X
      let v := MW (k+1) X
      |conv X g g t - conv X m m t| ≤ (scale k : ℝ) ^ (0.998 : ℝ) ∧
      |conv X g u t - conv X m u t| ≤ (scale k : ℝ) ^ (0.998 : ℝ) ∧
      |conv X g v t - conv X m v t| ≤ (scale k : ℝ) ^ (0.998 : ℝ)) :
    ∃ a : Family, GoodLabels a := by
  obtain ⟨a, ha⟩ := LabelJoin.connect h
  exact ⟨a, LabelJoin.finish a ha⟩

end
end R06Model
