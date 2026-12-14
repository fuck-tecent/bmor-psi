import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2BoxMain
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3WideBV

/-!
`Part2Main`: Complete proof of Part 2 (`part2_theorem : Part2Stmt`, Pascadi 2025 Theorem 1.5),
combining:
- `SmoothGrh.smooth_small_q_ap_bound` for `q ≤ x^(1/2 - ε/4)`,
- Dyadic `Q_j ∈ [x^(1/2 - ε/4), Q]` decomposition,
- Disjoint `(e, p₁, p₂, i_u, i_v, i_m)` smooth box partition (`Part2Factor`),
- `Part2BoxMain.bilApDisc_box_power_bound` for every box,
- `trivial_tail_ap_disc_bound` for the 5 negligible remainder tails,
- `SmoothGrh.smoothSet_card_lower_polylog` for the CEP lower bound on `|Smooth(x, y)|`.
-/

noncomputable section

namespace MaynardPascadi.Part2Main

open Finset Filter MeasureTheory Set Real
open scoped BigOperators Classical
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2BoxMain

/-! ### 1. Discrepancy on a general modulus set `Qset` and trivial tail bound -/

/-- `L¹` AP discrepancy of a finite set `S ⊆ ℕ` summed over moduli `q ∈ Qset`. -/
def apDiscOn (S Qset : Finset ℕ) (a : ℤ) : ℝ :=
  ∑ q ∈ Qset,
    |((S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      ((S.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)|

theorem apDiscOn_union_le {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (Qset : Finset ℕ) (a : ℤ) :
    apDiscOn (S₁ ∪ S₂) Qset a ≤ apDiscOn S₁ Qset a + apDiscOn S₂ Qset a := by
  unfold apDiscOn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h1 : (((S₁ ∪ S₂).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) =
      ((S₁.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
      ((S₂.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by
    exact_mod_cast (by rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))])
  have h2 : (((S₁ ∪ S₂).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) =
      ((S₁.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) +
      ((S₂.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) := by
    exact_mod_cast (by rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))])
  have hEq : (((S₁ ∪ S₂).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      (((S₁ ∪ S₂).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) =
      (((S₁.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((S₁.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) +
      (((S₂.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((S₂.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)) := by
    rw [h1, h2, add_div]; ring
  rw [hEq]; exact abs_add_le _ _

theorem apDiscOn_biUnion_le {ι : Type*} (I : Finset ι) (F : ι → Finset ℕ)
    (hdisj : (I : Set ι).PairwiseDisjoint F) (Qset : Finset ℕ) (a : ℤ) :
    apDiscOn (I.biUnion F) Qset a ≤ ∑ i ∈ I, apDiscOn (F i) Qset a := by
  induction I using Finset.induction_on with
  | empty => simp [apDiscOn]
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hdisj_is : Disjoint (F i) (s.biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h => his (h ▸ hj))
    have hdisj_s : (s : Set ι).PairwiseDisjoint F :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    linarith [apDiscOn_union_le hdisj_is Qset a, ih hdisj_s]

theorem apDiscOn_prod_eq_bilApDisc {Kset Mset Qset : Finset ℕ} {a : ℤ}
    (hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((Kset ×ˢ Mset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :
    apDiscOn ((Kset ×ˢ Mset).image (fun p => p.1 * p.2)) Qset a =
      bilApDisc Qset Kset Mset (fun _ => 1) (fun _ => 1) a := by
  unfold apDiscOn bilApDisc
  refine Finset.sum_congr rfl fun q _ => ?_
  have hcard1 :
      ((((Kset ×ˢ Mset).image (fun p => p.1 * p.2)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) =
      ∑ k ∈ Kset, ∑ m ∈ Mset, if ((k * m : ℕ) : ZMod q) = (a : ZMod q) then (1 : ℝ) * 1 else 0 := by
    rw [← Finset.sum_product']
    have hfil : ((Kset ×ˢ Mset).image (fun p => p.1 * p.2)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) =
        ((Kset ×ˢ Mset).filter (fun p => ((p.1 * p.2 : ℕ) : ZMod q) = (a : ZMod q))).image (fun p => p.1 * p.2) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, int_dvd_sub_iff_zmod_eq]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, hq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hq⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hq⟩
    rw [hfil, Finset.card_image_of_injOn (hinj.mono (by intro p hp; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1))]
    rw [← Finset.sum_filter]; simp
  have hcard2 :
      ((((Kset ×ˢ Mset).image (fun p => p.1 * p.2)).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) =
      (1 / (Nat.totient q : ℝ)) *
        ∑ k ∈ Kset, ∑ m ∈ Mset, if Nat.Coprime (k * m) q then (1 : ℝ) * 1 else 0 := by
    rw [← Finset.sum_product']
    have hfil : ((Kset ×ˢ Mset).image (fun p => p.1 * p.2)).filter (fun n : ℕ => Nat.Coprime n q) =
        ((Kset ×ˢ Mset).filter (fun p => Nat.Coprime (p.1 * p.2) q)).image (fun p => p.1 * p.2) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, hq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hq⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hq⟩
    rw [hfil, Finset.card_image_of_injOn (hinj.mono (by intro p hp; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1))]
    rw [← Finset.sum_filter]; simp [div_eq_mul_inv, mul_comm]
  rw [hcard1, hcard2]

/-- Trivial `L¹` AP discrepancy bound for any subset `T ⊆ Icc 1 ⌊x⌋₊` and `Qset ⊆ Icc 1 Q_hi`:
`apDiscOn T Qset a ≤ Q_hi + C_δ * |T| * (x + |a|)^δ` (for `Q_hi ≤ x`). -/
theorem trivial_tail_ap_disc_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} {Q_hi : ℕ} {T Qset : Finset ℕ} {a : ℤ},
      1 ≤ x → 1 ≤ Q_hi → (Q_hi : ℝ) ≤ x →
      T ⊆ Finset.Icc 1 ⌊x⌋₊ → Qset ⊆ Finset.Icc 1 Q_hi →
      apDiscOn T Qset a ≤ (Q_hi : ℝ) + C * (T.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ := by
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow hδ
  obtain ⟨Cφ, hCφ, hφ⟩ := sum_inv_totient_le_rpow hδ
  refine ⟨Cτ + Cφ, by positivity, ?_⟩
  intro x Q_hi T Qset a hx1 hQ1 hQx hT hQset
  unfold apDiscOn
  have h1 : (∑ q ∈ Qset,
      |((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((T.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)|) ≤
      (∑ q ∈ Qset, ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) +
      (∑ q ∈ Qset, (T.card : ℝ) / (Nat.totient q : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    refine add_le_add le_rfl ?_
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun n : ℕ => Nat.Coprime n q) T))
      (Nat.cast_nonneg _)
  refine h1.trans ?_
  have hpart2 : (∑ q ∈ Qset, (T.card : ℝ) / (Nat.totient q : ℝ)) ≤
      Cφ * (T.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ := by
    have hsum : (∑ q ∈ Qset, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ Cφ * (Q_hi : ℝ) ^ δ := by
      calc (∑ q ∈ Qset, (1 : ℝ) / (Nat.totient q : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 Q_hi, (1 : ℝ) / (Nat.totient q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hQset fun _ _ _ => by positivity
        _ ≤ Cφ * (Q_hi : ℝ) ^ δ := hφ Q_hi hQ1
    calc (∑ q ∈ Qset, (T.card : ℝ) / (Nat.totient q : ℝ))
        = (T.card : ℝ) * ∑ q ∈ Qset, (1 : ℝ) / (Nat.totient q : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (T.card : ℝ) * (Cφ * (Q_hi : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (T.card : ℝ) * (Cφ * (x + (a.natAbs : ℝ)) ^ δ) := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) a.natAbs]
      _ = Cφ * (T.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ := by ring
  have hpart1 : (∑ q ∈ Qset, ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) ≤
      (Q_hi : ℝ) + Cτ * (T.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ := by
    have hswap : (∑ q ∈ Qset, ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) =
        ∑ n ∈ T, ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hsplit : (∑ n ∈ T, ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) =
        (∑ n ∈ T.filter (fun n : ℕ => (n : ℤ) = a), ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) +
        (∑ n ∈ T.filter (fun n : ℕ => (n : ℤ) ≠ a), ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun n : ℕ => (n : ℤ) = a)]
    rw [hsplit]
    have heq_part : (∑ n ∈ T.filter (fun n : ℕ => (n : ℤ) = a),
        ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) ≤ (Q_hi : ℝ) := by
      have hcard1 : (T.filter (fun n : ℕ => (n : ℤ) = a)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ => ?_
        have h1' := (Finset.mem_filter.mp hn₁).2
        have h2' := (Finset.mem_filter.mp hn₂).2
        exact Int.ofNat.inj (h1'.trans h2'.symm)
      have hterm : ∀ n ∈ T.filter (fun n : ℕ => (n : ℤ) = a),
          ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤ (Q_hi : ℝ) := fun n _ => by
        have h1' : (Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card ≤ Q_hi :=
          (Finset.card_le_card ((Finset.filter_subset _ _).trans hQset)).trans_eq (by simp)
        exact_mod_cast h1'
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard1R : ((T.filter (fun n : ℕ => (n : ℤ) = a)).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      nlinarith [Nat.cast_nonneg (α := ℝ) Q_hi]
    have hne_part : (∑ n ∈ T.filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) ≤
        Cτ * (T.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ := by
      have hterm : ∀ n ∈ T.filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
            Cτ * (x + (a.natAbs : ℝ)) ^ δ := by
        intro n hn
        have hnT : n ∈ T := (Finset.mem_filter.mp hn).1
        have hne : (n : ℤ) - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hn).2
        have hd_pos : 1 ≤ ((n : ℤ) - a).natAbs := Int.natAbs_pos.mpr hne
        have hsub : Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) ⊆ (((n : ℤ) - a).natAbs).divisors := by
          intro q hq
          have h1' := Finset.mem_filter.mp hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hQset h1'.1)).1
          exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp h1'.2, by omega⟩
        have hcard : ((Qset.filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
            ((((n : ℤ) - a).natAbs).divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        have habs_le : ((((n : ℤ) - a).natAbs : ℕ) : ℝ) ≤ x + (a.natAbs : ℝ) := by
          have hn_le : (n : ℝ) ≤ x :=
            (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp (hT hnT)).2).trans (Nat.floor_le (by linarith))
          have htri : (((n : ℤ) - a).natAbs : ℕ) ≤ n + a.natAbs := by
            have := Int.natAbs_sub_le (n : ℤ) a; simpa using this
          have htriR : ((((n : ℤ) - a).natAbs : ℕ) : ℝ) ≤ (n : ℝ) + (a.natAbs : ℝ) := by exact_mod_cast htri
          linarith
        refine hcard.trans ((hτ _ hd_pos).trans ?_)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) habs_le hδ.le) hCτ.le
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((T.filter (fun n : ℕ => (n : ℤ) ≠ a)).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      calc ((T.filter (fun n : ℕ => (n : ℤ) ≠ a)).card : ℝ) * (Cτ * (x + (a.natAbs : ℝ)) ^ δ)
          ≤ (T.card : ℝ) * (Cτ * (x + (a.natAbs : ℝ)) ^ δ) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = Cτ * (T.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ := by ring
    linarith
  linarith

private theorem clog_two_add_one_le (n : ℕ) {X : ℝ} (hX1 : 1 ≤ X) (hnX : (n : ℝ) ≤ X) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 4 * (1 + Real.log X) := by
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
  by_cases hn1 : n ≤ 1
  · have hc0 : Nat.clog 2 n = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;> simp
    rw [hc0]; norm_num; linarith only [hlogX_nn]
  · push Not at hn1
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn1
    have hpow : 2 ^ (Nat.clog 2 n - 1) < n := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ X :=
      le_trans (by exact_mod_cast hpow.le) hnX
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n - 1)) hpowR
    rw [Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hpos]; simp
    rw [hcast] at hlog
    push_cast
    nlinarith only [hlog, hlog2, hlogX_nn, show (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) - 1 by
      have : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hpos
      linarith only [this]]

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith only [hnn]
    linarith only [hunion, ih]

private theorem mul6_le_mul6 {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) :
    a1 * a2 * a3 * a4 * a5 * a6 ≤ b1 * b2 * b3 * b4 * b5 * b6 := by
  have hb1 : 0 ≤ b1 := ha1.trans h1
  have hb2 : 0 ≤ b2 := ha2.trans h2
  have hb3 : 0 ≤ b3 := ha3.trans h3
  have hb4 : 0 ≤ b4 := ha4.trans h4
  have hb5 : 0 ≤ b5 := ha5.trans h5
  exact mul_le_mul
    (mul_le_mul
      (mul_le_mul
        (mul_le_mul (mul_le_mul h1 h2 ha2 hb1) h3 ha3 (mul_nonneg hb1 hb2))
        h4 ha4 (mul_nonneg (mul_nonneg hb1 hb2) hb3))
      h5 ha5 (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4))
    h6 ha6 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4) hb5)

private def oddDivProp (e p₂ Y m : ℕ) : Prop :=
  2 ^ e ∣ m ∧ Odd (m / 2 ^ e) ∧ ∀ q ∈ (m / 2 ^ e).primeFactors, p₂ ≤ q ∧ q ≤ Y

/-! ### 2. Single dyadic `Q_dy ∈ [x^(1/2 - ε/4), x^(5/8 - ε)]` smooth AP discrepancy bound -/

set_option maxHeartbeats 2400000 in
/-- Power-saving AP discrepancy bound for `smoothSet x y` over a single dyadic modulus set
`Qset ⊆ [Q_dy, 2 * Q_dy]` with `x^(1/2 - ε/4) ≤ Q_dy ≤ x^(5/8 - ε)`. -/
private theorem smooth_dyadic_Q_ap_bound (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let η_box : ℝ := ε / 100000
    let C_exp : ℝ := max 100000000 (100000000 / ε)
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ {x y Q_dy : ℝ} {Qset : Finset ℕ},
        X₀ ≤ x → (Real.log x) ^ C_exp ≤ y → y ≤ x ^ (1 / C_exp) →
        x ^ ((1 : ℝ) / 2 - ε / 4) ≤ Q_dy → Q_dy ≤ x ^ ((5 : ℝ) / 8 - ε) →
        (∀ q ∈ Qset, Q_dy ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q_dy ∧ q.Coprime a.natAbs) →
        apDiscOn (smoothSet x y) Qset a ≤ C * x ^ (1 - η_box / 2) := by
  set κ : ℝ := ε / 1000
  set w : ℝ := ε / 1000
  set η_box : ℝ := ε / 100000
  set C_exp : ℝ := max 100000000 (100000000 / ε)
  set δ_tr : ℝ := η_box / 10
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hη_pos : 0 < η_box := by dsimp only [η_box]; positivity
  have hδtr_pos : 0 < δ_tr := by dsimp only [δ_tr]; positivity
  have hCexp_ge : 100000000 / ε ≤ C_exp := le_max_right _ _
  have h1C_le : 1 / C_exp ≤ η_box / 1000 := by
    have h1 : 1000 / η_box = 100000000 / ε := by dsimp only [η_box]; field_simp [hε.ne']; norm_num
    rw [← h1] at hCexp_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hη_pos).mp hCexp_ge
    linarith
  obtain ⟨C_box, hCbox, X₀_box, _, hBox⟩ := bilApDisc_box_power_bound a ha hε hε1
  obtain ⟨C_tr, hCtr, hTriv⟩ := trivial_tail_ap_disc_bound hδtr_pos
  obtain ⟨X₀_sp1, _, hSp1⟩ := small_p1_tail_card_bound
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_box ≤ x ∧ X₀_sp1 ≤ x ∧
      (4 : ℝ) ≤ x ^ η_box ∧
      (4 : ℝ) ≤ (Real.log x) ^ (250 : ℝ) ∧
      (Real.log x) ^ (250 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) ∧
      (2 : ℝ) * (a.natAbs : ℝ) ≤ x ∧
      (2 : ℝ) ≤ x ^ w ∧ (4 : ℝ) ≤ x ^ κ ∧
      (8 : ℝ) * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) ≤ x ^ (1 - w - κ) / 2 ∧
      (1 + Real.log (2 * x)) ^ 4 ≤ x ^ (η_box / 2) ∧
      (Real.log x) ^ (C_exp : ℝ) ≥ 4 := by
    have hlog4 : ∀ᶠ x : ℝ in atTop, (1 + Real.log (2 * x)) ^ 4 ≤ x ^ (η_box / 2) := by
      have hlo := (isLittleO_log_rpow_rpow_atTop 4 (show (0 : ℝ) < η_box / 4 by positivity)).bound
        (show (0 : ℝ) < 1 by norm_num)
      have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < η_box / 4 by positivity)).eventually_ge_atTop ((2 + Real.log 2) ^ 4)
      filter_upwards [hlo, hpow, eventually_ge_atTop (3 : ℝ)] with x hx1 hx2 hx3
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have h1log : 1 ≤ Real.log x := by
        have := Real.exp_one_lt_d9
        linarith [Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < x), Real.log_exp 1]
      have hlog1 : 1 + Real.log (2 * x) ≤ (2 + Real.log 2) * Real.log x := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
        nlinarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx1
      have h4 : (Real.log x) ^ (4 : ℕ) ≤ x ^ (η_box / 4) := by simpa [Real.rpow_natCast] using hx1
      have hlog1_nn : 0 ≤ 1 + Real.log (2 * x) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith)
        linarith
      calc (1 + Real.log (2 * x)) ^ 4 ≤ ((2 + Real.log 2) * Real.log x) ^ 4 := pow_le_pow_left₀ hlog1_nn hlog1 4
        _ = (2 + Real.log 2) ^ 4 * (Real.log x) ^ 4 := mul_pow _ _ _
        _ ≤ x ^ (η_box / 4) * x ^ (η_box / 4) := mul_le_mul hx2 h4 (by positivity) (by positivity)
        _ = x ^ (η_box / 2) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hlog250 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (250 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) := by
      have hlo := (isLittleO_log_rpow_rpow_atTop (250 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000)).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [hlo, eventually_ge_atTop (3 : ℝ)] with x hx1 hx3
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx1
      exact hx1
    have hodd_gap : ∀ᶠ x : ℝ in atTop, (8 : ℝ) * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) ≤ x ^ (1 - w - κ) / 2 := by
      have hexp : 0 < (1 - w - κ) - ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) := by
        dsimp only [κ, w, η_box] at h1C_le ⊢; linarith
      filter_upwards [(tendsto_rpow_atTop hexp).eventually_ge_atTop 16, eventually_ge_atTop (16 : ℝ)] with x hx hx16
      rw [le_div_iff₀ (by norm_num)]
      calc 8 * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) * 2
          = 16 * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) := by ring
        _ ≤ x ^ ((1 - w - κ) - ((5 : ℝ) / 8 - ε + κ + 1 / C_exp)) * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) := by gcongr
        _ = x ^ (1 - w - κ) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
    filter_upwards
      [eventually_ge_atTop X₀_box, eventually_ge_atTop X₀_sp1,
       (tendsto_rpow_atTop hη_pos).eventually_ge_atTop 4,
       (Real.tendsto_log_atTop.eventually_ge_atTop 2),
       hlog250, eventually_ge_atTop (2 * (a.natAbs : ℝ)),
       (tendsto_rpow_atTop hw_pos).eventually_ge_atTop 2,
       (tendsto_rpow_atTop hκ_pos).eventually_ge_atTop 4,
       hodd_gap, hlog4] with x h1 h2 h3 hlog2 h5 h6 h7 h8 h9 h10
    have h4 : (4 : ℝ) ≤ (Real.log x) ^ (250 : ℝ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (250 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (Real.log x) ^ (250 : ℝ) := Real.rpow_le_rpow (by norm_num) hlog2 (by norm_num)
    have h11 : (Real.log x) ^ (C_exp : ℝ) ≥ 4 := by
      have hC2 : (2 : ℝ) ≤ C_exp := by linarith [le_max_left (100000000 : ℝ) (100000000 / ε)]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ C_exp := Real.rpow_le_rpow_of_exponent_le (by norm_num) hC2
        _ ≤ (Real.log x) ^ C_exp := Real.rpow_le_rpow (by norm_num) hlog2 (by linarith)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀_raw, hX₀_raw⟩ := hev
  set X₀ : ℝ := max 16 (max X₀_box (max X₀_sp1 X₀_raw))
  obtain ⟨C_fin, hCfin_eq⟩ : ∃ c : ℝ, c = 50000 * C_box + 2 + 200 * C_tr := ⟨_, rfl⟩
  refine ⟨C_fin, by rw [hCfin_eq]; positivity, X₀, le_max_left 16 _, ?_⟩
  intro x y Q_dy Qset hxX0 hy_lo hy_hi hQ_lo hQ_hi hQset
  obtain ⟨hx_box, hx_sp1, hx_4η, hx_log250_ge, hx_log250_le, hx_2a, hx_2w, hx_4κ, hx_gap, hx_log4, hx_logC⟩ :=
    hX₀_raw x ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 16 _).trans hxX0)))
  have hx16 : (16 : ℝ) ≤ x := (le_max_left 16 _).trans hxX0
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQ_pos : 0 < Q_dy := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQ_lo
  have hQ1 : 1 ≤ Q_dy := (Real.one_le_rpow hx1 (by linarith only [hε1])).trans hQ_lo
  have hy4 : 4 ≤ y := hx_logC.trans hy_lo
  have hY_ge4 : 4 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy4)
  set Y : ℕ := ⌊y⌋₊
  have hY_le_y : (Y : ℝ) ≤ y := Nat.floor_le (by linarith only [hy4])
  have hY_hi : (Y : ℝ) ≤ x ^ (1 / C_exp) := hY_le_y.trans hy_hi
  have hY_hi_100 : (Y : ℝ) ≤ x ^ ((1 : ℝ) / 100) :=
    hY_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [η_box] at h1C_le; linarith only [h1C_le, hε1]))
  -- Define `(1 + Δ)`-adic box parameters:
  set Δ : ℝ := x ^ (-η_box)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hxpos _
  have hΔ_le_qtr : Δ ≤ 1 / 4 := by
    dsimp only [Δ]; rw [Real.rpow_neg hxpos.le, inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [hx_4η]
  have h1Δ_le2 : 1 + Δ ≤ 2 := by linarith only [hΔ_le_qtr]
  have h1Δ2_le2 : (1 + Δ) ^ 2 ≤ 2 := by nlinarith only [hΔ_pos, hΔ_le_qtr]
  have h1Δ3_le2 : (1 + Δ) ^ 3 ≤ 2 := by
    have hsq : (1 + Δ) ^ 2 ≤ 25 / 16 := by nlinarith only [hΔ_pos, hΔ_le_qtr]
    nlinarith only [hsq, hΔ_pos, hΔ_le_qtr]
  set U_thr : ℕ := ⌈x ^ ((3 : ℝ) / 8 + κ)⌉₊
  set V_thr : ℕ := ⌈Q_dy / x ^ ((3 : ℝ) / 8)⌉₊
  set W_pow : ℕ := ⌊x ^ (2 * w)⌋₊
  set E_max : ℕ := Nat.clog 2 ⌈x ^ κ⌉₊
  set Y_low : ℕ := ⌊(Real.log x) ^ (250 : ℝ)⌋₊
  have hUthr_ge : x ^ ((3 : ℝ) / 8 + κ) ≤ (U_thr : ℝ) := Nat.le_ceil _
  have hUthr_le : (U_thr : ℝ) ≤ 2 * x ^ ((3 : ℝ) / 8 + κ) := by
    have h1 : 1 ≤ x ^ ((3 : ℝ) / 8 + κ) := Real.one_le_rpow hx1 (by positivity)
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ x ^ ((3 : ℝ) / 8 + κ) by positivity)
    linarith only [h1, hlt]
  have hV_base_ge : x ^ ((1 : ℝ) / 10) ≤ Q_dy / x ^ ((3 : ℝ) / 8) := by
    calc x ^ ((1 : ℝ) / 10) ≤ x ^ ((1 : ℝ) / 2 - ε / 4) / x ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
      _ ≤ Q_dy / x ^ ((3 : ℝ) / 8) := by gcongr
  have hVthr_ge : Q_dy / x ^ ((3 : ℝ) / 8) ≤ (V_thr : ℝ) := Nat.le_ceil _
  have hVthr_le : (V_thr : ℝ) ≤ 2 * (Q_dy / x ^ ((3 : ℝ) / 8)) := by
    have h1 : 1 ≤ Q_dy / x ^ ((3 : ℝ) / 8) := (Real.one_le_rpow hx1 (by norm_num)).trans hV_base_ge
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Q_dy / x ^ ((3 : ℝ) / 8) by positivity)
    linarith only [h1, hlt]
  have hUthr2 : 2 ≤ U_thr := by
    have h2 : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 8 + κ) := by
      have : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := this
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num)
        _ ≤ x ^ ((3 : ℝ) / 8 + κ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hκ_pos])
    exact_mod_cast h2.trans hUthr_ge
  have hVthr2 : 2 ≤ V_thr := by
    have h2 : (2 : ℝ) ≤ Q_dy / x ^ ((3 : ℝ) / 8) := by
      calc (2 : ℝ) ≤ x ^ w := hx_2w
        _ ≤ x ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [w]; linarith)
        _ ≤ Q_dy / x ^ ((3 : ℝ) / 8) := hV_base_ge
    exact_mod_cast h2.trans hVthr_ge
  have hWpow1 : 1 ≤ W_pow := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hx1 (by positivity))
  have hYlow4 : 4 ≤ Y_low := Nat.le_floor (by exact_mod_cast hx_log250_ge)
  -- Step counts for `(1 + Δ)`-adic grids:
  set B_u : ℝ := (U_thr : ℝ)
  set B_v : ℝ := (V_thr : ℝ)
  have hBu_pos : 0 < B_u := Nat.cast_pos.mpr (by omega)
  have hBv_pos : 0 < B_v := Nat.cast_pos.mpr (by omega)
  set J_u : ℕ := ⌈2 * Real.log (2 * (Y : ℝ)) / Δ⌉₊ + 1
  set J_v : ℕ := J_u
  set J_m : ℕ := ⌈2 * Real.log (x ^ (2 * w)) / Δ⌉₊ + 1
  -- Index tuple type `(e, p₁, p₂, i_u, i_v, i_m)`:
  let P1_set : Finset ℕ := (Finset.Icc (Y_low + 1) Y).filter Nat.Prime
  let P2_set : Finset ℕ := (Finset.Icc 1 Y).filter Nat.Prime
  let UOf : ℕ → ℝ := fun i_u => B_u * (1 + Δ) ^ i_u
  let VOf : ℕ → ℝ := fun i_v => B_v * (1 + Δ) ^ i_v
  let BmOf : ℕ → ℕ → ℝ := fun i_u i_v => (x / (UOf i_u * VOf i_v)) * x ^ (-2 * w)
  let MOf : ℕ → ℕ → ℕ → ℝ := fun i_u i_v i_m => BmOf i_u i_v * (1 + Δ) ^ i_m
  let LOf : ℕ → ℕ → ℕ := fun p₁ i_u => ⌈(boxLo B_u Δ i_u : ℝ) / (p₁ : ℝ)⌉₊
  let ROf : ℕ → ℕ → ℕ := fun p₁ i_u => min (U_thr - 1) (boxHi B_u Δ i_u / p₁)
  let RawIdx := Finset.range E_max ×ˢ P1_set ×ˢ P2_set ×ˢ Finset.range J_u ×ˢ Finset.range J_v ×ˢ Finset.range J_m
  let I_boxes := RawIdx.filter fun t =>
    let p₁ := t.2.1; let p₂ := t.2.2.1; let i_u := t.2.2.2.1; let i_v := t.2.2.2.2.1; let i_m := t.2.2.2.2.2
    p₁ ≤ p₂ ∧
    UOf i_u ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) ∧
    VOf i_v ≤ (Q_dy / x ^ ((3 : ℝ) / 8)) * x ^ κ ∧
    UOf i_u * VOf i_v * MOf i_u i_v i_m * (1 + Δ) ^ 3 ≤ x ∧
    1 ≤ LOf p₁ i_u ∧ LOf p₁ i_u ≤ ROf p₁ i_u
  let UboxOf : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Finset ℕ := fun t =>
    let p₁ := t.2.1; let i_u := t.2.2.2.1
    ((Finset.Icc (LOf p₁ i_u) (ROf p₁ i_u)).filter (fun u₀ => (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ Odd u₀)).image (fun u₀ => p₁ * u₀)
  let VboxOf : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Finset ℕ := fun t =>
    let p₁ := t.2.1; let p₂ := t.2.2.1; let i_v := t.2.2.2.2.1
    (Finset.Icc (boxLo B_v Δ i_v) (boxHi B_v Δ i_v)).filter fun v =>
      Odd v ∧ p₂ ∣ v ∧ 1 ≤ v / p₂ ∧ v / p₂ < V_thr ∧
      (∀ q ∈ (v / p₂).primeFactors, p₁ ≤ q ∧ q ≤ p₂) ∧ powPart v ≤ W_pow
  let MboxOf : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Finset ℕ := fun t =>
    (Finset.Icc (boxLo (BmOf t.2.2.2.1 t.2.2.2.2.1) Δ t.2.2.2.2.2) (boxHi (BmOf t.2.2.2.1 t.2.2.2.2.1) Δ t.2.2.2.2.2)).filter
      (oddDivProp t.1 t.2.2.1 Y)
  let KsetOf : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Finset ℕ := fun t =>
    (UboxOf t ×ˢ VboxOf t).image (fun uv => uv.1 * uv.2)
  let BoxOf : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Finset ℕ := fun t =>
    (KsetOf t ×ˢ MboxOf t).image (fun km => km.1 * km.2)
  -- Helper: every `(u, v, m) ∈ UboxOf t × VboxOf t × MboxOf t` for `t ∈ I_boxes` yields a `ValidTriple` with `k₂ = 1`!
  have htriple_of_mem : ∀ t ∈ I_boxes, ∀ u ∈ UboxOf t, ∀ v ∈ VboxOf t, ∀ m ∈ MboxOf t,
      let e := t.1; let p₁ := t.2.1; let p₂ := t.2.2.1
      let i_u := t.2.2.2.1; let i_v := t.2.2.2.2.1; let i_m := t.2.2.2.2.2
      ValidTriple Y U_thr V_thr 1 p₁ p₂ u v (m / 2 ^ e) ∧
      2 ^ e ∣ m ∧ 2 ^ e * (u * v * (m / 2 ^ e)) = u * v * m ∧
      Odd (u * v * (m / 2 ^ e)) ∧
      u ∈ Finset.Icc (boxLo B_u Δ i_u) (boxHi B_u Δ i_u) ∧
      v ∈ Finset.Icc (boxLo B_v Δ i_v) (boxHi B_v Δ i_v) ∧
      m ∈ Finset.Icc (boxLo (BmOf i_u i_v) Δ i_m) (boxHi (BmOf i_u i_v) Δ i_m) ∧
      u * v * m ∈ smoothSet x y := by
    intro t ht u hu v hv m hm e p₁ p₂ i_u i_v i_m
    have ht_f := Finset.mem_filter.mp ht
    have ht_r := ht_f.1
    have hp1_mem : p₁ ∈ P1_set := (Finset.mem_product.mp (Finset.mem_product.mp ht_r).2).1
    have hp2_mem : p₂ ∈ P2_set := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp ht_r).2).2).1
    have hp1 : p₁.Prime := (Finset.mem_filter.mp hp1_mem).2
    have hp2 : p₂.Prime := (Finset.mem_filter.mp hp2_mem).2
    have hp1_ge3 : 3 ≤ p₁ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1_mem).1).1; omega
    have hp1_odd : Odd p₁ := hp1.odd_of_ne_two (by omega)
    have hp12 : p₁ ≤ p₂ := ht_f.2.1
    have hp2_leY : p₂ ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2_mem).1).2
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    have hu₀_f := Finset.mem_filter.mp hu₀
    have hu₀_I := Finset.mem_Icc.mp hu₀_f.1
    have hu_in_box : p₁ * u₀ ∈ Finset.Icc (boxLo B_u Δ i_u) (boxHi B_u Δ i_u) := by
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have h1 : (boxLo B_u Δ i_u : ℝ) / (p₁ : ℝ) ≤ (u₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hu₀_I.1)
        have h2 : (boxLo B_u Δ i_u : ℝ) ≤ ((p₁ * u₀ : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; exact (div_le_iff₀ (Nat.cast_pos.mpr hp1.pos)).mp h1 |>.trans_eq (mul_comm _ _)
        exact_mod_cast h2
      · have h1 : u₀ ≤ boxHi B_u Δ i_u / p₁ := hu₀_I.2.trans (min_le_right _ _)
        exact (Nat.le_div_iff_mul_le hp1.pos).mp h1 |>.trans_eq' (mul_comm _ _)
    have hu_ge_U : U_thr ≤ p₁ * u₀ := by
      have h1' : (U_thr : ℝ) ≤ (boxLo B_u Δ i_u : ℝ) := by
        calc (U_thr : ℝ) = B_u * 1 := by ring
          _ ≤ B_u * (1 + Δ) ^ i_u := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [hΔ_pos])) hBu_pos.le
          _ ≤ (boxLo B_u Δ i_u : ℝ) := Nat.le_ceil _
      exact (by exact_mod_cast h1' : U_thr ≤ boxLo B_u Δ i_u).trans (Finset.mem_Icc.mp hu_in_box).1
    have hu_div : (p₁ * u₀) / p₁ = u₀ := Nat.mul_div_right u₀ hp1.pos
    have hu₀_ge1 : 1 ≤ u₀ := le_trans ht_f.2.2.2.2.2.1 hu₀_I.1
    have hu₀_lt : u₀ < U_thr := by have := hu₀_I.2.trans (min_le_left _ _); omega
    have hv_f := Finset.mem_filter.mp hv
    have hv_ge_V : V_thr ≤ v := by
      have h1' : (V_thr : ℝ) ≤ (boxLo B_v Δ i_v : ℝ) := by
        calc (V_thr : ℝ) = B_v * 1 := by ring
          _ ≤ B_v * (1 + Δ) ^ i_v := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [hΔ_pos])) hBv_pos.le
          _ ≤ (boxLo B_v Δ i_v : ℝ) := Nat.le_ceil _
      exact (by exact_mod_cast h1' : V_thr ≤ boxLo B_v Δ i_v).trans (Finset.mem_Icc.mp hv_f.1).1
    have hm_f := Finset.mem_filter.mp hm
    have hm_p : 2 ^ e ∣ m ∧ Odd (m / 2 ^ e) ∧ ∀ q ∈ (m / 2 ^ e).primeFactors, p₂ ≤ q ∧ q ≤ Y := hm_f.2
    have hm'_pos : 1 ≤ m / 2 ^ e := hm_p.2.1.pos
    have hv_pos : 0 < v := by omega
    have h2e_mul : 2 ^ e * (p₁ * u₀ * v * (m / 2 ^ e)) = p₁ * u₀ * v * m := by
      have hm_eq := Nat.mul_div_cancel' hm_p.1
      calc 2 ^ e * (p₁ * u₀ * v * (m / 2 ^ e)) = p₁ * u₀ * v * (2 ^ e * (m / 2 ^ e)) := by ring
        _ = p₁ * u₀ * v * m := by rw [hm_eq]
    have hodd_prod : Odd (p₁ * u₀ * v * (m / 2 ^ e)) :=
      ((hp1_odd.mul hu₀_f.2.2).mul hv_f.2.1).mul hm_p.2.1
    have hvt : ValidTriple Y U_thr V_thr 1 p₁ p₂ (p₁ * u₀) v (m / 2 ^ e) := by
      refine ⟨hp1, hp2, hp12, hp2_leY, dvd_mul_right p₁ u₀, hv_f.2.2.1, hm'_pos,
        by rw [hu_div]; exact hu₀_ge1, by rw [hu_div]; exact hu₀_lt, hu_ge_U,
        hv_f.2.2.2.1, hv_f.2.2.2.2.1, hv_ge_V,
        by rw [hu_div]; exact hu₀_f.2.1, hv_f.2.2.2.2.2.1, hm_p.2.2, ?_⟩
      rw [pow_one]; intro h2d
      have := Nat.odd_iff.mp hodd_prod; have := Nat.dvd_iff_mod_eq_zero.mp h2d; omega
    -- Show `p₁ * u₀ * v * m ∈ smoothSet x y`:
    have hbox_le : ∀ {B : ℝ} {j n : ℕ}, 0 < B → n ∈ Finset.Icc (boxLo B Δ j) (boxHi B Δ j) →
        (n : ℝ) ≤ B * (1 + Δ) ^ (j + 1) := by
      intro B j n hB hn
      have hhi := (Finset.mem_Icc.mp hn).2
      unfold boxHi at hhi
      have hceil_pos : 1 ≤ ⌈B * (1 + Δ) ^ (j + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
      have hlt : n < ⌈B * (1 + Δ) ^ (j + 1)⌉₊ := by omega
      exact (Nat.lt_ceil.mp hlt).le
    have hu_le : ((p₁ * u₀ : ℕ) : ℝ) ≤ UOf i_u * (1 + Δ) := by
      simpa [UOf, pow_succ, mul_assoc] using hbox_le hBu_pos hu_in_box
    have hv_le : (v : ℝ) ≤ VOf i_v * (1 + Δ) := by
      simpa [VOf, pow_succ, mul_assoc] using hbox_le hBv_pos hv_f.1
    have hBm_pos : 0 < BmOf i_u i_v := by dsimp only [BmOf, UOf, VOf]; positivity
    have hm_le : (m : ℝ) ≤ MOf i_u i_v i_m * (1 + Δ) := by
      simpa [MOf, pow_succ, mul_assoc] using hbox_le hBm_pos hm_f.1
    have hprod_le_x : ((p₁ * u₀ * v * m : ℕ) : ℝ) ≤ x := by
      push_cast
      calc (p₁ : ℝ) * (u₀ : ℝ) * (v : ℝ) * (m : ℝ)
          ≤ (UOf i_u * (1 + Δ)) * (VOf i_v * (1 + Δ)) * (MOf i_u i_v i_m * (1 + Δ)) := by
            have hu' : (p₁ : ℝ) * (u₀ : ℝ) ≤ UOf i_u * (1 + Δ) := by exact_mod_cast hu_le
            have h1 := mul_le_mul hu' hv_le (Nat.cast_nonneg _) (by dsimp only [UOf]; positivity)
            exact mul_le_mul h1 hm_le (Nat.cast_nonneg _) (by dsimp only [UOf, VOf]; positivity)
        _ = UOf i_u * VOf i_v * MOf i_u i_v i_m * (1 + Δ) ^ 3 := by ring
        _ ≤ x := ht_f.2.2.2.2.1
    have hprod_pos : 1 ≤ p₁ * u₀ * v * m := by
      have hm1 : 1 ≤ m := by
        have := Nat.mul_div_cancel' hm_p.1
        have h2p : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
        nlinarith only [this, h2p, hm'_pos]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1.pos hu₀_ge1) hv_pos) hm1
    have hsm_mem : p₁ * u₀ * v * m ∈ smoothSet x y := by
      rw [smoothSet_eq_primeFactors x y (by linarith only [hy4])]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, Nat.le_floor hprod_le_x⟩, ?_⟩
      intro q hq
      have hq' := Nat.mem_primeFactors.mp hq
      have hq_leY : q ≤ Y := by
        rw [← h2e_mul] at hq
        rw [Nat.primeFactors_mul (by positivity) hodd_prod.pos.ne'] at hq
        rcases Finset.mem_union.mp hq with hq2 | hqodd
        · have hd2 : q ∣ 2 ^ e := (Nat.mem_primeFactors.mp hq2).2.1
          have hqeq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq'.1 Nat.prime_two).mp (hq'.1.dvd_of_dvd_pow hd2)
          omega
        · rw [Nat.primeFactors_mul (Nat.mul_pos (Nat.mul_pos hp1.pos hu₀_ge1) hv_pos).ne' (by omega)] at hqodd
          rcases Finset.mem_union.mp hqodd with hquv | hqm
          · rw [Nat.primeFactors_mul (Nat.mul_pos hp1.pos hu₀_ge1).ne' hv_pos.ne'] at hquv
            rcases Finset.mem_union.mp hquv with hqu | hqv
            · rw [Nat.primeFactors_mul hp1.ne_zero (by omega)] at hqu
              rcases Finset.mem_union.mp hqu with hqp1 | hqu0
              · rw [hp1.primeFactors, Finset.mem_singleton] at hqp1; omega
              · exact (hu₀_f.2.1 q hqu0).trans (hp12.trans hp2_leY)
            · have hv_eq : p₂ * (v / p₂) = v := Nat.mul_div_cancel' hv_f.2.2.1
              have hv0_pos : 1 ≤ v / p₂ := hv_f.2.2.2.1
              rw [← hv_eq, Nat.primeFactors_mul hp2.ne_zero (by omega)] at hqv
              rcases Finset.mem_union.mp hqv with hqp2 | hqv0
              · rw [hp2.primeFactors, Finset.mem_singleton] at hqp2; omega
              · exact (hv_f.2.2.2.2.2.1 q hqv0).2.trans hp2_leY
          · exact (hm_p.2.2 q hqm).2
      exact hq_leY
    exact ⟨hvt, hm_p.1, h2e_mul, hodd_prod, hu_in_box, hv_f.1, hm_f.1, hsm_mem⟩
  -- Uniqueness of `(t, u, v, m)` from `u * v * m`!
  have huniq : ∀ t₁ ∈ I_boxes, ∀ t₂ ∈ I_boxes,
      ∀ u₁ ∈ UboxOf t₁, ∀ v₁ ∈ VboxOf t₁, ∀ m₁ ∈ MboxOf t₁,
      ∀ u₂ ∈ UboxOf t₂, ∀ v₂ ∈ VboxOf t₂, ∀ m₂ ∈ MboxOf t₂,
      u₁ * v₁ * m₁ = u₂ * v₂ * m₂ → t₁ = t₂ ∧ u₁ = u₂ ∧ v₁ = v₂ ∧ m₁ = m₂ := by
    intro t₁ ht₁ t₂ ht₂ u₁ hu₁ v₁ hv₁ m₁ hm₁ u₂ hu₂ v₂ hv₂ m₂ hm₂ hprod
    obtain ⟨hvt1, h2d1, h2m1, hodd1, hu1_b, hv1_b, hm1_b, _⟩ := htriple_of_mem t₁ ht₁ u₁ hu₁ v₁ hv₁ m₁ hm₁
    obtain ⟨hvt2, h2d2, h2m2, hodd2, hu2_b, hv2_b, hm2_b, _⟩ := htriple_of_mem t₂ ht₂ u₂ hu₂ v₂ hv₂ m₂ hm₂
    have heq2 : 2 ^ t₁.1 * (u₁ * v₁ * (m₁ / 2 ^ t₁.1)) = 2 ^ t₂.1 * (u₂ * v₂ * (m₂ / 2 ^ t₂.1)) := by
      rw [h2m1, h2m2, hprod]
    have he_eq : t₁.1 = t₂.1 := by
      have hf1 := congrArg (fun n => n.factorization 2) heq2
      rw [Nat.factorization_mul (by positivity) hodd1.pos.ne',
        Nat.factorization_mul (by positivity) hodd2.pos.ne',
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.odd_iff.mp hodd1; have := Nat.dvd_iff_mod_eq_zero.mp h; omega),
        Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.odd_iff.mp hodd2; have := Nat.dvd_iff_mod_eq_zero.mp h; omega), add_zero, add_zero] at hf1
      exact hf1
    have hodd_eq : u₁ * v₁ * (m₁ / 2 ^ t₁.1) = u₂ * v₂ * (m₂ / 2 ^ t₂.1) :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ t₁.1) (by rw [he_eq] at heq2 ⊢; exact heq2)
    obtain ⟨hp1_eq, hp2_eq, hu_eq, hv_eq, hm'_eq⟩ := validTriple_inj hvt1 hvt2 hodd_eq
    have hm_eq : m₁ = m₂ := by
      rw [← Nat.mul_div_cancel' h2d1, ← Nat.mul_div_cancel' h2d2, hm'_eq, he_eq]
    have hiu_eq : t₁.2.2.2.1 = t₂.2.2.2.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (box_disjoint hBu_pos hΔ_pos hne) hu1_b (hu_eq ▸ hu2_b)
    have hiv_eq : t₁.2.2.2.2.1 = t₂.2.2.2.2.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (box_disjoint hBv_pos hΔ_pos hne) hv1_b (hv_eq ▸ hv2_b)
    have him_eq : t₁.2.2.2.2.2 = t₂.2.2.2.2.2 := by
      by_contra hne
      have hBm_pos : 0 < BmOf t₁.2.2.2.1 t₁.2.2.2.2.1 := by dsimp only [BmOf, UOf, VOf]; positivity
      rw [← hiu_eq, ← hiv_eq] at hm2_b
      exact Finset.disjoint_left.mp (box_disjoint hBm_pos hΔ_pos hne) hm1_b (hm_eq ▸ hm2_b)
    rcases t₁ with ⟨e1, p1a, p2a, iu1, iv1, im1⟩
    rcases t₂ with ⟨e2, p1b, p2b, iu2, iv2, im2⟩
    dsimp only at he_eq hp1_eq hp2_eq hiu_eq hiv_eq him_eq
    subst he_eq hp1_eq hp2_eq hiu_eq hiv_eq him_eq
    exact ⟨rfl, hu_eq, hv_eq, hm_eq⟩
  -- Deduce pairwise disjointness of `BoxOf` and subset `S_good ⊆ smoothSet x y`:
  set S_good : Finset ℕ := I_boxes.biUnion BoxOf
  have hSgood_sub : S_good ⊆ smoothSet x y := by
    intro n hn
    obtain ⟨t, ht, hn_box⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨⟨k, m⟩, hkm, rfl⟩ := Finset.mem_image.mp hn_box
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact (htriple_of_mem t ht u hu v hv m hm).2.2.2.2.2.2.2
  have hBox_disj : (I_boxes : Set _).PairwiseDisjoint BoxOf := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨⟨k₁, m₁⟩, hkm₁, rfl⟩ := Finset.mem_image.mp hn₁
    obtain ⟨⟨u₁, v₁⟩, huv₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hkm₁).1
    obtain ⟨⟨k₂, m₂⟩, hkm₂, heq⟩ := Finset.mem_image.mp hn₂
    obtain ⟨⟨u₂, v₂⟩, huv₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hkm₂).1
    exact hne (huniq t₁ ht₁ t₂ ht₂ u₁ (Finset.mem_product.mp huv₁).1 v₁ (Finset.mem_product.mp huv₁).2
      m₁ (Finset.mem_product.mp hkm₁).2 u₂ (Finset.mem_product.mp huv₂).1 v₂ (Finset.mem_product.mp huv₂).2
      m₂ (Finset.mem_product.mp hkm₂).2 heq.symm).1
  -- Split `smoothSet x y = S_good ∪ (smoothSet x y \ S_good)`:
  set T_rem : Finset ℕ := smoothSet x y \ S_good
  have hsplit_disc : apDiscOn (smoothSet x y) Qset a ≤
      (∑ t ∈ I_boxes, apDiscOn (BoxOf t) Qset a) + apDiscOn T_rem Qset a := by
    have hunion : S_good ∪ T_rem = smoothSet x y := Finset.union_sdiff_of_subset hSgood_sub
    have h1 : apDiscOn (smoothSet x y) Qset a ≤ apDiscOn S_good Qset a + apDiscOn T_rem Qset a := by
      conv_lhs => rw [← hunion]
      exact apDiscOn_union_le Finset.disjoint_sdiff Qset a
    linarith only [h1, apDiscOn_biUnion_le I_boxes BoxOf hBox_disj Qset a]
  -- PART A: Bound `∑ t ∈ I_boxes, apDiscOn (BoxOf t) Qset a` via `bilApDisc_box_power_bound`:
  have hper_box : ∀ t ∈ I_boxes, apDiscOn (BoxOf t) Qset a ≤ C_box * x * x ^ (-(9 * κ / 20)) := by
    intro t ht
    have ht_f := Finset.mem_filter.mp ht
    have ht_r := ht_f.1
    set p₁ := t.2.1; set p₂ := t.2.2.1; set i_u := t.2.2.2.1; set i_v := t.2.2.2.2.1; set i_m := t.2.2.2.2.2
    have hp1_mem : p₁ ∈ P1_set := (Finset.mem_product.mp (Finset.mem_product.mp ht_r).2).1
    have hp1 : p₁.Prime := (Finset.mem_filter.mp hp1_mem).2
    have hp1_gt : Y_low < p₁ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1_mem).1).1; omega
    have hp1_ge3 : 3 ≤ p₁ := by omega
    have hp1_lo : (Real.log x) ^ (250 : ℝ) ≤ (p₁ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((Real.log x) ^ (250 : ℝ))
      have h1 : (Y_low : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast hp1_gt
      linarith only [hlt, h1]
    have hp1_hi : (p₁ : ℝ) ≤ x ^ ((1 : ℝ) / 100) :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1_mem).1).2 : (p₁ : ℝ) ≤ (Y : ℝ)).trans hY_hi_100
    -- Injectivity of `(k, m) ↦ k * m` on `KsetOf t ×ˢ MboxOf t` and `(u, v) ↦ u * v` on `UboxOf t ×ˢ VboxOf t`:
    have hinj_km : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((KsetOf t ×ˢ MboxOf t : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨k1, m1⟩ hp1m ⟨k2, m2⟩ hp2m heq
      obtain ⟨hk1, hm1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp1m)
      obtain ⟨hk2, hm2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp2m)
      obtain ⟨⟨u1, v1⟩, huv1, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨⟨u2, v2⟩, huv2, rfl⟩ := Finset.mem_image.mp hk2
      have h := huniq t ht t ht u1 (Finset.mem_product.mp huv1).1 v1 (Finset.mem_product.mp huv1).2 m1 hm1
        u2 (Finset.mem_product.mp huv2).1 v2 (Finset.mem_product.mp huv2).2 m2 hm2 heq
      exact Prod.ext (congrArg₂ (· * ·) h.2.1 h.2.2.1) h.2.2.2
    rw [apDiscOn_prod_eq_bilApDisc hinj_km]
    -- Apply `bilApDisc_box_power_bound`:
    set U_t := UOf i_u; set V_t := VOf i_v; set M_t := MOf i_u i_v i_m; set K_t := U_t * V_t
    have hUt_lo : x ^ ((3 : ℝ) / 8 + κ) ≤ U_t :=
      hUthr_ge.trans (le_mul_of_one_le_right hBu_pos.le (one_le_pow₀ (by linarith only [hΔ_pos])))
    have hUt_hi : U_t ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) := ht_f.2.2.1
    have hVt_lo : Q_dy / x ^ ((3 : ℝ) / 8) ≤ V_t :=
      hVthr_ge.trans (le_mul_of_one_le_right hBv_pos.le (one_le_pow₀ (by linarith only [hΔ_pos])))
    have hVt_hi : V_t ≤ (Q_dy / x ^ ((3 : ℝ) / 8)) * x ^ κ := ht_f.2.2.2.1
    have hMt_lo : (x / K_t) * x ^ (-2 * w) ≤ M_t :=
      le_mul_of_one_le_right (by dsimp only [K_t, U_t, V_t, UOf, VOf]; positivity) (one_le_pow₀ (by linarith only [hΔ_pos]))
    have hMt_hi : M_t ≤ x / K_t := by
      have hKt_pos : 0 < K_t := by dsimp only [K_t, U_t, V_t, UOf, VOf]; positivity
      rw [le_div_iff₀ hKt_pos]
      have h1 : 1 ≤ (1 + Δ) ^ 3 := one_le_pow₀ (by linarith only [hΔ_pos])
      have hKM_le : K_t * M_t ≤ K_t * M_t * (1 + Δ) ^ 3 := le_mul_of_one_le_right (by dsimp only [K_t, U_t, V_t, M_t, BmOf, UOf, VOf]; positivity) h1
      have hkm_x : K_t * M_t * (1 + Δ) ^ 3 ≤ x := ht_f.2.2.2.2.1
      linarith only [hKM_le, hkm_x]
    have hUL : U_t ≤ (p₁ : ℝ) * (LOf p₁ i_u : ℝ) := by
      have h1 : U_t ≤ (boxLo B_u Δ i_u : ℝ) := Nat.le_ceil _
      have h2 : (boxLo B_u Δ i_u : ℝ) / (p₁ : ℝ) ≤ (LOf p₁ i_u : ℝ) := Nat.le_ceil _
      exact h1.trans ((div_le_iff₀ (Nat.cast_pos.mpr hp1.pos)).mp h2 |>.trans_eq (mul_comm _ _))
    have hRU : (p₁ : ℝ) * (ROf p₁ i_u : ℝ) ≤ 2 * U_t := by
      have h1 : p₁ * ROf p₁ i_u ≤ boxHi B_u Δ i_u := by
        have := Nat.mul_div_le (boxHi B_u Δ i_u) p₁
        have hmin : ROf p₁ i_u ≤ boxHi B_u Δ i_u / p₁ := min_le_right _ _
        exact (Nat.mul_le_mul_left p₁ hmin).trans this
      have hhi : (boxHi B_u Δ i_u : ℝ) ≤ U_t * (1 + Δ) := by
        unfold boxHi
        have hcpos : 1 ≤ ⌈B_u * (1 + Δ) ^ (i_u + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
        have hlt : ⌈B_u * (1 + Δ) ^ (i_u + 1)⌉₊ - 1 < ⌈B_u * (1 + Δ) ^ (i_u + 1)⌉₊ := by omega
        have := (Nat.lt_ceil.mp hlt).le
        simpa [U_t, UOf, pow_succ, mul_assoc] using this
      calc (p₁ : ℝ) * (ROf p₁ i_u : ℝ) = ((p₁ * ROf p₁ i_u : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
        _ ≤ (boxHi B_u Δ i_u : ℝ) := by exact_mod_cast h1
        _ ≤ U_t * (1 + Δ) := hhi
        _ ≤ 2 * U_t := by nlinarith only [h1Δ_le2, show 0 < U_t by dsimp only [U_t, UOf]; positivity]
    have hbox_rng : ∀ {B : ℝ} {j n : ℕ}, 0 < B → n ∈ Finset.Icc (boxLo B Δ j) (boxHi B Δ j) →
        B * (1 + Δ) ^ j ≤ (n : ℝ) ∧ (n : ℝ) ≤ B * (1 + Δ) ^ j * (1 + Δ) := by
      intro B j n hB hn
      refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1), ?_⟩
      have hhi := (Finset.mem_Icc.mp hn).2; unfold boxHi at hhi
      have hcpos : 1 ≤ ⌈B * (1 + Δ) ^ (j + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
      have hlt : n < ⌈B * (1 + Δ) ^ (j + 1)⌉₊ := by omega
      simpa [pow_succ, mul_assoc] using (Nat.lt_ceil.mp hlt).le
    have hMbox_p : ∀ m ∈ MboxOf t, M_t ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M_t ∧ |(1 : ℝ)| ≤ 1 := fun m hm => by
      have hm' := Finset.mem_filter.mp hm
      have hb := hbox_rng (by dsimp only [BmOf, UOf, VOf]; positivity) hm'.1
      exact ⟨hb.1, hb.2.trans (by nlinarith only [h1Δ_le2, show 0 < M_t by dsimp only [M_t, MOf, BmOf, UOf, VOf]; positivity]), by norm_num⟩
    have hVbox_p : ∀ v ∈ VboxOf t, Odd v ∧ V_t ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_t ∧ powPart v ≤ W_pow ∧ |(1 : ℝ)| ≤ 1 := fun v hv => by
      have hf := Finset.mem_filter.mp hv
      have hb := hbox_rng hBv_pos hf.1
      exact ⟨hf.2.1, hb.1, hb.2.trans (by nlinarith [show 0 < V_t by dsimp only [V_t, VOf]; positivity]), hf.2.2.2.2.2.2, by norm_num⟩
    have hKset_p : ∀ k ∈ KsetOf t, Odd k ∧ K_t ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K_t ∧ |(1 : ℝ)| ≤ 1 := by
      intro k hk
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
      have hu₀_f := Finset.mem_filter.mp hu₀
      have hu_I : p₁ * u₀ ∈ Finset.Icc (boxLo B_u Δ i_u) (boxHi B_u Δ i_u) := by
        have hI := Finset.mem_Icc.mp hu₀_f.1
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have h1 : (boxLo B_u Δ i_u : ℝ) / (p₁ : ℝ) ≤ (u₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hI.1)
          exact_mod_cast ((div_le_iff₀ (Nat.cast_pos.mpr hp1.pos)).mp h1 |>.trans_eq (mul_comm _ _) |>.trans_eq (Nat.cast_mul _ _).symm)
        · exact (Nat.le_div_iff_mul_le hp1.pos).mp (hI.2.trans (min_le_right _ _)) |>.trans_eq' (mul_comm _ _)
      have hbu := hbox_rng hBu_pos hu_I
      have hbv := hbox_rng hBv_pos (Finset.mem_filter.mp hv).1
      have hp1_odd : Odd p₁ := hp1.odd_of_ne_two (by omega)
      refine ⟨(hp1_odd.mul hu₀_f.2.2).mul (Finset.mem_filter.mp hv).2.1, ?_, ?_, by norm_num⟩
      · rw [Nat.cast_mul]; exact mul_le_mul hbu.1 hbv.1 (by dsimp only [V_t, VOf]; positivity) (Nat.cast_nonneg _)
      · rw [Nat.cast_mul]
        calc ((p₁ * u₀ : ℕ) : ℝ) * (v : ℝ)
            ≤ (U_t * (1 + Δ)) * (V_t * (1 + Δ)) :=
              mul_le_mul hbu.2 hbv.2 (Nat.cast_nonneg _) (by dsimp only [U_t, UOf]; positivity)
          _ = K_t * (1 + Δ) ^ 2 := by dsimp only [K_t]; ring
          _ ≤ 2 * K_t := by nlinarith [show 0 < K_t by dsimp only [K_t, U_t, V_t, UOf, VOf]; positivity]
    -- Show `∀ k ∈ KsetOf t, (1 : ℝ) = ∑ p ∈ UboxOf t ×ˢ VboxOf t, if p.1 * p.2 = k then 1 else 0` (by `validTriple_inj` on `u * v`!):
    have hα_eq : ∀ k ∈ KsetOf t, (1 : ℝ) = ∑ p ∈ UboxOf t ×ˢ VboxOf t, if p.1 * p.2 = k then (1 : ℝ) else 0 := by
      intro k hk
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hk
      have huniq_uv : ∀ p ∈ UboxOf t ×ˢ VboxOf t, p.1 * p.2 = p₀.1 * p₀.2 → p = p₀ := by
        intro p hp heq
        -- Use `validTriple_inj` with `m' = 1`: `u * v * 1 = u₀ * v₀ * 1`!
        have hmk : ∀ q ∈ UboxOf t ×ˢ VboxOf t, ValidTriple Y U_thr V_thr 1 p₁ p₂ q.1 q.2 1 := fun q hq => by
          obtain ⟨huq, hvq⟩ := Finset.mem_product.mp hq
          obtain ⟨u₀, hu₀, hqu⟩ := Finset.mem_image.mp huq
          have hu₀_f := Finset.mem_filter.mp hu₀
          have hu₀_I := Finset.mem_Icc.mp hu₀_f.1
          have hvq_f := Finset.mem_filter.mp hvq
          have hp2_mem : p₂ ∈ P2_set := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp ht_r).2).2).1
          have hp2 : p₂.Prime := (Finset.mem_filter.mp hp2_mem).2
          have hp2_leY : p₂ ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2_mem).1).2
          have hu_div : q.1 / p₁ = u₀ := by rw [← hqu]; exact Nat.mul_div_right u₀ hp1.pos
          have hu_ge : U_thr ≤ q.1 := by
            rw [← hqu]
            have h1 : (boxLo B_u Δ i_u : ℝ) / (p₁ : ℝ) ≤ (u₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hu₀_I.1)
            have h2 : (U_thr : ℝ) ≤ (boxLo B_u Δ i_u : ℝ) :=
              (le_mul_of_one_le_right hBu_pos.le (one_le_pow₀ (by linarith only [hΔ_pos]))).trans (Nat.le_ceil _)
            have h3 : (U_thr : ℝ) ≤ ((p₁ * u₀ : ℕ) : ℝ) :=
              h2.trans ((div_le_iff₀ (Nat.cast_pos.mpr hp1.pos)).mp h1 |>.trans_eq (mul_comm _ _) |>.trans_eq (Nat.cast_mul _ _).symm)
            exact_mod_cast h3
          have hv_ge : V_thr ≤ q.2 := by
            have h2 : (V_thr : ℝ) ≤ (boxLo B_v Δ i_v : ℝ) :=
              (le_mul_of_one_le_right hBv_pos.le (one_le_pow₀ (by linarith only [hΔ_pos]))).trans (Nat.le_ceil _)
            exact (by exact_mod_cast h2 : V_thr ≤ boxLo B_v Δ i_v).trans (Finset.mem_Icc.mp hvq_f.1).1
          have hp1_odd : Odd p₁ := hp1.odd_of_ne_two (by omega)
          have hodd_q : Odd (q.1 * q.2 * 1) := by
            rw [mul_one, ← hqu]; exact (hp1_odd.mul hu₀_f.2.2).mul hvq_f.2.1
          refine ⟨hp1, hp2, ht_f.2.1, hp2_leY, ⟨u₀, hqu.symm⟩, hvq_f.2.2.1, le_rfl,
            by rw [hu_div]; exact le_trans ht_f.2.2.2.2.2.1 hu₀_I.1,
            by rw [hu_div]; have := hu₀_I.2.trans (min_le_left _ _); omega, hu_ge,
            hvq_f.2.2.2.1, hvq_f.2.2.2.2.1, hv_ge,
            by rw [hu_div]; exact hu₀_f.2.1, hvq_f.2.2.2.2.2.1, by simp, ?_⟩
          rw [pow_one]; intro h2d
          have := Nat.odd_iff.mp hodd_q; have := Nat.dvd_iff_mod_eq_zero.mp h2d; omega
        have h := validTriple_inj (hmk p hp) (hmk p₀ hp₀) (by rw [mul_one, mul_one]; exact heq)
        exact Prod.ext h.2.2.1 h.2.2.2.1
      rw [Finset.sum_eq_single p₀ (fun p hp hne => if_neg (fun h => hne (huniq_uv p hp h)))
        (fun h => absurd hp₀ h), if_pos rfl]
    have hbox_app := hBox hx_box hQ_lo hQ_hi hUt_lo hUt_hi hVt_lo hVt_hi hMt_lo hMt_hi
      hp1 hp1_ge3 ht_f.2.2.2.2.2.1 ht_f.2.2.2.2.2.2 hp1_lo hp1_hi hUL hRU
      hQset hMbox_p hVbox_p hKset_p (fun p hp => Finset.mem_image_of_mem _ hp) hα_eq
    refine hbox_app.trans ?_
    have hKM_le_x : K_t * M_t ≤ x := by
      have hKt_pos : 0 < K_t := by dsimp only [K_t, U_t, V_t, UOf, VOf]; positivity
      have := mul_le_mul_of_nonneg_left hMt_hi hKt_pos.le
      rwa [mul_div_cancel₀ _ hKt_pos.ne'] at this
    gcongr
  -- Count `I_boxes.card ≤ 50000 * x^(4 * η_box)`!
  have hIcard : (I_boxes.card : ℝ) ≤ 50000 * x ^ (4 * η_box) := by
    have hE_le : (E_max : ℝ) ≤ 4 * (1 + Real.log (2 * x)) := by
      have hcl : (⌈x ^ κ⌉₊ : ℝ) ≤ 2 * x := by
        have h1 : x ^ κ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε1])).trans_eq (Real.rpow_one x)
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ x ^ κ by positivity)
        linarith only [h1, hlt, hx1]
      have h2 := clog_two_add_one_le ⌈x ^ κ⌉₊ (by linarith only [hx1]) hcl
      have h3 : (E_max : ℝ) ≤ ((E_max + 1 : ℕ) : ℝ) := by push_cast; linarith only
      linarith only [h2, h3]
    have hJu_le : (J_u : ℝ) ≤ 6 * (1 + Real.log (2 * x)) * x ^ η_box := by
      have hlogY : Real.log (2 * (Y : ℝ)) ≤ Real.log (2 * x) := by
        refine Real.log_le_log (by positivity) ?_
        have hYx : (Y : ℝ) ≤ x := hY_hi_100.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
        linarith only [hYx]
      have h1 : 2 * Real.log (2 * (Y : ℝ)) / Δ ≤ 2 * Real.log (2 * x) * x ^ η_box := by
        rw [show Δ = x ^ (-η_box) from rfl, Real.rpow_neg hxpos.le, div_inv_eq_mul]
        gcongr
      have hcl : (⌈2 * Real.log (2 * (Y : ℝ)) / Δ⌉₊ : ℝ) ≤ 2 * Real.log (2 * x) * x ^ η_box + 1 := by
        have hln : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Y))
        have hlt := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hln) hΔ_pos.le)
        linarith only [hlt, h1]
      have h1x : 1 ≤ x ^ η_box := Real.one_le_rpow hx1 hη_pos.le
      have hlog_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith only [hx16])
      dsimp only [J_u]; push_cast; nlinarith only [hcl, h1x, hlog_nn]
    have hJm_le : (J_m : ℝ) ≤ 6 * (1 + Real.log (2 * x)) * x ^ η_box := by
      have hlogM : Real.log (x ^ (2 * w)) ≤ Real.log (2 * x) := by
        refine Real.log_le_log (by positivity) ?_
        have h1 : x ^ (2 * w) ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [w]; linarith only [hε1])).trans_eq (Real.rpow_one x)
        linarith only [h1, hxpos]
      have h1 : 2 * Real.log (x ^ (2 * w)) / Δ ≤ 2 * Real.log (2 * x) * x ^ η_box := by
        rw [show Δ = x ^ (-η_box) from rfl, Real.rpow_neg hxpos.le, div_inv_eq_mul]
        gcongr
      have hcl : (⌈2 * Real.log (x ^ (2 * w)) / Δ⌉₊ : ℝ) ≤ 2 * Real.log (2 * x) * x ^ η_box + 1 := by
        have hln : 0 ≤ Real.log (x ^ (2 * w)) := Real.log_nonneg (Real.one_le_rpow hx1 (by positivity))
        have hlt := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hln) hΔ_pos.le)
        linarith only [hlt, h1]
      have h1x : 1 ≤ x ^ η_box := Real.one_le_rpow hx1 hη_pos.le
      have hlog_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith only [hx16])
      dsimp only [J_m]; push_cast; nlinarith only [hcl, h1x, hlog_nn]
    have hP1_le : (P1_set.card : ℝ) ≤ x ^ (1 / C_exp) := by
      have hc : P1_set.card ≤ Y :=
        (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_left (by omega : 1 ≤ Y_low + 1)))).trans_eq (by simp)
      exact (by exact_mod_cast hc : (P1_set.card : ℝ) ≤ (Y : ℝ)).trans hY_hi
    have hP2_le : (P2_set.card : ℝ) ≤ x ^ (1 / C_exp) := by
      have hc : P2_set.card ≤ Y := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
      exact (by exact_mod_cast hc : (P2_set.card : ℝ) ≤ (Y : ℝ)).trans hY_hi
    have hsub_card : (I_boxes.card : ℝ) ≤ (E_max : ℝ) * (P1_set.card : ℝ) * (P2_set.card : ℝ) *
        (J_u : ℝ) * (J_v : ℝ) * (J_m : ℝ) := by
      have h1 : I_boxes.card ≤ RawIdx.card := Finset.card_filter_le _ _
      have h2 : RawIdx.card = E_max * (P1_set.card * (P2_set.card * (J_u * (J_v * J_m)))) := by
        dsimp only [RawIdx]; simp only [Finset.card_product, Finset.card_range]
      rw [h2] at h1
      have h3 : (I_boxes.card : ℝ) ≤ (E_max : ℝ) * ((P1_set.card : ℝ) * ((P2_set.card : ℝ) *
          ((J_u : ℝ) * ((J_v : ℝ) * (J_m : ℝ))))) := by exact_mod_cast h1
      linarith only [h3]
    have hexp_c : x ^ (1 / C_exp) * x ^ (1 / C_exp) * x ^ (η_box / 2) * (x ^ η_box) ^ (3 : ℕ) ≤ x ^ (4 * η_box) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hxpos.le,
        ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [h1C_le, hη_pos])
    refine hsub_card.trans ?_
    calc (E_max : ℝ) * (P1_set.card : ℝ) * (P2_set.card : ℝ) * (J_u : ℝ) * (J_v : ℝ) * (J_m : ℝ)
        ≤ (4 * (1 + Real.log (2 * x))) * x ^ (1 / C_exp) * x ^ (1 / C_exp) *
            (6 * (1 + Real.log (2 * x)) * x ^ η_box) * (6 * (1 + Real.log (2 * x)) * x ^ η_box) *
            (6 * (1 + Real.log (2 * x)) * x ^ η_box) :=
          mul6_le_mul6 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE_le hP1_le hP2_le hJu_le hJu_le hJm_le
      _ = 864 * (x ^ (1 / C_exp) * x ^ (1 / C_exp) * (1 + Real.log (2 * x)) ^ 4 * (x ^ η_box) ^ (3 : ℕ)) := by ring
      _ ≤ 864 * (x ^ (1 / C_exp) * x ^ (1 / C_exp) * x ^ (η_box / 2) * (x ^ η_box) ^ (3 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx_log4 (by positivity)) (by positivity)) (by norm_num)
      _ ≤ 864 * x ^ (4 * η_box) := mul_le_mul_of_nonneg_left hexp_c (by norm_num)
      _ ≤ 50000 * x ^ (4 * η_box) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hPartA : (∑ t ∈ I_boxes, apDiscOn (BoxOf t) Qset a) ≤ 50000 * C_box * x ^ (1 - η_box / 2) := by
    refine (Finset.sum_le_sum hper_box).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hexp : x ^ (4 * η_box) * x * x ^ (-(9 * κ / 20)) ≤ x ^ (1 - η_box / 2) := by
      rw [show x ^ (4 * η_box) * x * x ^ (-(9 * κ / 20)) =
            x ^ (4 * η_box) * x ^ (1 : ℝ) * x ^ (-(9 * κ / 20)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, η_box]; linarith only [hε])
    calc (I_boxes.card : ℝ) * (C_box * x * x ^ (-(9 * κ / 20)))
        ≤ (50000 * x ^ (4 * η_box)) * (C_box * x * x ^ (-(9 * κ / 20))) := by gcongr
      _ = 50000 * C_box * (x ^ (4 * η_box) * x * x ^ (-(9 * κ / 20))) := by ring
      _ ≤ 50000 * C_box * x ^ (1 - η_box / 2) := by gcongr
  -- PART B: Cover `T_rem = smoothSet x y \ S_good` by the 5 tiny tails and apply `trivial_tail_ap_disc_bound`!
  set N_x : ℕ := ⌊x⌋₊
  have hNx1 : 1 ≤ N_x := Nat.le_floor (by exact_mod_cast hx1)
  let T1 : Finset ℕ := (Finset.Icc 1 N_x).filter (fun n => (n : ℝ) < x ^ (1 - w))
  let T2 : Finset ℕ := (Finset.Icc 1 N_x).filter (fun n => x / (1 + Δ) ^ 3 < (n : ℝ))
  let T3 : Finset ℕ := (Finset.Icc 1 N_x).filter (fun n => 2 ^ E_max ∣ n)
  let T4 : Finset ℕ := (Finset.Icc 1 N_x).filter (fun n => W_pow < powPart n)
  let T5 : Finset ℕ := (Finset.Icc 1 N_x).filter (fun n =>
    ∃ d ∈ (Finset.Icc U_thr (U_thr * Y_low)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_low), d ∣ n)
  have hTrem_cov : T_rem ⊆ T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 := by
    intro n hn
    obtain ⟨hn_sm, hn_not⟩ := Finset.mem_sdiff.mp hn
    rw [smoothSet_eq_primeFactors x y (by linarith only [hy4])] at hn_sm
    obtain ⟨hn_Icc, hn_pf⟩ := Finset.mem_filter.mp hn_sm
    have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
    have hn_le_x : (n : ℝ) ≤ x := (show (n : ℝ) ≤ (N_x : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hn_Icc).2).trans (Nat.floor_le hxpos.le)
    by_contra hnot_cov
    simp only [T1, T2, T3, T4, T5, Finset.mem_union, Finset.mem_filter, not_or, not_and, not_lt] at hnot_cov
    have hnot1 : x ^ (1 - w) ≤ (n : ℝ) := hnot_cov.1.1.1.1 hn_Icc
    have hnot2 : (n : ℝ) ≤ x / (1 + Δ) ^ 3 := hnot_cov.1.1.1.2 hn_Icc
    have hnot3 : ¬ 2 ^ E_max ∣ n := hnot_cov.1.1.2 hn_Icc
    have hnot4 : powPart n ≤ W_pow := hnot_cov.1.2 hn_Icc
    have hnot5 : ¬ ∃ d ∈ (Finset.Icc U_thr (U_thr * Y_low)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ Y_low), d ∣ n := by
      rintro ⟨d, hd, hdn⟩
      exact hnot_cov.2 hn_Icc ⟨d, Finset.mem_filter.mp hd, hdn⟩
    -- Factor `n = 2^e * n_odd` with `e < E_max` and `Odd n_odd`:
    set e := n.factorization 2
    set n_odd := n / 2 ^ e
    have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    have hn_eq : 2 ^ e * n_odd = n := Nat.mul_div_cancel' h2e_dvd
    have he_lt : e < E_max := by
      by_contra hge; push Not at hge
      exact hnot3 ((Nat.pow_dvd_pow 2 hge).trans h2e_dvd)
    have h2e_lt : (2 : ℝ) ^ e < 2 * x ^ κ := by
      have h1 : 2 ^ e < ⌈x ^ κ⌉₊ := (Nat.lt_clog_iff_pow_lt (by decide)).mp he_lt
      have h2 : ((2 ^ e : ℕ) : ℝ) < (⌈x ^ κ⌉₊ : ℝ) := by exact_mod_cast h1
      have h3 : (⌈x ^ κ⌉₊ : ℝ) ≤ x ^ κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h4 : 1 ≤ x ^ κ := Real.one_le_rpow hx1 hκ_pos.le
      push_cast at h2; linarith only [h2, h3, h4]
    have hnodd_odd : Odd n_odd := by
      by_contra hne
      have h2d : 2 ∣ n_odd := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
      have h2succ : 2 ^ (e + 1) ∣ n := by
        rw [pow_succ, ← hn_eq]; exact Nat.mul_dvd_mul_left (2 ^ e) h2d
      have hle : e + 1 ≤ e := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2succ
      omega
    have hnodd_sm : ∀ p ∈ n_odd.primeFactors, p ≤ Y := fun p hp => by
      have hp' := Nat.mem_primeFactors.mp hp
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.2.1.trans (⟨2 ^ e, by rw [mul_comm]; exact hn_eq.symm⟩), by omega⟩
      exact hn_pf p hp_mem
    have hnodd_ge : U_thr * Y * V_thr ≤ n_odd := by
      have hR : ((U_thr * Y * V_thr : ℕ) : ℝ) ≤ (n_odd : ℝ) := by
        have hnodd_lo : x ^ (1 - w - κ) / 2 ≤ (n_odd : ℝ) := by
          have h1 : (2 : ℝ) ^ e * (n_odd : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
          have h2 : x ^ (1 - w) ≤ (2 * x ^ κ) * (n_odd : ℝ) := by
            calc x ^ (1 - w) ≤ (n : ℝ) := hnot1
              _ = (2 : ℝ) ^ e * (n_odd : ℝ) := h1.symm
              _ ≤ (2 * x ^ κ) * (n_odd : ℝ) := mul_le_mul_of_nonneg_right h2e_lt.le (Nat.cast_nonneg _)
          rw [div_le_iff₀ (by norm_num), Real.rpow_sub hxpos]
          have h3 := (div_le_iff₀ (by positivity : 0 < 2 * x ^ κ)).mpr (by linarith only [h2] : x ^ (1 - w) ≤ (n_odd : ℝ) * (2 * x ^ κ))
          have h4 : x ^ (1 - w) / (2 * x ^ κ) = x ^ (1 - w) / x ^ κ / 2 := by ring
          rw [h4] at h3; linarith only [h3]
        have hUV_hi : ((U_thr * Y * V_thr : ℕ) : ℝ) ≤ 8 * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) := by
          push_cast
          have hV_hi' : (V_thr : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 4 - ε) := by
            refine hVthr_le.trans ?_
            have h1 : Q_dy / x ^ ((3 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4 - ε) := by
              calc Q_dy / x ^ ((3 : ℝ) / 8) ≤ x ^ ((5 : ℝ) / 8 - ε) / x ^ ((3 : ℝ) / 8) := by gcongr
                _ = x ^ ((1 : ℝ) / 4 - ε) := by rw [← Real.rpow_sub hxpos]; congr 1; ring
            linarith only [h1]
          calc (U_thr : ℝ) * (Y : ℝ) * (V_thr : ℝ)
              ≤ (2 * x ^ ((3 : ℝ) / 8 + κ)) * x ^ (1 / C_exp) * (2 * x ^ ((1 : ℝ) / 4 - ε)) :=
                mul_le_mul (mul_le_mul hUthr_le hY_hi (Nat.cast_nonneg _) (by positivity)) hV_hi' (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (x ^ ((3 : ℝ) / 8 + κ) * x ^ (1 / C_exp) * x ^ ((1 : ℝ) / 4 - ε)) := by ring
            _ = 4 * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) := by
                rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
            _ ≤ 8 * x ^ ((5 : ℝ) / 8 - ε + κ + 1 / C_exp) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        exact hUV_hi.trans (hx_gap.trans hnodd_lo)
      exact_mod_cast hR
    have hnodd_not2 : ¬ 2 ^ 1 ∣ n_odd := by
      rw [pow_one]; intro h2d
      have := Nat.odd_iff.mp hnodd_odd; have := Nat.dvd_iff_mod_eq_zero.mp h2d; omega
    -- Apply `Part2Factor.exists_validTriple` (`k₂ = 1`):
    obtain ⟨p₁, p₂, u, v, m', hvt, huvm⟩ := exists_validTriple (by omega) hUthr2 hVthr2 hnodd_sm hnodd_ge hnodd_not2
    rcases hvt with ⟨hp1, hp2, hp12, hp2_leY, hp1_du, hp2_dv, hm'1, hu0_1, hu0_lt, hU_le, hv0_1, hv0_lt, hV_le,
      hu_le, hv_rng, hm'_rng, _⟩
    have hp1_gt : Y_low < p₁ := by
      by_contra hle; push Not at hle
      apply hnot5
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU_le, ?_⟩, ?_⟩, ?_⟩
      · have h1 : u = (u / p₁) * p₁ := (Nat.div_mul_cancel hp1_du).symm
        rw [h1]; exact Nat.mul_le_mul hu0_lt.le hle
      · intro q hq
        have hu_eq : (u / p₁) * p₁ = u := Nat.div_mul_cancel hp1_du
        rw [← hu_eq, Nat.primeFactors_mul (by omega) hp1.ne_zero] at hq
        rcases Finset.mem_union.mp hq with hq0 | hqp1
        · exact (hu_le q hq0).trans hle
        · rw [hp1.primeFactors, Finset.mem_singleton] at hqp1; omega
      · exact ⟨v * m' * 2 ^ e, by rw [← hn_eq, ← huvm]; ring⟩
    -- Locate `(i_u, i_v, i_m)`:
    have hY_ge1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
    have hu_lt_Ju : (u : ℝ) < B_u * (1 + Δ) ^ J_u := by
      have hu_le_UY : (u : ℝ) ≤ B_u * (2 * (Y : ℝ)) := by
        have h1 : u ≤ U_thr * p₁ := by rw [← Nat.div_mul_cancel hp1_du]; exact Nat.mul_le_mul_right p₁ hu0_lt.le
        have h2 : u ≤ U_thr * Y := h1.trans (Nat.mul_le_mul_left U_thr (hp12.trans hp2_leY))
        have h3 : (u : ℝ) ≤ (U_thr : ℝ) * (Y : ℝ) := by exact_mod_cast h2
        dsimp only [B_u]; nlinarith only [h3, hBu_pos, hY_ge1R]
      have hstep := pow_one_add_gt_of_steps hBu_pos
        (show B_u ≤ B_u * (2 * (Y : ℝ)) by nlinarith only [hBu_pos, hY_ge1R])
        hΔ_pos (by linarith only [hΔ_le_qtr])
      have hdiv : B_u * (2 * (Y : ℝ)) / B_u = 2 * (Y : ℝ) := mul_div_cancel_left₀ _ hBu_pos.ne'
      rw [hdiv] at hstep
      exact hu_le_UY.trans_lt hstep
    have hboxLo_u0 : boxLo B_u Δ 0 ≤ u := by
      unfold boxLo; rw [pow_zero, mul_one]; dsimp only [B_u]; rw [Nat.ceil_natCast]; exact hU_le
    obtain ⟨i_u, hiu_lt, hu_box⟩ := mem_box_exists hboxLo_u0 hu_lt_Ju
    have hv_lt_Jv : (v : ℝ) < B_v * (1 + Δ) ^ J_v := by
      have hv_le_VY : (v : ℝ) ≤ B_v * (2 * (Y : ℝ)) := by
        have h1 : v ≤ V_thr * p₂ := by rw [← Nat.div_mul_cancel hp2_dv]; exact Nat.mul_le_mul_right p₂ hv0_lt.le
        have h2 : v ≤ V_thr * Y := h1.trans (Nat.mul_le_mul_left V_thr hp2_leY)
        have h3 : (v : ℝ) ≤ (V_thr : ℝ) * (Y : ℝ) := by exact_mod_cast h2
        dsimp only [B_v]; nlinarith only [h3, hBv_pos, hY_ge1R]
      have hstep := pow_one_add_gt_of_steps hBv_pos
        (show B_v ≤ B_v * (2 * (Y : ℝ)) by nlinarith only [hBv_pos, hY_ge1R])
        hΔ_pos (by linarith only [hΔ_le_qtr])
      have hdiv : B_v * (2 * (Y : ℝ)) / B_v = 2 * (Y : ℝ) := mul_div_cancel_left₀ _ hBv_pos.ne'
      rw [hdiv] at hstep
      exact hv_le_VY.trans_lt hstep
    have hboxLo_v0 : boxLo B_v Δ 0 ≤ v := by
      unfold boxLo; rw [pow_zero, mul_one]; dsimp only [B_v]; rw [Nat.ceil_natCast]; exact hV_le
    obtain ⟨i_v, hiv_lt, hv_box⟩ := mem_box_exists hboxLo_v0 hv_lt_Jv
    -- Let `m := 2^e * m'` and locate `i_m < J_m`:
    set m : ℕ := 2 ^ e * m'
    have huvm_n : u * v * m = n := by dsimp only [m]; rw [← hn_eq, ← huvm]; ring
    have hu_rng : UOf i_u ≤ (u : ℝ) ∧ (u : ℝ) ≤ UOf i_u * (1 + Δ) := by
      refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hu_box).1), ?_⟩
      have hhi := (Finset.mem_Icc.mp hu_box).2; unfold boxHi at hhi
      have hcpos : 1 ≤ ⌈B_u * (1 + Δ) ^ (i_u + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
      simpa [UOf, pow_succ, mul_assoc] using (Nat.lt_ceil.mp (show u < ⌈B_u * (1 + Δ) ^ (i_u + 1)⌉₊ by omega)).le
    have hv_rng_r : VOf i_v ≤ (v : ℝ) ∧ (v : ℝ) ≤ VOf i_v * (1 + Δ) := by
      refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hv_box).1), ?_⟩
      have hhi := (Finset.mem_Icc.mp hv_box).2; unfold boxHi at hhi
      have hcpos : 1 ≤ ⌈B_v * (1 + Δ) ^ (i_v + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
      simpa [VOf, pow_succ, mul_assoc] using (Nat.lt_ceil.mp (show v < ⌈B_v * (1 + Δ) ^ (i_v + 1)⌉₊ by omega)).le
    have hBm_pos : 0 < BmOf i_u i_v := by dsimp only [BmOf, UOf, VOf]; positivity
    have hBm_le_m : BmOf i_u i_v ≤ (m : ℝ) := by
      have hprodR : (u : ℝ) * (v : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast huvm_n
      have huv_le : (u : ℝ) * (v : ℝ) ≤ 2 * (UOf i_u * VOf i_v) := by
        calc (u : ℝ) * (v : ℝ) ≤ (UOf i_u * (1 + Δ)) * (VOf i_v * (1 + Δ)) :=
              mul_le_mul hu_rng.2 hv_rng_r.2 (Nat.cast_nonneg _) (by dsimp only [UOf]; positivity)
          _ = (UOf i_u * VOf i_v) * (1 + Δ) ^ 2 := by ring
          _ ≤ (UOf i_u * VOf i_v) * 2 := mul_le_mul_of_nonneg_left h1Δ2_le2 (by dsimp only [UOf, VOf]; positivity)
          _ = 2 * (UOf i_u * VOf i_v) := by ring
      have h1 : x ^ (1 - w) ≤ (2 * (UOf i_u * VOf i_v)) * (m : ℝ) := by
        calc x ^ (1 - w) ≤ (n : ℝ) := hnot1
          _ = (u : ℝ) * (v : ℝ) * (m : ℝ) := hprodR.symm
          _ ≤ (2 * (UOf i_u * VOf i_v)) * (m : ℝ) := mul_le_mul_of_nonneg_right huv_le (Nat.cast_nonneg _)
      have h2 : x ^ (1 - w) / (2 * (UOf i_u * VOf i_v)) ≤ (m : ℝ) :=
        (div_le_iff₀ (by dsimp only [UOf, VOf]; positivity)).mpr (by linarith only [h1])
      refine (le_trans ?_ h2)
      dsimp only [BmOf]
      have h3 : x ^ (-2 * w) ≤ x ^ (-w) / 2 := by
        rw [le_div_iff₀ (by norm_num), show (-2 : ℝ) * w = -(2 * w) by ring,
          Real.rpow_neg hxpos.le, Real.rpow_neg hxpos.le]
        have h4 : (2 : ℝ) * (x ^ (2 * w))⁻¹ = (2 / x ^ w) * (x ^ w)⁻¹ := by
          rw [show (2 * w : ℝ) = w + w by ring, Real.rpow_add hxpos, mul_inv]; ring
        rw [mul_comm, h4]
        have h5 : 2 / x ^ w ≤ 1 := (div_le_one (by positivity)).mpr hx_2w
        nlinarith only [h5, inv_nonneg.mpr (Real.rpow_nonneg hxpos.le w)]
      calc (x / (UOf i_u * VOf i_v)) * x ^ (-2 * w)
          ≤ (x / (UOf i_u * VOf i_v)) * (x ^ (-w) / 2) := mul_le_mul_of_nonneg_left h3 (by dsimp only [UOf, VOf]; positivity)
        _ = (x * x ^ (-w)) / (2 * (UOf i_u * VOf i_v)) := by ring
        _ = x ^ (1 - w) / (2 * (UOf i_u * VOf i_v)) := by
            rw [Real.rpow_sub hxpos, Real.rpow_one, Real.rpow_neg hxpos.le, div_eq_mul_inv]; ring
    have hm_lt_Jm : (m : ℝ) < BmOf i_u i_v * (1 + Δ) ^ J_m := by
      have hprodR : (u : ℝ) * (v : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast huvm_n
      have hm_le_xK : (m : ℝ) ≤ x / (UOf i_u * VOf i_v) := by
        rw [le_div_iff₀ (by dsimp only [UOf, VOf]; positivity)]
        calc (m : ℝ) * (UOf i_u * VOf i_v) ≤ (m : ℝ) * ((u : ℝ) * (v : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hu_rng.1 hv_rng_r.1 (by dsimp only [VOf]; positivity) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ = (n : ℝ) := by rw [← hprodR]; ring
          _ ≤ x := hn_le_x
      have hstep := pow_one_add_gt_of_steps hBm_pos
        (show BmOf i_u i_v ≤ x / (UOf i_u * VOf i_v) by
          dsimp only [BmOf]
          have h1 : x ^ (-2 * w) ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hw_pos])).trans_eq (Real.rpow_zero x)
          exact mul_le_of_le_one_right (by dsimp only [UOf, VOf]; positivity) h1)
        hΔ_pos (by linarith only [hΔ_le_qtr])
      have hdiv : x / (UOf i_u * VOf i_v) / BmOf i_u i_v = x ^ (2 * w) := by
        dsimp only [BmOf]; rw [show (-2 : ℝ) * w = -(2 * w) by ring, Real.rpow_neg hxpos.le]
        have hUo : UOf i_u ≠ 0 := by dsimp only [UOf]; positivity
        have hVo : VOf i_v ≠ 0 := by dsimp only [VOf]; positivity
        field_simp [hUo, hVo, (Real.rpow_pos_of_pos hxpos (2 * w)).ne', hxpos.ne'] <;> ring
      rw [hdiv] at hstep
      exact hm_le_xK.trans_lt hstep
    have hboxLo_m0 : boxLo (BmOf i_u i_v) Δ 0 ≤ m := by
      unfold boxLo; rw [pow_zero, mul_one]; exact Nat.ceil_le.mpr hBm_le_m
    obtain ⟨i_m, him_lt, hm_box⟩ := mem_box_exists hboxLo_m0 hm_lt_Jm
    -- Check `t := (e, p₁, p₂, i_u, i_v, i_m) ∈ I_boxes` and `n ∈ BoxOf t`!
    set t := (e, p₁, p₂, i_u, i_v, i_m)
    have ht_in : t ∈ I_boxes := by
      refine Finset.mem_filter.mpr ⟨?_, hp12, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1_gt, hp12.trans hp2_leY⟩, hp1⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2.pos, hp2_leY⟩, hp2⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiu_lt,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiv_lt, Finset.mem_range.mpr him_lt⟩⟩⟩⟩⟩
      · -- `UOf i_u ≤ x^(3/8 + 2κ)`:
        have hu_le_UY : (u : ℝ) ≤ (U_thr : ℝ) * (Y : ℝ) := by
          have h1 : u ≤ U_thr * p₁ := by rw [← Nat.div_mul_cancel hp1_du]; exact Nat.mul_le_mul_right p₁ hu0_lt.le
          exact_mod_cast h1.trans (Nat.mul_le_mul_left U_thr (hp12.trans hp2_leY))
        calc UOf i_u ≤ (u : ℝ) := hu_rng.1
          _ ≤ (U_thr : ℝ) * (Y : ℝ) := hu_le_UY
          _ ≤ (2 * x ^ ((3 : ℝ) / 8 + κ)) * x ^ (1 / C_exp) :=
              mul_le_mul hUthr_le hY_hi (Nat.cast_nonneg _) (by positivity)
          _ ≤ (x ^ (κ / 2) * x ^ ((3 : ℝ) / 8 + κ)) * x ^ (κ / 2) := by
              have h2k : (2 : ℝ) ≤ x ^ (κ / 2) := by
                have h4 := Real.sqrt_le_sqrt hx_4κ
                rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                  Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le] at h4
                simpa [div_eq_mul_inv] using h4
              have h1Ck : x ^ (1 / C_exp) ≤ x ^ (κ / 2) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, η_box] at h1C_le ⊢; linarith only [h1C_le, hε])
              exact mul_le_mul (mul_le_mul_of_nonneg_right h2k (by positivity)) h1Ck (by positivity) (by positivity)
          _ = x ^ ((3 : ℝ) / 8 + 2 * κ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      · -- `VOf i_v ≤ (Q_dy / x^(3/8)) * x^κ`:
        have hv_le_VY : (v : ℝ) ≤ (V_thr : ℝ) * (Y : ℝ) := by
          have h1 : v ≤ V_thr * p₂ := by rw [← Nat.div_mul_cancel hp2_dv]; exact Nat.mul_le_mul_right p₂ hv0_lt.le
          exact_mod_cast h1.trans (Nat.mul_le_mul_left V_thr hp2_leY)
        calc VOf i_v ≤ (v : ℝ) := hv_rng_r.1
          _ ≤ (V_thr : ℝ) * (Y : ℝ) := hv_le_VY
          _ ≤ (2 * (Q_dy / x ^ ((3 : ℝ) / 8))) * x ^ (1 / C_exp) :=
              mul_le_mul hVthr_le hY_hi (Nat.cast_nonneg _) (by positivity)
          _ ≤ (x ^ (κ / 2) * (Q_dy / x ^ ((3 : ℝ) / 8))) * x ^ (κ / 2) := by
              have h2k : (2 : ℝ) ≤ x ^ (κ / 2) := by
                have h4 := Real.sqrt_le_sqrt hx_4κ
                rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                  Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le] at h4
                simpa [div_eq_mul_inv] using h4
              have h1Ck : x ^ (1 / C_exp) ≤ x ^ (κ / 2) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, η_box] at h1C_le ⊢; linarith only [h1C_le, hε])
              exact mul_le_mul (mul_le_mul_of_nonneg_right h2k (by positivity)) h1Ck (by positivity) (by positivity)
          _ = (Q_dy / x ^ ((3 : ℝ) / 8)) * x ^ κ := by
              rw [mul_comm (x ^ (κ / 2)), mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
      · -- `UOf i_u * VOf i_v * MOf i_u i_v i_m * (1 + Δ)^3 ≤ x`:
        have hm_lo : MOf i_u i_v i_m ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hm_box).1)
        have hprodR : (u : ℝ) * (v : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast huvm_n
        have h1 : UOf i_u * VOf i_v * MOf i_u i_v i_m ≤ (n : ℝ) := by
          rw [← hprodR]
          exact mul_le_mul (mul_le_mul hu_rng.1 hv_rng_r.1 (by dsimp only [VOf]; positivity) (Nat.cast_nonneg _))
            hm_lo (by dsimp only [MOf, BmOf, UOf, VOf]; positivity) (by positivity)
        have h2 := (le_div_iff₀ (by positivity : 0 < (1 + Δ) ^ 3)).mp hnot2
        nlinarith only [h1, h2, show 0 < (1 + Δ) ^ 3 by positivity]
      · -- `1 ≤ LOf p₁ i_u`:
        dsimp only [LOf]
        exact Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))) (Nat.cast_pos.mpr hp1.pos))
      · -- `LOf p₁ i_u ≤ ROf p₁ i_u` (via witness `u / p₁`):
        have hL_le : LOf p₁ i_u ≤ u / p₁ := by
          dsimp only [LOf]; refine Nat.ceil_le.mpr ?_
          rw [div_le_iff₀ (Nat.cast_pos.mpr hp1.pos), ← Nat.cast_mul, Nat.div_mul_cancel hp1_du]
          exact_mod_cast (Finset.mem_Icc.mp hu_box).1
        have hR_ge : u / p₁ ≤ ROf p₁ i_u := by
          dsimp only [ROf]; refine le_min (by omega) ?_
          rw [Nat.le_div_iff_mul_le hp1.pos, Nat.div_mul_cancel hp1_du]
          exact (Finset.mem_Icc.mp hu_box).2
        exact hL_le.trans hR_ge
    -- Now show `n ∈ BoxOf t`, contradicting `hn_not`!
    apply hn_not
    refine Finset.mem_biUnion.mpr ⟨t, ht_in, ?_⟩
    have hu_in_U : u ∈ UboxOf t := by
      refine Finset.mem_image.mpr ⟨u / p₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hu_le, ?_⟩, Nat.mul_div_cancel' hp1_du⟩
      · dsimp only [LOf]; refine Nat.ceil_le.mpr ?_
        rw [div_le_iff₀ (Nat.cast_pos.mpr hp1.pos), ← Nat.cast_mul, Nat.div_mul_cancel hp1_du]
        exact_mod_cast (Finset.mem_Icc.mp hu_box).1
      · dsimp only [ROf]; refine le_min (by omega) ?_
        rw [Nat.le_div_iff_mul_le hp1.pos, Nat.div_mul_cancel hp1_du]
        exact (Finset.mem_Icc.mp hu_box).2
      · have hu_odd : Odd u := (Nat.odd_mul.mp (Nat.odd_mul.mp (huvm ▸ hnodd_odd)).1).1
        rw [← Nat.mul_div_cancel' hp1_du] at hu_odd
        exact (Nat.odd_mul.mp hu_odd).2
    have hv_in_V : v ∈ VboxOf t := by
      have hv_odd : Odd v := (Nat.odd_mul.mp (Nat.odd_mul.mp (huvm ▸ hnodd_odd)).1).2
      have hv_pow : powPart v ≤ W_pow :=
        (Nat.le_of_dvd (powPart_pos n) (powPart_dvd_of_dvd (by omega) ⟨u * m, by rw [← huvm_n]; ring⟩)).trans hnot4
      exact Finset.mem_filter.mpr ⟨hv_box, hv_odd, hp2_dv, hv0_1, hv0_lt, hv_rng, hv_pow⟩
    have hm_in_M : m ∈ MboxOf t := by
      have hm_div : m / 2 ^ e = m' := Nat.mul_div_right m' (by positivity)
      have hm'_odd : Odd m' := (Nat.odd_mul.mp (huvm ▸ hnodd_odd)).2
      exact Finset.mem_filter.mpr ⟨hm_box, dvd_mul_right (2 ^ e) m', by rw [hm_div]; exact hm'_odd, by rw [hm_div]; exact hm'_rng⟩
    exact Finset.mem_image.mpr ⟨(u * v, m), Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu_in_U, hv_in_V⟩, rfl⟩, hm_in_M⟩, huvm_n⟩
  -- Bound cardinalities of `T1, T2, T3, T4, T5` by `100 * x^(1 - η_box)`:
  have hT1_card : (T1.card : ℝ) ≤ x ^ (1 - η_box) := by
    have hsub : T1 ⊆ Finset.Icc 1 ⌊x ^ (1 - w)⌋₊ := fun n hn => by
      have hf := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf.1).1, Nat.le_floor hf.2.le⟩
    calc (T1.card : ℝ) ≤ ((Finset.Icc 1 ⌊x ^ (1 - w)⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊x ^ (1 - w)⌋₊ : ℝ) := by simp
      _ ≤ x ^ (1 - w) := Nat.floor_le (by positivity)
      _ ≤ x ^ (1 - η_box) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [w, η_box]; linarith only [hε])
  have hT2_card : (T2.card : ℝ) ≤ 10 * x ^ (1 - η_box) := by
    have hlo : x - 4 * Δ * x ≤ x / (1 + Δ) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have hΔsq : Δ ^ 2 ≤ Δ / 4 := by nlinarith only [hΔ_pos, hΔ_le_qtr]
      have hΔcu : Δ ^ 3 ≤ Δ / 16 := by nlinarith only [hΔsq, hΔ_pos, hΔ_le_qtr]
      have h1 : (1 + Δ) ^ 3 ≤ 1 + 4 * Δ := by
        linarith only [show (1 + Δ) ^ 3 = 1 + 3 * Δ + 3 * Δ ^ 2 + Δ ^ 3 by ring, hΔsq, hΔcu, hΔ_pos]
      have h2 : (1 - 4 * Δ) * (1 + 4 * Δ) ≤ 1 := by nlinarith only [hΔ_pos]
      have h3 : 0 ≤ 1 - 4 * Δ := by linarith only [hΔ_le_qtr]
      have hmul : (x - 4 * Δ * x) * (1 + Δ) ^ 3 ≤ x * ((1 - 4 * Δ) * (1 + 4 * Δ)) := by
        rw [show x - 4 * Δ * x = x * (1 - 4 * Δ) by ring, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h3) hxpos.le
      nlinarith only [hmul, h2, hxpos]
    have hsub : T2 ⊆ Finset.Icc (⌊x - 4 * Δ * x⌋₊ + 1) N_x := fun n hn => by
      have hf := Finset.mem_filter.mp hn
      refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp hf.1).2⟩
      have hlt : x - 4 * Δ * x < (n : ℝ) := hlo.trans_lt hf.2
      by_contra hle; push Not at hle
      have h1 : (n : ℝ) ≤ (⌊x - 4 * Δ * x⌋₊ : ℝ) := by exact_mod_cast (show n ≤ ⌊x - 4 * Δ * x⌋₊ by omega)
      have h2 : (⌊x - 4 * Δ * x⌋₊ : ℝ) ≤ x - 4 * Δ * x := Nat.floor_le (by nlinarith only [hΔ_le_qtr, hxpos])
      linarith only [hlt, h1, h2]
    have hcard : (T2.card : ℝ) ≤ (N_x : ℝ) - (⌊x - 4 * Δ * x⌋₊ : ℝ) := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      by_cases hle : ⌊x - 4 * Δ * x⌋₊ ≤ N_x
      · have hc' : T2.card ≤ N_x - ⌊x - 4 * Δ * x⌋₊ := by omega
        have hR : (T2.card : ℝ) ≤ ((N_x - ⌊x - 4 * Δ * x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hc'
        rwa [Nat.cast_sub hle] at hR
      · have hfl_le : ⌊x - 4 * Δ * x⌋₊ ≤ N_x := Nat.floor_mono (by nlinarith only [hΔ_pos, hxpos])
        omega
    have hNx_le : (N_x : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hfl_gt : x - 4 * Δ * x - 1 < (⌊x - 4 * Δ * x⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (x - 4 * Δ * x); linarith only [hlt]
    have hΔx : Δ * x = x ^ (1 - η_box) := by
      dsimp only [Δ]; rw [Real.rpow_sub hxpos, Real.rpow_one, Real.rpow_neg hxpos.le]; ring
    have h1_le : 1 ≤ x ^ (1 - η_box) := Real.one_le_rpow hx1 (by dsimp only [η_box]; linarith only [hε1])
    linarith only [hcard, hNx_le, hfl_gt, hΔx, h1_le]
  have hT3_card : (T3.card : ℝ) ≤ x ^ (1 - η_box) := by
    have h2E_pos : 1 ≤ 2 ^ E_max := Nat.one_le_pow _ _ (by decide)
    have h2E_ge : x ^ κ ≤ ((2 ^ E_max : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide) ⌈x ^ κ⌉₊)
    have hsub : T3 ⊆ (Finset.Icc 1 (N_x / 2 ^ E_max)).image (fun t => 2 ^ E_max * t) := by
      intro n hn
      obtain ⟨hnI, ⟨t, rfl⟩⟩ := Finset.mem_filter.mp hn
      have ht1 : 1 ≤ t := by
        by_contra h0; push Not at h0
        have : t = 0 := by omega
        rw [this, mul_zero] at hnI; have := (Finset.mem_Icc.mp hnI).1; omega
      exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, (Nat.le_div_iff_mul_le h2E_pos).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hnI).2)⟩, rfl⟩
    have hc : T3.card ≤ N_x / 2 ^ E_max :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
    calc (T3.card : ℝ) ≤ ((N_x / 2 ^ E_max : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (N_x : ℝ) / ((2 ^ E_max : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ x / x ^ κ := div_le_div₀ hxpos.le (Nat.floor_le hxpos.le) (by positivity) h2E_ge
      _ = x ^ (1 - κ) := by rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ x ^ (1 - η_box) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, η_box]; linarith only [hε])
  have hT4_card : (T4.card : ℝ) ≤ 32 * x ^ (1 - η_box) := by
    refine (card_powPart_gt_le N_x W_pow hNx1 hWpow1).trans ?_
    have hW_ge : x ^ (2 * w) / 2 ≤ (W_pow : ℝ) := by
      have h1 : 2 ≤ x ^ (2 * w) := hx_2w.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hw_pos]))
      have hlt := Nat.lt_floor_add_one (x ^ (2 * w))
      linarith only [h1, hlt]
    have hrtW : x ^ w / 2 ≤ Real.sqrt (W_pow : ℝ) := by
      have h1 : (x ^ w / 2) ^ 2 ≤ (W_pow : ℝ) := by
        rw [div_pow, ← Real.rpow_natCast (x ^ w) 2, ← Real.rpow_mul hxpos.le, show w * ((2 : ℕ) : ℝ) = 2 * w by push_cast; ring]
        linarith only [hW_ge, show (0 : ℝ) ≤ x ^ (2 * w) by positivity]
      exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt h1)
    calc 16 * (N_x : ℝ) / Real.sqrt (W_pow : ℝ)
        ≤ 16 * x / (x ^ w / 2) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.floor_le hxpos.le) (by norm_num)) (by positivity) hrtW
      _ = 32 * x ^ (1 - w) := by rw [Real.rpow_sub hxpos, Real.rpow_one]; ring
      _ ≤ 32 * x ^ (1 - η_box) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [w, η_box]; linarith only [hε])) (by norm_num)
  have hT5_card : (T5.card : ℝ) ≤ x ^ (1 - η_box) := by
    have hU_lo4 : x ^ ((1 : ℝ) / 4) ≤ (U_thr : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hκ_pos])).trans hUthr_ge
    have hU_hi2 : (U_thr : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      refine hUthr_le.trans ?_
      calc 2 * x ^ ((3 : ℝ) / 8 + κ) ≤ x ^ w * x ^ ((3 : ℝ) / 8 + κ) :=
            mul_le_mul_of_nonneg_right hx_2w (by positivity)
        _ = x ^ ((3 : ℝ) / 8 + κ + w) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith only [hε1])
    refine (hSp1 x U_thr hx_sp1 hU_lo4 hU_hi2).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [η_box]; linarith only [hε1])
  have hTrem_card : (T_rem.card : ℝ) ≤ 50 * x ^ (1 - η_box) := by
    have hc : T_rem.card ≤ T1.card + T2.card + T3.card + T4.card + T5.card :=
      (Finset.card_le_card hTrem_cov).trans
        ((Finset.card_union_le _ _).trans (add_le_add
          ((Finset.card_union_le _ _).trans (add_le_add
            ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl)) le_rfl))
    have hcR : (T_rem.card : ℝ) ≤ (T1.card : ℝ) + (T2.card : ℝ) + (T3.card : ℝ) + (T4.card : ℝ) + (T5.card : ℝ) := by
      exact_mod_cast hc
    linarith only [hcR, hT1_card, hT2_card, hT3_card, hT4_card, hT5_card, show (0 : ℝ) ≤ x ^ (1 - η_box) by positivity]
  have hPartB : apDiscOn T_rem Qset a ≤ (2 + 200 * C_tr) * x ^ (1 - η_box / 2) := by
    set Q_hi : ℕ := ⌊2 * Q_dy⌋₊
    have hQhi1 : 1 ≤ Q_hi := Nat.le_floor (by exact_mod_cast (by linarith only [hQ1] : (1 : ℝ) ≤ 2 * Q_dy))
    have hQhi_le : (Q_hi : ℝ) ≤ 2 * Q_dy := Nat.floor_le (by positivity)
    have hQhi_x : (Q_hi : ℝ) ≤ x := by
      refine hQhi_le.trans ?_
      calc 2 * Q_dy ≤ x ^ w * x ^ ((5 : ℝ) / 8 - ε) := mul_le_mul hx_2w hQ_hi hQ_pos.le (by positivity)
        _ = x ^ ((5 : ℝ) / 8 - ε + w) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [w]; linarith only [hε, hε1])
        _ = x := Real.rpow_one x
    have hQset_sub : Qset ⊆ Finset.Icc 1 Q_hi := fun q hq =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hQ1.trans (hQset q hq).1, Nat.le_floor (hQset q hq).2.1⟩
    have hTrem_sub : T_rem ⊆ Finset.Icc 1 N_x := fun n hn => by
      have h1 := (Finset.mem_sdiff.mp hn).1
      rw [smoothSet_eq_primeFactors x y (by linarith only [hy4])] at h1
      exact (Finset.mem_filter.mp h1).1
    refine (hTriv hx1 hQhi1 hQhi_x hTrem_sub hQset_sub).trans ?_
    have h1 : (Q_hi : ℝ) ≤ 2 * x ^ (1 - η_box / 2) := by
      calc (Q_hi : ℝ) ≤ 2 * Q_dy := hQhi_le
        _ ≤ 2 * x ^ ((5 : ℝ) / 8 - ε) := mul_le_mul_of_nonneg_left hQ_hi (by norm_num)
        _ ≤ 2 * x ^ (1 - η_box / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [η_box]; linarith only [hε])) (by norm_num)
    have hxa_δ : (x + (a.natAbs : ℝ)) ^ δ_tr ≤ 2 * x ^ δ_tr := by
      have h1' : x + (a.natAbs : ℝ) ≤ 2 * x := by linarith only [hx_2a, Nat.cast_nonneg (α := ℝ) a.natAbs]
      calc (x + (a.natAbs : ℝ)) ^ δ_tr ≤ (2 * x) ^ δ_tr := Real.rpow_le_rpow (by positivity) h1' hδtr_pos.le
        _ = (2 : ℝ) ^ δ_tr * x ^ δ_tr := Real.mul_rpow (by norm_num) hxpos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * x ^ δ_tr :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [δ_tr, η_box]; linarith only [hε1])) (by positivity)
        _ = 2 * x ^ δ_tr := by rw [Real.rpow_one]
    have h2 : C_tr * (T_rem.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ_tr ≤ 200 * C_tr * x ^ (1 - η_box / 2) := by
      calc C_tr * (T_rem.card : ℝ) * (x + (a.natAbs : ℝ)) ^ δ_tr
          ≤ C_tr * (50 * x ^ (1 - η_box)) * (2 * x ^ δ_tr) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTrem_card hCtr.le) hxa_δ (by positivity) (by positivity)
        _ = 100 * C_tr * (x ^ (1 - η_box) * x ^ δ_tr) := by ring
        _ = 100 * C_tr * x ^ (1 - η_box + δ_tr) := by rw [← Real.rpow_add hxpos]
        _ ≤ 200 * C_tr * x ^ (1 - η_box / 2) := by
            have hle : x ^ (1 - η_box + δ_tr) ≤ x ^ (1 - η_box / 2) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [δ_tr]; linarith only [hη_pos])
            nlinarith only [hle, hCtr, show 0 ≤ x ^ (1 - η_box / 2) by positivity]
    linarith only [h1, h2]
  refine hsplit_disc.trans ?_
  rw [hCfin_eq]
  linarith only [hPartA, hPartB]

/-! ### 3. Master Part 2 theorem (`part2_theorem : Part2Stmt`) -/

/-- Part 2 (Pascadi 2025 Theorem 1.5): uniform `L¹` AP discrepancy bound for smooth numbers
up to modulus `Q ≤ x^(5/8 - ε)`. -/
theorem part2_theorem : Part2Stmt := by
  intro a ha A ε_raw hA hε_raw
  set ε : ℝ := min ε_raw (1 / 100)
  have hε : 0 < ε := lt_min hε_raw (by norm_num)
  have hε1 : ε ≤ 1 / 100 := min_le_right _ _
  have hε_le_raw : ε ≤ ε_raw := min_le_left _ _
  set η_box : ℝ := ε / 100000
  set C_exp : ℝ := max 100000000 (100000000 / ε)
  have hCexp1 : 1 ≤ C_exp := (by norm_num : (1 : ℝ) ≤ 100000000).trans (le_max_left _ _)
  have hCexp4 : 4 ≤ C_exp := (by norm_num : (4 : ℝ) ≤ 100000000).trans (le_max_left _ _)
  have hCexp_sm : 100 / (ε / 4) ≤ C_exp := by
    have h1 : 100 / (ε / 4) = 400 / ε := by ring
    rw [h1]
    exact (div_le_div_of_nonneg_right (by norm_num) hε.le).trans (le_max_right _ _)
  obtain ⟨C_sm, hCsm, hSmallQ⟩ := smooth_small_q_ap_bound a A (ε / 4) C_exp hA (by positivity) (by linarith) hCexp_sm
  obtain ⟨X₀_cep, _, hCEP⟩ := smoothSet_card_lower_polylog C_exp hCexp4
  obtain ⟨C_dy, hCdy, X₀_dy, _, hDy⟩ := smooth_dyadic_Q_ap_bound a ha hε hε1
  have h2C_le : 2 / C_exp ≤ η_box / 500 := by
    have h1 : 1000 / η_box = 100000000 / ε := by dsimp only [η_box]; field_simp [hε.ne']; norm_num
    have hge : 1000 / η_box ≤ C_exp := h1 ▸ le_max_right _ _
    have hpos : 0 < η_box := by dsimp only [η_box]; positivity
    have := (div_le_iff₀ hpos).mp hge
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_cep ≤ x ∧ X₀_dy ≤ x ∧
      (4 * (1 + Real.log x)) * (Real.log x) ^ A ≤ x ^ (η_box / 4) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (A + 1) (show (0 : ℝ) < η_box / 8 by positivity)).bound (by norm_num : (0 : ℝ) < 1)
    have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < η_box / 8 by positivity)).eventually_ge_atTop (8 : ℝ)
    filter_upwards [eventually_ge_atTop X₀_cep, eventually_ge_atTop X₀_dy, hlo, hpow,
      eventually_ge_atTop (3 : ℝ)] with x h1 h2 h3 h4 hx3
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have h1log : 1 ≤ Real.log x := by
      have := Real.exp_one_lt_d9
      linarith [Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < x), Real.log_exp 1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h3
    refine ⟨h1, h2, ?_⟩
    calc (4 * (1 + Real.log x)) * (Real.log x) ^ A
        ≤ (8 * Real.log x) * (Real.log x) ^ A :=
          mul_le_mul_of_nonneg_right (by linarith only [h1log]) (by positivity)
      _ = 8 * ((Real.log x) ^ A * Real.log x) := by ring
      _ = 8 * (Real.log x) ^ (A + 1) := by rw [Real.rpow_add_one hlog_pos.ne']
      _ ≤ x ^ (η_box / 8) * x ^ (η_box / 8) := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = x ^ (η_box / 4) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀_raw, hX₀_raw⟩ := hev
  set X_big : ℝ := max 16 (max X₀_cep (max X₀_dy X₀_raw))
  -- Trivial constant for `3 ≤ x < X_big`:
  set C_small_x : ℝ := 2 * X_big ^ 2 * (Real.log X_big) ^ A
  set C_bound : ℝ := max (C_sm + C_dy) C_small_x
  have hCbound_pos : 0 < C_bound := lt_of_lt_of_le (by positivity : 0 < C_sm + C_dy) (le_max_left _ _)
  refine ⟨C_exp, C_bound, hCexp1, hCbound_pos, ?_⟩
  intro x y Q hx3 hy_lo hy_hi hQ1 hQ_hi
  -- Note `Smooth` in `Part2Stmt` is definitionally `smoothSet x y`!
  change ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
    C_bound * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hx_lt : x < X_big
  · -- Small `x < X_big`: trivial bound `≤ 2 * x^2 ≤ C_small_x * |Smooth| / (log x)^A`!
    have hSm1 : (1 : ℝ) ≤ ((smoothSet x y).card : ℝ) := one_le_smoothSet_card hx1
    have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤ 2 * x := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hcard_le : ((smoothSet x y).card : ℝ) ≤ x := by
        have hc : (smoothSet x y).card ≤ ⌊x⌋₊ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
        exact (by exact_mod_cast hc : ((smoothSet x y).card : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hxpos.le)
      have hc1 : (((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤ x :=
        le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hcard_le
      have hc2 : (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) ≤ x :=
        (div_le_self (Nat.cast_nonneg _) hφ1).trans (le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hcard_le)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hQcard : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q (Int.natAbs a))).card : ℝ) ≤ x := by
      have hc : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q (Int.natAbs a))).card ≤ ⌊Q⌋₊ :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
      have hQx : Q ≤ x := hQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
      exact (by exact_mod_cast hc : (_ : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans ((Nat.floor_le (by linarith)).trans hQx)
    have hlog_le : (Real.log x) ^ A ≤ (Real.log X_big) ^ A :=
      Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hxpos hx_lt.le) hA.le
    calc (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q (Int.natAbs a))).card : ℝ) * (2 * x)
        ≤ x * (2 * x) := mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 2 * x ^ 2 := by ring
      _ ≤ 2 * X_big ^ 2 := by nlinarith
      _ = (2 * X_big ^ 2 * (Real.log X_big) ^ A) * 1 / (Real.log X_big) ^ A := by
          have hpos : 0 < (Real.log X_big) ^ A := Real.rpow_pos_of_pos (Real.log_pos (by linarith [le_max_left (16 : ℝ) (max X₀_cep (max X₀_dy X₀_raw))])) A
          field_simp [hpos.ne']
      _ ≤ C_bound * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by
          have hC : 2 * X_big ^ 2 * (Real.log X_big) ^ A ≤ C_bound := le_max_right _ _
          exact div_le_div₀ (by positivity) (mul_le_mul hC hSm1 zero_le_one hCbound_pos.le) (Real.rpow_pos_of_pos hlog_pos A) hlog_le
  · -- Large `x ≥ X_big`: split at `Q₀ := x^(1/2 - ε/4)`!
    push Not at hx_lt
    obtain ⟨hx_cep, hx_dy, hx_ev⟩ :=
      hX₀_raw x ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 16 _).trans hx_lt)))
    have hQ_hi_ε : Q ≤ x ^ ((5 : ℝ) / 8 - ε) :=
      hQ_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hy_le_x : y ≤ x :=
      hy_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by rw [div_le_one (by linarith)]; exact hCexp1)).trans_eq (Real.rpow_one x))
    set Q₀ : ℝ := x ^ ((1 : ℝ) / 2 - ε / 4)
    have hQ0_1 : 1 ≤ Q₀ := Real.one_le_rpow hx1 (by linarith)
    have hQ0_pos : 0 < Q₀ := by linarith
    by_cases hQ_small : Q ≤ Q₀
    · -- Purely in the small-`q` regime: `SmoothGrh.smooth_small_q_ap_bound` closes immediately!
      refine (hSmallQ x y Q hx3 hy_lo hy_le_x hQ1 hQ_small).trans ?_
      have hC : C_sm ≤ C_bound := (by linarith : C_sm ≤ C_sm + C_dy).trans (le_max_left _ _)
      gcongr
    · -- Split `q ∈ [1, ⌊Q⌋₊]` into `q ≤ ⌊Q₀⌋₊` and dyadic blocks `Q_j = Q₀ * 2^j` for `j < J_Q`!
      push Not at hQ_small
      set Qall := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))
      set Qlow := (Finset.Icc 1 ⌊Q₀⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))
      set Qhigh := (Finset.Icc (⌊Q₀⌋₊ + 1) ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))
      have hQ_split : Qall = Qlow ∪ Qhigh := by
        ext q; simp only [Qall, Qlow, Qhigh, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        have hfl : ⌊Q₀⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_mono hQ_small.le
        omega
      have hQ_disj : Disjoint Qlow Qhigh := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
      change apDiscOn (smoothSet x y) Qall a ≤ C_bound * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A
      have hsum_split : apDiscOn (smoothSet x y) Qall a =
          apDiscOn (smoothSet x y) Qlow a + apDiscOn (smoothSet x y) Qhigh a := by
        unfold apDiscOn; rw [hQ_split, Finset.sum_union hQ_disj]
      rw [hsum_split]
      -- Small-`q` part:
      have hLow_bd : apDiscOn (smoothSet x y) Qlow a ≤ C_sm * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A :=
        hSmallQ x y Q₀ hx3 hy_lo hy_le_x hQ0_1 le_rfl
      -- Large-`q` dyadic partition:
      set J_Q : ℕ := Nat.clog 2 ⌈Q / Q₀⌉₊ + 1
      let Qblk : ℕ → Finset ℕ := fun j =>
        Qhigh.filter (fun q => Q₀ * (2 : ℝ) ^ j ≤ (q : ℝ) ∧ (q : ℝ) < Q₀ * (2 : ℝ) ^ (j + 1))
      have hQhigh_cov : Qhigh ⊆ (Finset.range J_Q).biUnion Qblk := by
        intro q hq
        have hq_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hq_gt : Q₀ < (q : ℝ) := by
          have := Nat.lt_floor_add_one Q₀
          have h1 : (⌊Q₀⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_I.1
          linarith
        have hq_le : (q : ℝ) ≤ Q := (show (q : ℝ) ≤ (⌊Q⌋₊ : ℝ) by exact_mod_cast hq_I.2).trans (Nat.floor_le (by linarith))
        have h2JQ : Q < Q₀ * (2 : ℝ) ^ J_Q := by
          have h1 : ⌈Q / Q₀⌉₊ ≤ 2 ^ (Nat.clog 2 ⌈Q / Q₀⌉₊) := Nat.le_pow_clog (by decide) _
          have h2 : Q / Q₀ ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈Q / Q₀⌉₊) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
          have h3 : (2 : ℝ) ^ (Nat.clog 2 ⌈Q / Q₀⌉₊) < (2 : ℝ) ^ J_Q := by
            dsimp only [J_Q]; rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 ⌈Q / Q₀⌉₊) by positivity]
          exact (div_lt_iff₀ hQ0_pos).mp (h2.trans_lt h3) |>.trans_eq (mul_comm _ _)
        -- Pick smallest `k ≤ J_Q` with `(q : ℝ) < Q₀ * 2^k`:
        have hex : ∃ k, k ≤ J_Q ∧ (q : ℝ) < Q₀ * (2 : ℝ) ^ k := ⟨J_Q, le_rfl, hq_le.trans_lt h2JQ⟩
        set k := Nat.find hex
        have hk : k ≤ J_Q ∧ (q : ℝ) < Q₀ * (2 : ℝ) ^ k := Nat.find_spec hex
        have hk1 : 1 ≤ k := by
          by_contra hk0; have : k = 0 := by omega
          have hlt0 := hk.2; rw [this, pow_zero, mul_one] at hlt0; linarith
        refine Finset.mem_biUnion.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hq, ?_, ?_⟩⟩
        · by_contra hlt; push Not at hlt
          exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hlt⟩
        · rw [Nat.sub_add_cancel hk1]; exact hk.2
      have hHigh_le : apDiscOn (smoothSet x y) Qhigh a ≤ ∑ j ∈ Finset.range J_Q, apDiscOn (smoothSet x y) (Qblk j) a := by
        unfold apDiscOn
        set f_q : ℕ → ℝ := fun q =>
          |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
            (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)|
        have hf_nn : ∀ q, 0 ≤ f_q q := fun _ => abs_nonneg _
        exact (Finset.sum_le_sum_of_subset_of_nonneg hQhigh_cov fun q _ _ => hf_nn q).trans
          (sum_biUnion_le_of_nonneg (Finset.range J_Q) Qblk f_q hf_nn)
      have hper_j : ∀ j ∈ Finset.range J_Q, apDiscOn (smoothSet x y) (Qblk j) a ≤ C_dy * x ^ (1 - η_box / 2) := by
        intro j _
        by_cases hne : (Qblk j).Nonempty
        · obtain ⟨q_wit, hq_wit⟩ := hne
          have hwf := Finset.mem_filter.mp hq_wit
          have hq_le : (q_wit : ℝ) ≤ Q :=
            (show (q_wit : ℝ) ≤ (⌊Q⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hwf.1).1).2).trans (Nat.floor_le (by linarith))
          set Q_j := Q₀ * (2 : ℝ) ^ j
          have hQj_lo : x ^ ((1 : ℝ) / 2 - ε / 4) ≤ Q_j :=
            le_mul_of_one_le_right hQ0_pos.le (one_le_pow₀ (by norm_num))
          have hQj_hi : Q_j ≤ x ^ ((5 : ℝ) / 8 - ε) := hwf.2.1.trans (hq_le.trans hQ_hi_ε)
          refine hDy hx_dy hy_lo hy_hi hQj_lo hQj_hi fun q hq => ?_
          have hf := Finset.mem_filter.mp hq
          refine ⟨hf.2.1, ?_, (Finset.mem_filter.mp hf.1).2⟩
          have hlt := hf.2.2; rw [pow_succ] at hlt; linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold apDiscOn; simp; positivity
      have hJQ_le : (J_Q : ℝ) ≤ 4 * (1 + Real.log x) := by
        have harg : (⌈Q / Q₀⌉₊ : ℝ) ≤ x := by
          have h1 : Q / Q₀ ≤ x ^ ((1 : ℝ) / 8) := by
            calc Q / Q₀ ≤ x ^ ((5 : ℝ) / 8 - ε) / x ^ ((1 : ℝ) / 2 - ε / 4) := by gcongr
              _ = x ^ ((1 : ℝ) / 8 - 3 * ε / 4) := by rw [← Real.rpow_sub hxpos]; congr 1; ring
              _ ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          have h2 : x ^ ((1 : ℝ) / 8) + 1 ≤ x := by
            have hx16 : (16 : ℝ) ≤ x := (le_max_left 16 _).trans hx_lt
            have h3 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            have h4 : x ^ ((1 : ℝ) / 2) ≤ x / 2 := by
              rw [le_div_iff₀ (by norm_num)]
              have := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ x by linarith)
              rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_eq_rpow] at this
              calc x ^ ((1 : ℝ) / 2) * 2 ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := by gcongr
                _ = x := by rw [← Real.rpow_add hxpos]; norm_num
            linarith
          exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
        exact clog_two_add_one_le ⌈Q / Q₀⌉₊ hx1 harg
      have hHigh_bd : apDiscOn (smoothSet x y) Qhigh a ≤ C_dy * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by
        have h1 : apDiscOn (smoothSet x y) Qhigh a ≤ (J_Q : ℝ) * (C_dy * x ^ (1 - η_box / 2)) := by
          refine hHigh_le.trans ((Finset.sum_le_sum hper_j).trans ?_)
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; exact le_rfl
        refine h1.trans ?_
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
        have hSm_lo : x ^ (1 - 2 / C_exp) ≤ ((smoothSet x y).card : ℝ) := hCEP x y hx_cep hy_lo
        calc (J_Q : ℝ) * (C_dy * x ^ (1 - η_box / 2)) * (Real.log x) ^ A
            = C_dy * (((J_Q : ℝ) * (Real.log x) ^ A) * x ^ (1 - η_box / 2)) := by ring
          _ ≤ C_dy * (((4 * (1 + Real.log x)) * (Real.log x) ^ A) * x ^ (1 - η_box / 2)) := by gcongr
          _ ≤ C_dy * (x ^ (η_box / 4) * x ^ (1 - η_box / 2)) := by gcongr
          _ = C_dy * x ^ (1 - η_box / 4) := by rw [← Real.rpow_add hxpos]; congr 2; ring
          _ ≤ C_dy * x ^ (1 - 2 / C_exp) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [η_box] at h2C_le ⊢; linarith only [h2C_le, hε])) hCdy.le
          _ ≤ C_dy * ((smoothSet x y).card : ℝ) := by gcongr
      calc apDiscOn (smoothSet x y) Qlow a + apDiscOn (smoothSet x y) Qhigh a
          ≤ C_sm * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A +
            C_dy * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by exact add_le_add hLow_bd hHigh_bd
        _ = (C_sm + C_dy) * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by ring
        _ ≤ C_bound * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by
            gcongr; exact le_max_left _ _

end MaynardPascadi.Part2Main
end
