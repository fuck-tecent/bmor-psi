import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomReduced

/-!
The constant part of the bump at the second cusp leaves an inverse-residue
sum. We reindex that sum before applying the sharp Ramanujan sum
estimate for reduced residue classes.
-/
noncomputable section
open Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom
namespace CrossRam
open Dwork.Tau.Mean.Geom.ReducedChar
  Dwork.Tau.Mean.Geom.ReducedBound

private theorem repr_inv {q r : ℕ} (h : r.Coprime q) {d : ℕ} (hd : d ∈ units q) :
    (d : ZMod q) * r * ((d*r).gcdA q : ZMod q) = 1 := by
  have he := Nat.gcd_eq_gcd_ab (d*r) q
  rw [((mem_filter.mp hd).2.mul_left h).gcd_eq_one] at he
  have h' := congrArg (fun z : ℤ => (z : ZMod q)) he
  simpa only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using h'.symm

private theorem reindex {q r : ℕ} [NeZero q] (h : r.Coprime q) (φ : ZMod q → ℂ) :
    ∑ d ∈ units q, φ ((d*r).gcdA q) = ∑ d ∈ units q, φ (d : ZMod q) := by
  let j (d : ℕ) := ((d*r).gcdA q : ZMod q).val
  have hval (d : ℕ) : (j d : ZMod q) = ((d*r).gcdA q : ZMod q) := ZMod.natCast_zmod_val _
  have hmul {d : ℕ} (hd : d ∈ units q) : (d : ZMod q) * ((r : ZMod q) * j d) = 1 := by
    rw [hval, ← mul_assoc, repr_inv h hd]
  have hj : (units q).image j ⊆ units q := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), (ZMod.isUnit_iff_coprime _ _).mp ?_⟩
    rw [hval]
    exact isUnit_of_mul_isUnit_right (x := (d : ZMod q) * r) (by rw [repr_inv h hd]; exact isUnit_one)
  have hin : Set.InjOn j ↑(units q) := by
    intro d hd e he heq
    have h1 := hmul hd
    rw [heq] at h1
    have hu : IsUnit ((r : ZMod q) * j e) :=
      isUnit_of_mul_isUnit_right (x := (d : ZMod q)) (by rw [h1]; exact isUnit_one)
    have hv := congrArg ZMod.val (hu.mul_left_inj.mp (h1.trans (hmul he).symm))
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hd).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp he).1)] at hv
  have he := eq_of_subset_of_card_le hj (card_image_of_injOn hin).ge
  conv_rhs => rw [← he, sum_image hin]
  exact sum_congr rfl fun d _ => congrArg φ (hval d).symm

private theorem expo_neg (x : ℝ) : expo (-x) = conj (expo x) := by
  rw [expo, expo, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem pos_est {q r : ℕ} [NeZero q] (hq : 2 ≤ q) (hr : r.Coprime q) (k : ℕ) :
    ‖∑ d ∈ units q, expo (((k : ℝ) / q) * ((d*r).gcdA q : ℝ))‖ ≤ (q.gcd k : ℝ) := by
  let φ (z : ZMod q) := expo (((k : ℝ) / q) * z.val)
  have hp (a : ℤ) : expo (((k : ℝ) / q) * (a : ℝ)) = φ (a : ZMod q) := by
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
      ((a : ZMod q).val : ℤ) a q).mp (by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    have hc : (a : ℝ) - (a : ZMod q).val = (q : ℝ) * m := by exact_mod_cast hm
    have hq' : (0 : ℝ) < q := by positivity
    have he : ((k : ℝ) / q) * a =
        ((k : ℝ) / q) * (a : ZMod q).val + ((k * m : ℤ) : ℝ) := by
      push_cast
      field_simp
      linear_combination k * hc
    rw [he, expo_add, expo_integer, mul_one]
  have es : ∑ d ∈ units q, expo (((k : ℝ) / q) * ((d*r).gcdA q : ℝ)) = cR q k := by
    simp_rw [hp]
    rw [reindex hr, cR, filter_coprime_Icc_eq_range q hq]
    refine sum_congr rfl fun d hd => ?_
    dsimp only [φ]
    rw [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hd).1), E_eq]
    rw [show ((k : ℝ) / q) * d = d * (k : ℝ) / q by ring]
    rfl
  rw [es]
  exact norm_cR_le_gcd q k hq

theorem bound {c : ℤ} (hc : c ≠ 0) {r : ℕ} (hr : r.Coprime c.natAbs) (n : ℤ) :
    ‖∑ d ∈ units c.natAbs, expo (((n : ℝ) / c) * ((d*r).gcdA c.natAbs : ℝ))‖ ≤
      (c.natAbs.gcd n.natAbs : ℝ) := by
  have hq := Int.natAbs_pos.mpr hc
  let : NeZero c.natAbs := ⟨hq.ne'⟩
  by_cases hc1 : c.natAbs = 1
  · rw [hc1, Nat.gcd_one_left]
    have he : units 1 = {0} := by decide
    rw [he, sum_singleton, Nat.cast_one]
    rw [norm_expo]
  have h := pos_est (by omega : 2 ≤ c.natAbs) hr n.natAbs
  have he : (n.natAbs : ℝ) / c.natAbs = |(n : ℝ) / c| := by
    rw [abs_div]
    rw [← Int.cast_natCast, ← Int.cast_natCast (R := ℝ) c.natAbs, Int.natCast_natAbs,
      Int.natCast_natAbs, Int.cast_abs, Int.cast_abs]
  rw [he] at h
  rcases le_total 0 ((n : ℝ) / c) with ht | ht
  · rwa [abs_of_nonneg ht] at h
  · simp_rw [abs_of_nonpos ht, neg_mul, expo_neg, ← map_sum, RCLike.norm_conj] at h
    exact h

theorem trig_sum {c : ℤ} (hc : c ≠ 0) {r : ℕ} (hr : r.Coprime c.natAbs)
    (s : Finset ℤ) (b : ℤ → ℂ) (C u u' : ℝ) :
    ‖∑ d ∈ units c.natAbs, trig s b (crossX r C c d u u')‖ ≤
      ∑ n ∈ s, ‖b n‖ * (c.natAbs.gcd n.natAbs : ℝ) := by
  unfold trig
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  let w := expo (-(n : ℝ) * (C*u'/((c : ℝ)*r*u)))
  have hw : ‖w‖ = 1 := norm_expo _
  have he (d : ℕ) : expo (-(n : ℝ) * crossX r C c d u u') =
      w * expo (((n : ℝ) / c) * ((d*r).gcdA c.natAbs : ℝ)) := by
    dsimp only [w, crossX]
    rw [← expo_add]
    congr 1
    ring
  simp_rw [he]
  rw [← mul_sum, ← mul_sum, norm_mul, norm_mul, hw, one_mul]
  exact mul_le_mul_of_nonneg_left (bound hc hr n) (norm_nonneg _)

/-- Harmonic estimate by grouping the positive moduli according to their gcd.
This is the same grouping as the sum over frequencies in TauCoef. -/
private theorem positive_sum (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (∑ t ∈ Icc 1 N, (t.gcd m : ℝ) / t) ≤
      (m.divisors.card : ℝ) * (1 + Real.log N) := by
  have hmem (t : ℕ) (_ht : t ∈ Icc 1 N) : t.gcd m ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm⟩
  rw [← sum_fiberwise_of_maps_to hmem]
  calc
    _ ≤ ∑ _ ∈ m.divisors, (1 + Real.log N) := by
      refine sum_le_sum fun d hd => ?_
      let B := (Icc 1 N).filter (fun t => t.gcd m = d)
      let w (t : ℕ) := t / d
      have he (t : ℕ) (ht : t ∈ B) : w t * d = t := by
        apply Nat.div_mul_cancel
        rw [← (mem_filter.mp ht).2]
        exact Nat.gcd_dvd_left _ _
      have hsub : B.image w ⊆ Icc 1 N := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
        obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
        exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (by rw [he t ht]; exact hl),
          (Nat.div_le_self _ _).trans hu⟩
      have hinj : Set.InjOn w (↑B : Set ℕ) := by
        intro t ht s hs hts
        rw [← he t ht, ← he s hs, hts]
      calc
        _ = ∑ i ∈ B.image w, (i : ℝ)⁻¹ := by
          rw [sum_image hinj]
          refine sum_congr rfl fun t ht => ?_
          have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
          conv_lhs => rw [(mem_filter.mp ht).2, ← he t ht, Nat.cast_mul, div_mul_eq_div_div_swap,
            div_self hd0.ne', one_div]
        _ ≤ ∑ i ∈ Icc 1 N, (i : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log N := by
          have h := harmonic_le_one_add_log N
          rw [harmonic_eq_sum_Icc] at h
          push_cast at h
          exact h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem two_sided_sum {m : ℕ} (hm : m ≠ 0) (r : ℕ) (C : ℝ) :
    (∑ c ∈ crossMods r C, (c.natAbs.gcd m : ℝ) / |(c : ℝ)|) ≤
      2 * ((m.divisors.card : ℝ) * (1 + Real.log ⌊200000*C⌋₊)) := by
  let N := ⌊200000*C⌋₊
  have hm' (c : ℤ) (hc : c ∈ crossMods r C) : c.natAbs ∈ Icc 1 N := by
    obtain ⟨h1, hn, _⟩ := mem_filter.mp hc
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp h1
    exact mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn, by dsimp [N]; omega⟩
  rw [← sum_fiberwise_of_maps_to hm']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (positive_sum N hm) (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  let S := (crossMods r C).filter (fun c => c.natAbs = t)
  have hsub : S ⊆ {(t : ℤ), -(t : ℤ)} := by
    intro c hc
    simpa only [mem_insert, mem_singleton] using Int.natAbs_eq_iff.mp (mem_filter.mp hc).2
  have hcard : S.card ≤ 2 :=
    (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  calc
    _ = ∑ _ ∈ S, (t.gcd m : ℝ) / t := by
      refine sum_congr rfl fun c hc => ?_
      have he := (mem_filter.mp hc).2
      rw [he, ← Int.cast_abs, ← Int.natCast_natAbs, he, Int.cast_natCast]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem sum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (r : ℕ) {C : ℝ}, 1 ≤ C → ∀ n : ℤ, n ≠ 0 →
      (∑ c ∈ crossMods r C, (c.natAbs.gcd n.natAbs : ℝ) / |(c : ℝ)|) ≤
        D * C ^ ε * |(n : ℝ)| ^ ε := by
  obtain ⟨A, hA, hd⟩ := InverseCompletion.farey_divisors_card_le_rpow ε hε
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨2 * A * (1 + ε⁻¹ * (200000 : ℝ) ^ ε), by positivity, ?_⟩
  intro r C hC n hn
  let N := ⌊200000*C⌋₊
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hn' := Int.natAbs_pos.mpr hn
  have hd' := hd n.natAbs hn'
  rw [← Int.cast_natCast (R := ℝ) n.natAbs, Int.natCast_natAbs, Int.cast_abs] at hd'
  have hN : (1 : ℝ) ≤ N := by
    have h : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast h
  have hlog : 1 + Real.log N ≤ (1 + ε⁻¹ * (200000 : ℝ) ^ ε) * C ^ ε := by
    have hl := (Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) N) hε).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.floor_le (by positivity : 0 ≤ 200000*C)) hε.le) hε.le)
    rw [Real.mul_rpow (by norm_num) hC'.le] at hl
    exact (add_le_add (Real.one_le_rpow hC hε.le) hl).trans_eq (by ring)
  refine (two_sided_sum hn'.ne' r C).trans ?_
  calc
    _ ≤ 2 * ((A * |(n : ℝ)| ^ ε) * ((1 + ε⁻¹ * (200000 : ℝ) ^ ε) * C ^ ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd' hlog
        (add_nonneg zero_le_one (Real.log_nonneg hN)) (by positivity)) (by norm_num)
    _ = _ := by ring

end CrossRam
end Dwork.Tau.Mean.Geom
