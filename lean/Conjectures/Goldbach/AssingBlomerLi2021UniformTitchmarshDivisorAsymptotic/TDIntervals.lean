import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.TDSums

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

def allPart (b : Bool) (T m : ℕ) : ℝ :=
  2 * ∑ q ∈ Icc 1 T.sqrt, prog m q (lo b m q) (hi b T m q)

private theorem paired {d q : ℕ} (hq : q ∈ d.divisors) :
    (d / q)^2 ≤ d ↔ d ≤ q^2 := by
  have hp := Nat.pos_of_mem_divisors hq
  have hmul := Nat.div_mul_cancel (Nat.mem_divisors.mp hq).1
  have hpos : 0 < d / q := Nat.pos_of_ne_zero fun he => by
    rw [he, zero_mul] at hmul
    exact (Nat.mem_divisors.mp hq).2 hmul.symm
  calc
    (d / q)^2 ≤ d ↔ d / q * (d / q) ≤ d / q * q := by rw [hmul, sq]
    _ ↔ d / q ≤ q := Nat.mul_le_mul_left_iff hpos
    _ ↔ d / q * q ≤ q * q := (Nat.mul_le_mul_right_iff hp).symm
    _ ↔ d ≤ q^2 := by rw [hmul, sq]

private theorem small_exact {d T : ℕ} (hd : 0 < d) (hT : d ≤ T) (a : ℝ) :
    2 * (∑ q ∈ Icc 1 T.sqrt, if q ∣ d ∧ q^2 ≤ d then a else 0) =
      a * (d.divisors.card : ℝ) + ∑ q ∈ Icc 1 T.sqrt, if q^2 = d then a else 0 := by
  have hs : (Icc 1 T.sqrt).filter (fun q => q ∣ d ∧ q^2 ≤ d) =
      d.divisors.filter (fun q => q^2 ≤ d) := by
    ext q
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2.1, hd.ne'⟩, h.2.2⟩, fun h =>
      ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h.1),
        Nat.le_sqrt'.mpr (h.2.trans hT)⟩, h.1.1, h.2⟩⟩
  have he : (Icc 1 T.sqrt).filter (fun q => q^2 = d) =
      d.divisors.filter (fun q => q^2 = d) := by
    ext q
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨Nat.mem_divisors.mpr ⟨dvd_pow_self q (by decide), hd.ne'⟩, rfl⟩
    · rintro ⟨hq, he⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hq, Nat.le_sqrt'.mpr (he.le.trans hT)⟩, he⟩
  rw [← sum_filter, hs, ← sum_filter, he, sum_filter, sum_filter, two_mul]
  calc
    _ = ∑ q ∈ d.divisors, (a + if q^2 = d then a else 0) := by
      conv_lhs => rhs; rw [← Nat.sum_div_divisors]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q hq => ?_
      simp only [paired hq]
      rcases lt_trichotomy (q^2) d with h|h|h
      · simp [h.le, h.not_ge, h.ne]
      · simp [h]
      · simp [h.le, h.not_ge, h.ne']
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm a]

private def domain (b : Bool) (T m : ℕ) : Finset ℕ :=
  if b then Icc 1 (m - 1) else Ioc m (m + T)

private def offset (b : Bool) (m n : ℕ) : ℕ :=
  if b then m - n else n - m

private theorem bounds {b : Bool} {T m n : ℕ} (hv : Valid b T m)
    (hn : n ∈ domain b T m) :
    0 < offset b m n ∧ offset b m n ≤ T ∧ 0 < n ∧ n ≤ 2*T := by
  obtain ⟨_, h, _⟩ := hv
  cases b <;> simp [domain, offset] at hn ⊢ <;> omega

private theorem prog_eq (b : Bool) (T m q : ℕ) (hq : 1 ≤ q) :
    prog m q (lo b m q) (hi b T m q) = ∑ n ∈ domain b T m,
      if q ∣ offset b m n ∧ q^2 ≤ offset b m n then ArithmeticFunction.vonMangoldt n else 0 := by
  rw [← sum_filter, prog]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  have hq2 : 0 < q^2 := by positivity
  cases b
  · simp only [lo, hi, domain, offset, Bool.false_eq_true, ite_false, mem_filter, mem_Ioc]
    by_cases hm : m ≤ n
    · rw [← Int.natCast_sub hm, Int.natCast_dvd_natCast]
      omega
    · omega
  · simp only [lo, hi, domain, offset, ite_true, mem_filter, mem_Ioc, mem_Icc]
    by_cases hn : n ≤ m
    · rw [← Int.dvd_neg, neg_sub, ← Int.natCast_sub hn, Int.natCast_dvd_natCast]
      omega
    · omega

private def diag (b : Bool) (T m q : ℕ) : ℝ :=
  ∑ n ∈ domain b T m, if q^2 = offset b m n then ArithmeticFunction.vonMangoldt n else 0

private theorem diag_bounds {b : Bool} {T m : ℕ} (hv : Valid b T m) (q : ℕ) :
    0 ≤ diag b T m q ∧ diag b T m q ≤ Real.log ((2 : ℝ)*T) := by
  let S := (domain b T m).filter (fun n => q^2 = offset b m n)
  have hcard : S.card ≤ 1 := by
    rw [card_le_one]
    intro n hn n' hn'
    cases b <;> simp [S, domain, offset] at hn hn' <;> omega
  have hlog : 0 ≤ Real.log ((2 : ℝ)*T) := by
    have h : 1 ≤ T := hv.1.trans hv.2.1
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ 2*T by omega)
  rw [diag, ← sum_filter]
  refine ⟨sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  refine (sum_le_card_nsmul S _ (Real.log ((2 : ℝ)*T)) ?_).trans ?_
  · intro n hn
    obtain ⟨_, _, hnpos, hnub⟩ := bounds hv (mem_filter.mp hn).1
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hnub))
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hlog (by exact_mod_cast hcard)

private theorem hyp_eq (b : Bool) (T m : ℕ) (hv : Valid b T m) :
    allPart b T m = target b T m + ∑ q ∈ Icc 1 T.sqrt, diag b T m q := by
  have ht : target b T m = ∑ n ∈ domain b T m,
      ArithmeticFunction.vonMangoldt n * ((offset b m n).divisors.card : ℝ) := by
    cases b <;> rfl
  unfold allPart
  rw [ht]
  have hp := sum_congr (s₁ := Icc 1 T.sqrt) rfl
    (fun q hq => prog_eq b T m q (mem_Icc.mp hq).1)
  rw [hp, sum_comm, mul_sum]
  unfold diag
  rw [sum_comm (s := Icc 1 T.sqrt), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  exact small_exact (bounds hv hn).1 (bounds hv hn).2.1 _

theorem hyp (b : Bool) (T m : ℕ) (hv : Valid b T m) :
    |target b T m - allPart b T m| ≤ (T.sqrt : ℝ) * Real.log ((2 : ℝ)*T) := by
  rw [hyp_eq b T m hv, sub_add_cancel_left, abs_neg,
    abs_of_nonneg (sum_nonneg fun q _ => (diag_bounds hv q).1)]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using
    sum_le_card_nsmul (Icc 1 T.sqrt) (diag b T m) (Real.log ((2 : ℝ)*T))
      (fun q _ => (diag_bounds hv q).2)

end TDiv
end
end

section
/-! Removing progressions with a non-unit residue. Each such progression
contributes at most four times the square of a logarithm.

The prime-power argument follows TDAP.Mesh.nonunit_mass from MeshEdge, adapted
from OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le in
Conjectures.Goldbach.ArcMajorFloor (OpenAI, openai/math,
revision f5702854040e97fa7675c21ba37a9608f5f92dd3, Apache 2.0). -/

open Finset Filter ArithmeticFunction
open scoped Classical
namespace TDiv

private theorem nonunit_congr {n q m : ℕ} (hq : ¬ q.Coprime m)
    (hn : (q:ℤ) ∣ (n:ℤ) - (m:ℤ)) : ¬ n.Coprime m := by
  intro hc
  have hd := Nat.gcd_dvd_right q m
  have h₁ : (q.gcd m : ℤ) ∣ (n:ℤ) - (m:ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) hn
  have h₂ : q.gcd m ∣ n := Int.natCast_dvd_natCast.mp (by
    simpa only [sub_add_cancel] using dvd_add h₁ (Int.natCast_dvd_natCast.mpr hd))
  have h₃ := Nat.dvd_gcd h₂ hd
  rw [hc.gcd_eq_one] at h₃
  exact hq (Nat.dvd_one.mp h₃)

private theorem bad_prog {T m q l u : ℕ} (hm : 1 ≤ m) (hmT : m ≤ T)
    (hu : u ≤ T^2) (hq : ¬ q.Coprime m) :
    prog m q l u ≤ 4 * Real.log T ^ 2 := by
  let S := (Ioc l u).filter (fun n : ℕ => (q:ℤ) ∣ (n:ℤ) - (m:ℤ))
  let r := Nat.log 2 (T^2)
  have hsub : S.filter (fun n => vonMangoldt n ≠ 0) ⊆ (m^r).divisors := by
    intro n hn
    obtain ⟨h, hΛ⟩ := mem_filter.mp hn
    obtain ⟨hu', hn'⟩ := mem_filter.mp h
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hd : p ∣ m := by
      by_contra h'
      exact nonunit_congr hq hn' ((hp.coprime_iff_not_dvd.mpr h').pow_left k)
    have hk : k ≤ r := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hp.two_le k).trans ((mem_Ioc.mp hu').2.trans hu))
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow m hk), pow_ne_zero _ (by omega)⟩
  have hr : (r : ℝ) ≤ 4 * Real.log T := by
    have ht : 0 < T := hm.trans hmT
    have h₂ : (2:ℝ)^r ≤ (T:ℝ)^2 := by
      exact_mod_cast Nat.pow_log_le_self 2 (show T^2 ≠ 0 by positivity)
    have h := Real.log_le_log (by positivity) h₂
    rw [Real.log_pow, Real.log_pow] at h
    have h₃ : (1:ℝ) / 2 ≤ Real.log 2 := by
      have h₄ := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      norm_num at h₄
      linarith
    push_cast at h
    linarith only [h, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg r)]
  have hl := Real.log_le_log (by positivity : (0:ℝ) < m) (Nat.cast_le.mpr hmT)
  calc
    _ = ∑ n ∈ S.filter (fun n => vonMangoldt n ≠ 0), vonMangoldt n :=
      (sum_filter_ne_zero _).symm
    _ ≤ ∑ n ∈ (m^r).divisors, vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = (r:ℝ) * Real.log m := by rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
    _ ≤ 4 * Real.log T * Real.log T :=
      mul_le_mul hr hl (Real.log_natCast_nonneg m) ((Nat.cast_nonneg _).trans hr)
    _ = _ := by ring

private theorem bad_total {b : Bool} {T m : ℕ} (hT : 2 ≤ T) (hv : Valid b T m) :
    |(2 * ∑ q ∈ Icc 1 T.sqrt, prog m q (lo b m q) (hi b T m q)) - exactPart b T m|
      ≤ 8 * (Real.sqrt T * Real.log T ^ 2) := by
  let F := fun q => prog m q (lo b m q) (hi b T m q)
  let S := (Icc 1 T.sqrt).filter (fun q => ¬ q.Coprime m)
  have hF (q : ℕ) : 0 ≤ F q := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hS : (S.card : ℝ) ≤ Real.sqrt T := by
    have hn : S.card ≤ T.sqrt := by
      apply (card_le_card (show S ⊆ Icc 1 T.sqrt from filter_subset _ _)).trans
      rw [Nat.card_Icc]
      omega
    apply (Nat.cast_le.mpr hn).trans
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast T.sqrt_le
  have hb (q : ℕ) (hq : q ∈ S) : F q ≤ 4 * Real.log T ^ 2 := by
    refine bad_prog hv.1 hv.2.1 ?_ (mem_filter.mp hq).2
    have hm := hv.2.1
    have hl : 2 * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hT
    unfold hi
    split <;> omega
  have he : (2 * ∑ q ∈ Icc 1 T.sqrt, F q) - exactPart b T m = 2 * ∑ q ∈ S, F q := by
    have hs : (∑ q ∈ qs T m, F q) + ∑ q ∈ S, F q = ∑ q ∈ Icc 1 T.sqrt, F q :=
      sum_filter_add_sum_filter_not (Icc 1 T.sqrt) (fun q : ℕ => q.Coprime m) F
    change (2 * ∑ q ∈ Icc 1 T.sqrt, F q) - 2 * (∑ q ∈ qs T m, F q) = _
    rw [← hs]
    ring
  rw [he, abs_of_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun q _ => hF q))]
  calc
    _ ≤ 2 * ∑ _q ∈ S, 4 * Real.log T ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by norm_num)
    _ = 2 * (S.card * (4 * Real.log T ^ 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (Real.sqrt T * (4 * Real.log T ^ 2)) := by gcongr
    _ = _ := by ring

theorem nonunit : Tiny (fun b T m =>
    (2 * ∑ q ∈ Icc 1 T.sqrt, prog m q (lo b m q) (hi b T m q)) - exactPart b T m) := by
  intro A _
  refine ⟨8, by norm_num, ?_⟩
  have ho := (isLittleO_log_rpow_rpow_atTop (A + (2:ℕ))
    (by norm_num : (0:ℝ) < 1 / 2)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, ho.bound (by norm_num : (0:ℝ) < 1)] with T hT h
  intro b m hv
  apply (bad_total hT hv).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ht : (1:ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hl := Real.log_pos ht
  have hh : Real.log T ^ A * Real.log T ^ 2 ≤ Real.sqrt T := by
    rw [← Real.rpow_add_natCast hl.ne', Real.sqrt_eq_rpow]
    simp only [Function.comp_apply, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
    exact (le_abs_self _).trans h
  rw [cost, le_div_iff₀ (by positivity), mul_assoc, mul_comm (Real.log T ^ 2)]
  exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

end TDiv
end

section
/-! A level set of the nondecreasing map q ↦ q² / w is an interval.
Freezing the endpoints at its first element gives a single rectangular sum. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem band_interval {T w i u v : ℕ} (hu : u ∈ band T w i) (hv : v ∈ band T w i)
    (he : ∀ q ∈ band T w i, u ≤ q ∧ q ≤ v) : band T w i = Icc u v := by
  obtain ⟨h₁,hu'⟩ := mem_filter.mp hu
  obtain ⟨h₂,hv'⟩ := mem_filter.mp hv
  ext q
  constructor
  · exact fun hq => mem_Icc.mpr (he q hq)
  intro hq
  obtain ⟨hl,hr⟩ := mem_Icc.mp hq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h₁).1.trans hl,
    hr.trans (mem_Icc.mp h₂).2⟩, ?_⟩
  exact le_antisymm ((Nat.div_le_div_right (Nat.pow_le_pow_left hr 2)).trans_eq hv')
    (hu'.symm.trans_le (Nat.div_le_div_right (Nat.pow_le_pow_left hl 2)))

private theorem frozen_band {b : Bool} {T m w : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hr : Rect T m (topN b T m) B) (i : ℕ) :
    |∑ q ∈ qs T m with q^2 / w = i, frozen b T m w q| ≤ B := by
  have hs : (qs T m).filter (fun q => q^2 / w = i) =
      (band T w i).filter (fun q => q.Coprime m) := by
    ext q
    simp only [qs, band, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [hs]
  rcases (band T w i).eq_empty_or_nonempty with he|he
  · simpa [he] using hB
  let u := (band T w i).min' he
  let v := (band T w i).max' he
  have hu : u ∈ band T w i := min'_mem _ he
  have hv : v ∈ band T w i := max'_mem _ he
  have hu' := mem_Icc.mp (mem_filter.mp hu).1
  have hv' := mem_Icc.mp (mem_filter.mp hv).1
  have heq : band T w i = Icc u v :=
    band_interval hu hv fun q hq => ⟨min'_le _ q hq, le_max' _ q hq⟩
  have href : refq T w i = u := by rw [refq, dite_eq_left he]
  have hend : lo b m u ≤ hi b T m u ∧ hi b T m u ≤ topN b T m := by
    have hsq := Nat.le_sqrt'.mp hu'.2
    cases b <;> simp only [lo, hi, topN, Bool.false_eq_true, ite_true, ite_false] <;> omega
  calc
    _ = |∑ q ∈ (band T w i).filter (fun q => q.Coprime m),
        delta m q (lo b m u) (hi b T m u)| := by
      congr 1
      refine sum_congr rfl fun q hq => ?_
      rw [frozen, (mem_filter.mp (mem_filter.mp hq).1).2, href]
    _ ≤ _ := by
      rw [heq]
      exact hr u v _ _ hu'.1 (min'_le_max' _ he) hv'.2 hend.1 hend.2

theorem band_sum : BandSum := by
  intro b T m w B _ _ hB hr
  have hm : ∀ q ∈ qs T m, q^2 / w ∈ cells T w := by
    intro q hq
    have ht := (mem_Icc.mp (mem_filter.mp hq).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sqrt'.mp ht)))
  rw [← sum_fiberwise_of_maps_to (g := fun q => q^2 / w) hm]
  calc
    _ ≤ ∑ i ∈ cells T w, |∑ q ∈ qs T m with q^2 / w = i, frozen b T m w q| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ cells T w, B := sum_le_sum fun i _ => frozen_band hB hr i
    _ = _ := by rw [sum_const, nsmul_eq_mul, cells, card_range, Nat.cast_add, Nat.cast_one]

end TDiv
end
end

section
/-! Pointwise cost of replacing a square by the least square in its cell. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem delta_split (m q : ℕ) {l s u : ℕ} (hl : l ≤ s) (hu : s ≤ u) :
    delta m q l u = delta m q l s + delta m q s u := by
  have hd : Disjoint (Ioc l s) (Ioc s u) := by
    apply disjoint_left.mpr
    intro n hn hn'
    exact ((mem_Ioc.mp hn').1).not_ge (mem_Ioc.mp hn).2
  unfold delta prog mass
  simp only [sum_filter, ← Ioc_union_Ioc_eq_Ioc hl hu, sum_union hd]
  ring

private theorem progress_count (l u m q w : ℕ) (hw : u - l ≤ w) :
    ((Ioc l u).filter (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - (m : ℤ))).card ≤ w / q + 1 := by
  rw [← card_range (w / q + 1)]
  apply card_le_card_of_injOn (fun n => (n-l)/q)
  · intro n hn
    have h := (mem_Ioc.mp (mem_filter.mp hn).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      ((Nat.sub_le_sub_right h l).trans hw)))
  · intro a ha b hb he
    obtain ⟨ha,hda⟩ := mem_filter.mp ha
    obtain ⟨hb,hdb⟩ := mem_filter.mp hb
    have hla := (mem_Ioc.mp ha).1
    have hlb := (mem_Ioc.mp hb).1
    have hab : a ≡ b [MOD q] := (Nat.modEq_iff_dvd.mpr hda).symm.trans
      (Nat.modEq_iff_dvd.mpr hdb)
    have hm : (a-l) % q = (b-l) % q := Nat.ModEq.sub_right hla.le hlb.le hab
    change (a-l)/q = (b-l)/q at he
    have he' := Nat.mod_add_div (a-l) q
    rw [hm,he,Nat.mod_add_div] at he'
    omega

private theorem weights_le {T l u : ℕ} (hu : u ≤ 2*T) {S : Finset ℕ}
    (hs : S ⊆ Ioc l u) :
    0 ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ∧
    (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤
      (S.card : ℝ) * Real.log (2 * (T : ℝ)) := by
  refine ⟨sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
  calc
    _ ≤ ∑ _n ∈ S, Real.log (2 * (T:ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hs hn)
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h₁))
          (by exact_mod_cast h₂.trans hu))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem delta_short {T q l u w : ℕ} (m : ℕ) (hT : 1 ≤ T) (hq : 1 ≤ q)
    (hu : u ≤ 2*T) (hw : u-l ≤ w) :
    |delta m q l u| ≤
      (1 + 2 * (w : ℝ) / (Nat.totient q : ℝ)) * Real.log (2 * (T : ℝ)) := by
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hlog : 0 ≤ Real.log (2 * (T:ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*T by omega))
  have hp : 0 ≤ prog m q l u ∧ prog m q l u ≤
      (1 + (w : ℝ) / q.totient) * Real.log (2 * (T : ℝ)) := by
    unfold prog
    have hc : (((Ioc l u).filter (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - (m : ℤ))).card : ℝ)
        ≤ 1 + (w : ℝ) / q.totient := by
      refine (Nat.cast_le.mpr (progress_count l u m q w hw)).trans ?_
      rw [Nat.cast_add,Nat.cast_one,add_comm]
      exact add_le_add le_rfl (Nat.cast_div_le.trans
        (div_le_div_of_nonneg_left (by positivity) hφ (Nat.cast_le.mpr (Nat.totient_le q))))
    obtain ⟨h₁,h₂⟩ := weights_le hu (filter_subset
      (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - (m : ℤ)) (Ioc l u))
    exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right hc hlog)⟩
  have hm : 0 ≤ mass q l u ∧ mass q l u ≤ (w:ℝ) * Real.log (2 * (T : ℝ)) := by
    have hs := filter_subset (fun n => n.Coprime q) (Ioc l u)
    obtain ⟨h₁,h₂⟩ := weights_le hu hs
    have hc := card_le_card hs
    rw [Nat.card_Ioc] at hc
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans hw)) hlog)⟩
  unfold delta
  calc
    _ ≤ |prog m q l u| + |1 / (q.totient:ℝ) * mass q l u| := abs_sub _ _
    _ = prog m q l u + 1 / (q.totient:ℝ) * mass q l u := by
      rw [abs_of_nonneg hp.1,abs_of_nonneg (mul_nonneg (by positivity) hm.1)]
    _ ≤ (1 + (w:ℝ) / q.totient) * Real.log (2 * (T:ℝ)) +
        1 / (q.totient:ℝ) * ((w:ℝ) * Real.log (2 * (T:ℝ))) :=
      (add_le_add hp.2 (mul_le_mul_of_nonneg_left hm.2 (by positivity)))
    _ = _ := by ring

private theorem ref_square {T m w q : ℕ} (hw : 0 < w) (hq : q ∈ qs T m) :
    let r := refq T w (q^2 / w)
    r^2 ≤ q^2 ∧ q^2 < r^2 + w := by
  let S := band T w (q^2 / w)
  have hmem : q ∈ S := mem_filter.mpr ⟨(mem_filter.mp hq).1,rfl⟩
  have hne : S.Nonempty := ⟨q,hmem⟩
  let r := refq T w (q^2 / w)
  have he : r = S.min' hne := dite_eq_left hne
  have hle : r ≤ q := he.trans_le (S.min'_le _ hmem)
  have hr : r ∈ S := he.symm ▸ S.min'_mem hne
  have hg : r^2 / w = q^2 / w := (mem_filter.mp hr).2
  refine ⟨Nat.pow_le_pow_left hle 2,?_⟩
  change q^2 < r^2 + w
  have hs := Nat.lt_mul_div_succ (q^2) hw
  rw [← hg,mul_add,mul_one,mul_comm w (r^2 / w)] at hs
  exact hs.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self (r^2) w) _)

theorem point_error : PointError := by
  intro b T m w q hv hw hq
  let r := refq T w (q^2 / w)
  have hT := hv.1.trans hv.2.1
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hs : q^2 ≤ T := by rw [sq]; exact Nat.le_sqrt.mp hq₂
  have hsq : r^2 ≤ q^2 ∧ q^2 < r^2 + w := ref_square hw hq
  have hm := hv.2.1
  change |delta m q (lo b m q) (hi b T m q) - delta m q (lo b m r) (hi b T m r)| ≤ _
  cases b with
  | false =>
    simp only [lo,hi,Bool.false_eq_true,ite_false]
    have he := delta_split m q (show m + r^2 - 1 ≤ m + q^2 - 1 by omega)
      (show m + q^2 - 1 ≤ m + T by omega)
    rw [he,show delta m q (m + q^2 - 1) (m + T) -
        (delta m q (m + r^2 - 1) (m + q^2 - 1) + delta m q (m + q^2 - 1) (m + T)) =
        -delta m q (m + r^2 - 1) (m + q^2 - 1) by ring, abs_neg]
    exact delta_short m hT hq₁ (by omega) (by omega)
  | true =>
    simp only [lo,hi,ite_true]
    have he := delta_split m q (Nat.zero_le (m - q^2))
      (show m - q^2 ≤ m - r^2 by omega)
    rw [he,sub_add_cancel_left,abs_neg]
    have hmt := hv.2.2 rfl
    exact delta_short m hT hq₁ (by omega) (by omega)

end TDiv
end
end

section
/-! Choosing the mesh width and summing the two error bounds. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem log_power_small (b : ℝ) :
    ∀ᶠ T : ℕ in atTop, (Real.log T) ^ b ≤ Real.sqrt T := by
  have h := (isLittleO_log_rpow_rpow_atTop b (by norm_num : (0:ℝ) < 1 / 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound zero_lt_one] with T hT
  simp only [Function.comp_apply, Real.norm_eq_abs, one_mul, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hT
  exact (le_abs_self _).trans hT

private theorem round_width (T : ℕ) (p : ℝ) (hp : 1 ≤ p) (hs : p ≤ Real.sqrt T) :
    let w := ⌈(T : ℝ) / p⌉₊
    0 < w ∧ ((T / w : ℕ) : ℝ) + 1 ≤ 2 * p ∧
      (T.sqrt : ℝ) ≤ (T:ℝ) / p ∧ (w:ℝ) ≤ 2 * ((T:ℝ) / p) := by
  let w := ⌈(T : ℝ) / p⌉₊
  have hp₀ := zero_lt_one.trans_le hp
  have hsq : Real.sqrt T ≤ (T:ℝ) / p := by
    apply (le_div_iff₀ hp₀).mpr
    exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have hlarge := (hp.trans hs).trans hsq
  have hw : 0 < w := Nat.ceil_pos.mpr (zero_lt_one.trans_le hlarge)
  have hdiv : ((T / w : ℕ) : ℝ) ≤ p := by
    refine Nat.cast_div_le.trans ((div_le_iff₀ (by positivity : (0:ℝ) < w)).mpr ?_)
    rw [mul_comm]
    exact (div_le_iff₀ hp₀).mp (Nat.le_ceil _)
  have hceil : (w:ℝ) < (T:ℝ) / p + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨hw, by change ((T / w : ℕ) : ℝ) + 1 ≤ _; linarith, ?_, ?_⟩
  · refine le_trans ?_ hsq
    rw [← Real.sqrt_sq (Nat.cast_nonneg T.sqrt)]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le T)
  · change (w:ℝ) ≤ _
    linarith

private theorem pay_cost {T : ℕ} {A C : ℝ} (ht : 2 ≤ T) (hA : 0 < A)
    (hC : 0 < C) (hl : 1 ≤ Real.log T) (hs : (Real.log T) ^ (A + 5) ≤ Real.sqrt T) :
    ∃ w : ℕ, 0 < w ∧
      2 * ((((T / w : ℕ) : ℝ) + 1) * (C * cost T (2 * A + 6)) +
        ((T.sqrt : ℝ) + 2 * (w : ℝ) * (Real.log T)^3) * Real.log (2 * (T : ℝ))) ≤
          2 * (2 * C + 10) * cost T A := by
  let l := Real.log T
  let p := l ^ (A + 5)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hp : 1 ≤ p := Real.one_le_rpow hl (by positivity)
  have hp₀ := zero_lt_one.trans_le hp
  let w := ⌈(T:ℝ) / p⌉₊
  obtain ⟨hw, hn, hnq, hw'⟩ := round_width T p hp hs
  refine ⟨w, hw, ?_⟩
  have hpower : p * l ^ A ≤ l ^ (2 * A + 6) := by
    dsimp only [p]
    rw [← Real.rpow_add hl₀]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have h₁ : (((T / w : ℕ) : ℝ) + 1) * (C * cost T (2 * A + 6)) ≤
      2 * C * cost T A := by
    change _ * (C * ((T:ℝ) / l ^ (2*A+6))) ≤ 2*C*((T:ℝ)/l^A)
    calc
      _ ≤ 2 * p * (C * ((T:ℝ) / (p * l ^ A))) :=
        mul_le_mul hn (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hpower) hC.le)
          (by positivity) (by positivity)
      _ = _ := by field_simp
  have hcast : (2:ℝ) ≤ T := by exact_mod_cast ht
  have hlog : Real.log (2 * (T:ℝ)) ≤ 2 * l := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    dsimp only [l]
    linarith [Real.log_le_log (by norm_num) hcast]
  have hsum : (T.sqrt:ℝ) + 2 * (w:ℝ) * l^3 ≤ 5 * ((T:ℝ) / p) * l^3 := by
    have hs' := le_mul_of_one_le_right (by positivity : 0 ≤ (T:ℝ) / p)
      (one_le_pow₀ hl (n := 3))
    have hw'' := mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ l^3)
    change (w:ℝ) * l^3 ≤ _ at hw''
    change (T:ℝ) / p ≤ (T:ℝ) / p * l^3 at hs'
    linarith only [hs', hnq, hw'']
  have h₄ : l^4 * l^A ≤ p := by
    rw [mul_comm]
    have ha : l ^ A * l ^ 4 = l ^ (A + 4) := by
      simpa using (Real.rpow_add_natCast hl₀.ne' A 4).symm
    rw [ha]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h₂ : ((T.sqrt : ℝ) + 2 * (w : ℝ) * (Real.log T)^3) * Real.log (2 * (T : ℝ)) ≤
      10 * cost T A := by
    calc
      _ ≤ 5 * ((T:ℝ) / p) * l^3 * (2 * l) := mul_le_mul hsum hlog
        (Real.log_nonneg (by linarith)) (by positivity)
      _ = 10 * (((T:ℝ) * l^4) / p) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (div_le_div_iff₀ hp₀ (by positivity : 0 < l ^ A)).mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [mul_assoc (2:ℝ) (2*C+10), add_mul (2*C) 10 (cost T A)]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)

theorem pay : Pay := by
  intro A hA
  refine ⟨2*A+6, by positivity, ?_⟩
  intro C hC
  refine ⟨2*(2*C+10), by positivity, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 1),
    log_power_small (A + 5)] with T ht hl hs
  exact pay_cost ht hA hC hl hs

end TDiv
end
end

section
/-! The total discrepancy is the sum over frozen bands plus the errors
from moving each endpoint to a common endpoint of its band. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem moving_error (hp : PointError) {b : Bool} {T m w : ℕ}
    (hv : Valid b T m) (hw : 0 < w)
    (hin : (∑ q ∈ Icc 1 T, 1 / (Nat.totient q : ℝ)) ≤ (Real.log T)^3) :
    |∑ q ∈ qs T m, (delta m q (lo b m q) (TDiv.hi b T m q) - frozen b T m w q)| ≤
      ((T.sqrt : ℝ) + 2 * (w : ℝ) * (Real.log T)^3) * Real.log (2 * (T : ℝ)) := by
  have hT : (1:ℝ) ≤ T := by exact_mod_cast hv.1.trans hv.2.1
  have hl : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
  have hq : qs T m ⊆ Icc 1 T := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨h₁, h₂.trans (Nat.sqrt_le_self _)⟩
  have hcard : ((qs T m).card : ℝ) ≤ T.sqrt := by
    apply Nat.cast_le.mpr
    apply le_trans (card_filter_le _ _)
    simp [Nat.card_Icc]
  have hinv : (∑ q ∈ qs T m, 1 / (Nat.totient q : ℝ)) ≤ (Real.log T)^3 :=
    (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => by positivity)).trans hin
  calc
    _ ≤ ∑ q ∈ qs T m,
        (1 + 2 * (w : ℝ) / (Nat.totient q : ℝ)) * Real.log (2 * (T : ℝ)) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q h => hp b T m w q hv hw h)
    _ = (((qs T m).card : ℝ) + 2 * (w : ℝ) *
        (∑ q ∈ qs T m, 1 / (Nat.totient q : ℝ))) * Real.log (2 * (T : ℝ)) := by
      rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
      simp only [div_eq_mul_inv, one_mul]
    _ ≤ _ := by gcongr

theorem delta_sum (hb : BandSum) (hp : PointError) (hr : RectBound) (hi : InvBound)
    (hy : Pay) : Tiny (fun b T m => exactPart b T m - principal b T m) := by
  intro A hA
  obtain ⟨D, hD, hd⟩ := hy A hA
  obtain ⟨C, hC, hc⟩ := hr D hD
  obtain ⟨K, hK, hk⟩ := hd C hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, hi, hk] with T hrect hinv hpay b m hv
  obtain ⟨w, hw, hpay⟩ := hpay
  have hT : (1:ℝ) ≤ T := by exact_mod_cast hv.1.trans hv.2.1
  have hcost : 0 ≤ C * cost T D :=
    mul_nonneg hC.le (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_nonneg hT) _))
  have hs := hb b T m w _ hv hw hcost (hrect b m hv)
  have he := moving_error hp hv hw hinv
  have eq : exactPart b T m - principal b T m =
      2 * ((∑ q ∈ qs T m, frozen b T m w q) +
        ∑ q ∈ qs T m, (delta m q (lo b m q) (TDiv.hi b T m q) - frozen b T m w q)) := by
    simp only [exactPart, principal, delta, sum_sub_distrib]
    ring
  rw [eq, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hs he))
    (by norm_num : (0:ℝ) ≤ 2)).trans hpay

end TDiv
end
end

section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem inverse_le_pairs {q : ℕ} (hq : 0 < q) :
    1 / (Nat.totient q : ℝ) ≤
      ∑ a ∈ q.divisorsAntidiagonal, (1 / (a.1 : ℝ)) * (1 / (a.2 : ℝ)) := by
  have hφ := Nat.totient_pos.mpr hq
  have h : q ≤ q.divisors.card * q.totient := calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp
  calc
    _ ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast h
    _ = ∑ _a ∈ q.divisorsAntidiagonal, 1 / (q : ℝ) := by
      rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, card_map, mul_one_div]
    _ = _ := by
      refine sum_congr rfl fun a ha => ?_
      rw [← (Nat.mem_divisorsAntidiagonal.mp ha).1, Nat.cast_mul, ← mul_div_mul_comm, one_mul]

private theorem inv_sum_sq (T : ℕ) :
    (∑ q ∈ Icc 1 T, 1 / (Nat.totient q : ℝ)) ≤ (harmonic T : ℝ)^2 := by
  let F := fun a : ℕ × ℕ => (1 / (a.1 : ℝ)) * (1 / (a.2 : ℝ))
  have hd : (Icc 1 T : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun a ha hb => hij ?_
    exact (Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1
  have hs : (Icc 1 T).biUnion Nat.divisorsAntidiagonal ⊆ Icc 1 T ×ˢ Icc 1 T := by
    intro a ha
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp ha
    have hm : ∀ d ∈ q.divisors, d ∈ Icc 1 T := fun _ hd' =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',
        (Nat.le_of_dvd (mem_Icc.mp hq).1 (Nat.dvd_of_mem_divisors hd')).trans
          (mem_Icc.mp hq).2⟩
    exact mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal h),
      hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal h)⟩
  calc
    _ ≤ ∑ q ∈ Icc 1 T, ∑ a ∈ q.divisorsAntidiagonal, F a :=
      sum_le_sum fun _ hq => inverse_le_pairs (mem_Icc.mp hq).1
    _ = ∑ a ∈ (Icc 1 T).biUnion Nat.divisorsAntidiagonal, F a := (sum_biUnion hd).symm
    _ ≤ ∑ a ∈ Icc 1 T ×ˢ Icc 1 T, F a :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold F; positivity)
    _ = _ := by
      rw [sum_product, harmonic_eq_sum_Icc, Rat.cast_sum, sq, sum_mul]
      simp only [F, Rat.cast_inv, Rat.cast_natCast, one_div, mul_sum]

theorem inv_sum : ∀ᶠ T : ℕ in atTop,
    (∑ q ∈ Icc 1 T, 1 / (Nat.totient q : ℝ)) ≤ (Real.log T)^3 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 4)] with T hT
  change 4 ≤ Real.log T at hT
  have hu : (harmonic T : ℝ) ≤ 2 * Real.log T := by linarith [harmonic_le_one_add_log T]
  have hp : 0 ≤ (harmonic T : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ (harmonic T : ℝ)^2 := inv_sum_sq T
    _ ≤ (2 * Real.log T)^2 := pow_le_pow_left₀ hp hu 2
    _ = 4 * Real.log T ^ 2 := by ring
    _ ≤ Real.log T * Real.log T ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    _ = _ := by ring

end TDiv
end

section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem endpoints {b : Bool} {T m q : ℕ} (hv : Valid b T m) (hq : q^2 ≤ T) :
    lo b m q ≤ hi b T m q ∧ hi b T m q ≤ 2*T ∧
    |((hi b T m q : ℝ) - (lo b m q : ℝ)) - ((T : ℝ) - (q : ℝ)^2)| ≤ 1 := by
  obtain ⟨hm, hmt, he⟩ := hv
  cases b
  · simp only [lo, hi, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ m + q^2), Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow, abs_le]
    constructor <;> linarith
  · specialize he rfl
    subst m
    simp only [lo, hi, ↓reduceIte, Nat.cast_zero, sub_zero]
    exact ⟨by omega, by omega, by rw [Nat.cast_sub hq, Nat.cast_pow, sub_self, abs_zero]; norm_num⟩

private theorem log_budget :
    ∀ᶠ T : ℕ in atTop, 4 * (Real.log T)^3 ≤ (T : ℝ) ^ (0.05 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℕ) (by norm_num : (0 : ℝ) < 0.05)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T ht
  change ‖(Real.log T)^((3 : ℕ) : ℝ)‖ ≤ 1 / 4 * ‖(T : ℝ)^(0.05 : ℝ)‖ at ht
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at ht
  linarith [le_abs_self (Real.log T ^ 3)]

theorem principal_est (hp : PrincipalPay) (hi : InvBound) :
    PBound (fun b T m => principal b T m - main T m) := by
  unfold PrincipalPay at hp
  unfold InvBound at hi
  unfold PBound
  filter_upwards [hp, hi, log_budget, eventually_ge_atTop 1] with T hmass hinv hlog hT
  clear hp hi
  intro b m hv
  have hm : 1 ≤ (T : ℝ)^(0.9 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  have hqT (q : ℕ) (hq : q ∈ qs T m) := mem_Icc.mp (mem_filter.mp hq).1
  have hsub : qs T m ⊆ Icc 1 T := fun q hq =>
    mem_Icc.mpr ⟨(hqT q hq).1, (hqT q hq).2.trans (Nat.sqrt_le_self T)⟩
  have hi' : (∑ q ∈ qs T m, 1 / (Nat.totient q : ℝ)) ≤ (Real.log T)^3 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hinv
  have herr (q : ℕ) (hq : q ∈ qs T m) :
      |1 / (Nat.totient q : ℝ) * mass q (lo b m q) (hi b T m q) -
        ((T : ℝ) - (q : ℝ)^2) / (Nat.totient q : ℝ)| ≤
      1 / (Nat.totient q : ℝ) * (2 * (T : ℝ)^(0.9 : ℝ)) := by
    obtain ⟨hl, hu, he⟩ := endpoints hv (Nat.le_sqrt'.mp (hqT q hq).2)
    obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp (hsub hq)
    have h₀ := hmass q (lo b m q) (hi b T m q) hq₁ hq₂ hl hu
    have h₁ := abs_sub_le (mass q (lo b m q) (hi b T m q))
      ((hi b T m q : ℝ) - (lo b m q : ℝ)) ((T : ℝ) - (q : ℝ)^2)
    rw [← mul_one_div ((T : ℝ) - (q : ℝ)^2), mul_comm ((T : ℝ) - (q : ℝ)^2), ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 1 / (Nat.totient q : ℝ)
        by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change |principal b T m - main T m| ≤ _
  unfold principal main qs
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sum_sub_distrib]
  calc
    _ ≤ 2 * ((∑ q ∈ qs T m, 1 / (Nat.totient q : ℝ)) * (2 * (T : ℝ)^(0.9 : ℝ))) := by
      rw [sum_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum herr)) (by norm_num)
    _ ≤ 2 * ((Real.log T)^3 * (2 * (T : ℝ)^(0.9 : ℝ))) := by gcongr
    _ = (4 * (Real.log T)^3) * (T : ℝ)^(0.9 : ℝ) := by ring
    _ ≤ (T : ℝ)^(0.05 : ℝ) * (T : ℝ)^(0.9 : ℝ) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

end TDiv
end

section
/-! A power saving absorbs arbitrary fixed logarithms. On the remaining finite
range we enlarge the constant uniformly over both signs and all valid shifts. -/

open Finset Filter
open scoped Classical
namespace TDiv

theorem tiny_of_pbound {F : Bool → ℕ → ℕ → ℝ} (h : PBound F) : Tiny F := by
  intro A _
  refine ⟨1, zero_lt_one, ?_⟩
  have ho := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 0.05)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h, eventually_ge_atTop 2, ho.bound (by norm_num : (0:ℝ) < 1)]
    with T hF hT hlog
  intro b m hv
  apply (hF b m hv).trans
  have ht : (1:ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hp := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  simp only [Function.comp_apply, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hlog
  rw [one_mul, cost, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (T:ℝ)^(0.95:ℝ) * (T:ℝ)^(0.05:ℝ) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlog) (by positivity)
    _ = (T:ℝ) := by rw [← Real.rpow_add hp, show (0.95:ℝ) + 0.05 = 1 by norm_num,
      Real.rpow_one]

theorem for_all {F : Bool → ℕ → ℕ → ℝ} (h : Tiny F) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, 2 ≤ T → ∀ b m, Valid b T m →
      |F b T m| ≤ K * cost T A := by
  obtain ⟨C,hC,hF⟩ := h A hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp hF
  let f : Bool × Fin N × Fin N → ℝ := fun z =>
    |F z.1 z.2.1.val z.2.2.val| / cost z.2.1.val A
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  refine ⟨max C B, hC.trans_le (le_max_left _ _), ?_⟩
  intro T hT b m hv
  have ht : (1:ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hl := Real.log_pos ht
  have hp : 0 < cost T A := by unfold cost; positivity
  rcases le_or_gt N T with hn | hn
  · exact (hN T hn b m hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · apply (div_le_iff₀ hp).mp
    have hm := hv.2.1.trans_lt hn
    exact (show f (b,⟨T,hn⟩,⟨m,hm⟩) ≤ B from hB (Set.mem_range_self _)).trans
      (le_max_right _ _)

end TDiv
end

section
/-! Stability of the main term under a change of length by at most one. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private lemma drift_coeff (C : ℝ) (m : ℕ) : |coeff C m| ≤ |C| := by
  rw [coeff, abs_mul, abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  calc
    _ ≤ ∏ _p ∈ pf m, (1:ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      have hden : 0 < (p:ℝ)^2 - p + 1 := by nlinarith [sq_nonneg ((p:ℝ)-1)]
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hden]
      nlinarith
    _ = 1 := prod_const_one

private lemma drift_prime {p : ℝ} (hp : 2 ≤ p) :
    |p^2 * Real.log p / ((p-1) * (p^2-p+1))| ≤ 2 * Real.log p := by
  have hlog := Real.log_nonneg (show 1 ≤ p by linarith)
  have ha : 1 ≤ p-1 := by linarith
  have hb : 0 < p^2-p+1 := by nlinarith [sq_nonneg (p-1)]
  have hc : 0 < p-1 := by linarith
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have hh : p^2 ≤ 2 * ((p-1) * (p^2-p+1)) := by
    have h := le_mul_of_one_le_left hb.le ha
    nlinarith [sq_nonneg (p-1)]
  nlinarith only [mul_le_mul_of_nonneg_right hh hlog]

private lemma drift_eta (β : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |eta β m| ≤ |β| + 4 * Real.log m := by
  have hpf : pf m ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2, Nat.ne_of_gt hm⟩
  have hpos (p : ℕ) (hp : p ∈ pf m) : (0:ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hpf hp)).pos
  have hsum : (∑ p ∈ pf m, Real.log p) ≤ Real.log m := by
    rw [← Real.log_prod (f:=fun p : ℕ => (p:ℝ)) (fun p hp => (hpos p hp).ne')]
    apply Real.log_le_log (prod_pos hpos)
    have hd : (∏ p ∈ pf m, p) ∣ m :=
      (prod_dvd_prod_of_subset _ _ _ hpf).trans (Nat.prod_primeFactors_dvd m)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hm hd)
  unfold eta
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * ∑ p ∈ pf m, 2 * Real.log p := by
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      refine sum_le_sum fun p hp => drift_prime ?_
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hpf hp)).two_le
    _ ≤ _ := by rw [← mul_sum]; linarith

private lemma drift_log {T H : ℝ} (ht : 1 ≤ T) (hl : T ≤ H) (hu : H ≤ T + 1) :
    |H * Real.log H - T * Real.log T| ≤ Real.log T + 2 := by
  have ht0 := zero_lt_one.trans_le ht
  have hH0 := ht0.trans_le hl
  have hd := sub_nonneg.mpr (Real.log_le_log ht0 hl)
  have hstep : T * (Real.log H - Real.log T) ≤ 1 := by
    rw [← Real.log_div hH0.ne' ht0.ne']
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) ht0.le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ ht0.ne', mul_one]
    linarith
  have hnon : T * Real.log T ≤ H * Real.log H :=
    mul_le_mul hl (Real.log_le_log ht0 hl) (Real.log_nonneg ht) hH0.le
  have ha := le_mul_of_one_le_left hd ht
  have hb := mul_le_of_le_one_left (Real.log_nonneg (ht.trans hl))
    (show H - T ≤ 1 by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hnon)]
  linarith

theorem drift (C β : ℝ) : ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ T →
    ∀ H : ℝ, (T : ℝ) ≤ H → H ≤ T + (1 : ℝ) →
    |mp C β m H - mp C β m T| ≤ (T : ℝ) ^ (0.95 : ℝ) := by
  have htop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hg := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.95)).const_mul_left
    (|C| * (7 + |β|))).comp_tendsto htop
  filter_upwards [hg.eventuallyLE, (Real.tendsto_log_atTop.comp htop).eventually
    (eventually_ge_atTop 1)] with T h hlog
  change 1 ≤ Real.log T at hlog
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  intro m hm hmt H hl hu
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hm.trans hmt
  have he : |eta β m| ≤ |β| + 4 * Real.log T :=
    (drift_eta β hm).trans (by
      have h1 : (0:ℝ) < m := Nat.cast_pos.mpr hm
      linarith [Real.log_le_log h1 (Nat.cast_le.mpr hmt)])
  unfold mp
  rw [← mul_sub, add_sub_add_comm, ← mul_sub, abs_mul]
  refine le_trans ?_ ((le_abs_self _).trans h)
  rw [mul_assoc |C|]
  refine mul_le_mul (drift_coeff C m) ?_ (abs_nonneg _) (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
  have hstep := mul_le_of_le_one_right (abs_nonneg (eta β m)) (show H-T ≤ 1 by linarith)
  nlinarith [drift_log ht hl hu, le_mul_of_one_le_right (abs_nonneg β) hlog]

end TDiv
end
end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

theorem drift_all (C β : ℝ)
    (h : ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ T →
      ∀ H : ℝ, (T : ℝ) ≤ H → H ≤ T + (1 : ℝ) →
      |mp C β m H - mp C β m T| ≤ (T : ℝ) ^ (0.95 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 1 ≤ m → m ≤ T →
      ∀ H : ℝ, (T : ℝ) ≤ H → H ≤ T + (1 : ℝ) →
      |mp C β m H - mp C β m T| ≤ K * (T : ℝ) ^ (0.95 : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let I := Set.Icc (1:ℝ) (N + (1:ℝ))
  have bdd (m : ℕ) : ∃ B : ℝ, ∀ t ∈ I, |mp C β m t| ≤ B := by
    have hc : ContinuousOn (fun t => |mp C β m t|) I := by
      have hl : ContinuousOn Real.log I := continuousOn_id.log
        (fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
      unfold mp
      exact (continuousOn_const.mul ((continuousOn_id.mul hl).add
        (continuousOn_const.mul continuousOn_id))).abs
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    exact ⟨B, fun t ht => hB ⟨t, ht, rfl⟩⟩
  choose B hB using bdd
  obtain ⟨U, hU⟩ := ((range N).finite_toSet.image B).bddAbove
  have hu : 1 ≤ max 1 (U + U) := le_max_left _ _
  refine ⟨_, zero_lt_one.trans_le hu, ?_⟩
  intro T hT m hm hmT H hTH hHT
  by_cases hi : N ≤ T
  · exact (hN T hi m hm hmT H hTH hHT).trans
      (le_mul_of_one_le_left (by positivity) hu)
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hn : (T:ℝ) ≤ N := by exact_mod_cast (show T ≤ N by omega)
  have hB' : B m ≤ U := hU ⟨m, mem_range.mpr (by omega), rfl⟩
  calc
    _ ≤ |mp C β m H| + |mp C β m T| := abs_sub _ _
    _ ≤ U + U := add_le_add ((hB m H ⟨ht.trans hTH, by linarith⟩).trans hB')
      ((hB m T ⟨ht, by linarith⟩).trans hB')
    _ ≤ max 1 (U + U) := le_max_right _ _
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hu)
      (Real.one_le_rpow ht (by norm_num))

end TDiv
end
end
