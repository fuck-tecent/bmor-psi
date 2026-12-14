import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIDiscrepancy

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

lemma dyadic_cover {a b q D : ℕ} (_hD : 0 < D) {S : Finset (ℕ × ℕ)}
    (hs : ∀ p ∈ S, p.1 ∈ Icc 1 D ∧ p.2 < p.1 ∧ p.1.Coprime q ∧ p.1 ∣ a + b * (q * p.2) ^ 2)
    (f : ℕ × ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ T : ℕ, 0 < T → T ≤ D → ∀ R ⊆ S, RootBlock a b T q R → ∑ p ∈ R, f p ≤ B) :
    ∑ p ∈ S, f p ≤ ((Nat.log 2 D : ℝ) + 1) * B := by
  have hi (j : ℕ) (R : Finset (ℕ × ℕ)) (hr : R ⊆ S) (ht : ∀ p ∈ R, p.1 < 2 ^ j) :
      ∑ p ∈ R, f p ≤ j * B := by
    induction j generalizing R with
    | zero =>
      have he : R = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
        (ht p hp).not_ge (by simpa using (mem_Icc.mp (hs p (hr hp)).1).1))
      simp [he]
    | succ j ih =>
      rw [← sum_filter_add_sum_filter_not R (fun p => p.1 < 2 ^ j), Nat.cast_succ, add_mul, one_mul]
      refine add_le_add (ih _ (Subset.trans (filter_subset _ _) hr) fun p hp => (mem_filter.mp hp).2) ?_
      rcases le_or_gt (2 ^ j) D with hle | hgt
      · refine h _ (by positivity) hle _ (Subset.trans (filter_subset _ _) hr) ?_
        intro p hp
        obtain ⟨hp, hn⟩ := mem_filter.mp hp
        refine ⟨mem_Icc.mpr ⟨le_of_not_gt hn, ?_⟩, (hs p (hr hp)).2⟩
        simpa only [pow_succ'] using (ht p hp).le
      · refine le_trans (le_of_eq (sum_eq_zero fun p hp => ?_)) hb
        obtain ⟨hp, hn⟩ := mem_filter.mp hp
        exact (hn ((mem_Icc.mp (hs p (hr hp)).1).2.trans_lt hgt)).elim
  simpa using hi (Nat.log 2 D + 1) S Subset.rfl (fun p hp =>
    (mem_Icc.mp (hs p hp).1).2.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D))

def rangeCost (q Y : ℕ) (A L : ℝ) : ℝ := (Y : ℝ) ^ 2 * tau q * L / (q * A)

lemma packetCost_sq {a b q T m Y : ℕ} (hb : 0 < b) {A : ℝ} (hA : 1 ≤ A)
    (hm : (m : ℝ) * Y ≤ 2 * A * q * T) :
    packetCost a b q T (2 * m) Y ^ 2 ≤
      48400 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * A ^ 2 * q ^ 3 * T ^ 3 * tau q ^ 2 := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hm' : ((2 * m : ℕ) : ℝ) * Y ≤ 4 * A * q * T := by push_cast; linarith
  have hh : 4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * (((2 * m : ℕ) : ℝ) * Y) ≤
      68 * (b : ℝ) * A * q * T := by
    have h1 := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 4 * Real.pi)
    have h2 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity : 0 ≤ A * q * T)
    have h3 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (b : ℝ) * (q : ℝ) * T)
    have h4 := mul_le_mul_of_nonneg_right hb1 (by positivity : 0 ≤ A * q * T)
    linarith only [h1, h2, h3, h4]
  have h2 : 2 * (q : ℝ) * ((2 * m : ℕ) : ℝ) * Y ≤ 8 * A * q ^ 2 * T := by
    linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  rw [packetCost, Real.sq_sqrt (by positivity)]
  have hmid : (2 * (a : ℝ)) * (4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * (((2 * m : ℕ) : ℝ) * Y)) *
      (2 * (q : ℝ) * ((2 * m : ℕ) : ℝ) * Y * tau q ^ 2) ≤
      (2 * (a : ℝ)) * (68 * (b : ℝ) * A * q * T) * (8 * A * q ^ 2 * T * tau q ^ 2) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hh (by positivity)
    · exact mul_le_mul_of_nonneg_right h2 (sq_nonneg (tau q))
    · positivity
    · positivity
  refine (mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 40 * (a : ℝ) * b * T)).trans ?_
  linarith only [show 0 ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * A ^ 2 * q ^ 3 * T ^ 3 * tau q ^ 2 by positivity]

lemma seriesCost_bound {a b q T m Y : ℕ} (hb : 0 < b) (hq : 0 < q) (ht : 0 < T)
    {L A : ℝ} (hl : 0 ≤ L) (hA : 1 ≤ A)
    (hm : (m : ℝ) * Y ≤ 2 * A * q * T) (hpow : (q : ℝ) ^ 3 * T * A ^ 4 ≤ (Y : ℝ) ^ 2) :
    seriesCost a b q T m Y L ≤ 20000 * (a : ℝ) * b * rangeCost q Y A L := by
  have htau : 0 ≤ tau q := by unfold tau; positivity
  have hA0 : 0 < A := by linarith
  have he : packetCost a b q T (2 * m) Y * A ≤ 220 * (a : ℝ) * b * T * tau q * Y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (packetCost_sq hb hA hm) (sq_nonneg A)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * (T : ℝ) ^ 2 * tau q ^ 2)
    have h2 : (220 * (a : ℝ) * b * T * tau q * Y) ^ 2 =
        48400 * ((a : ℝ) ^ 2 * (b : ℝ) ^ 2 * (T : ℝ) ^ 2 * tau q ^ 2 * (Y : ℝ) ^ 2) := by ring
    rw [h2]
    linarith only [h1]
  rw [seriesCost, fourierCost, rangeCost]
  field_simp
  have h3 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L * Y)
  have h4 : 0 ≤ (a : ℝ) * b * T * tau q * Y ^ 2 * L := by positivity
  linarith only [h3, h4]

set_option maxHeartbeats 500000 in
lemma range_block {a b q c T Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hy : q ≤ Y) (hc : c.Coprime q)
    {A L : ℝ} (hA : 1 ≤ A) (hl : 0 ≤ L) (hpow : (q : ℝ) ^ 3 * T * A ^ 4 ≤ (Y : ℝ) ^ 2)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * T < (n : ℝ) * Y ∧ n ≤ Y)
    (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t u : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (hun : ∀ n ∈ P, |u n| ≤ 2 * Y) :
    (∑ p ∈ S, rowError a b q c P t u p) ≤ 12100000 * (a : ℝ) * b * rangeCost q Y A L := by
  have hA0 : 0 < A := by linarith
  have htau : 0 ≤ tau q := by unfold tau; positivity
  have hy0 := hq.trans_le hy
  have hy' : 0 < (Y : ℝ) := Nat.cast_pos.mpr hy0
  have hnn : 0 ≤ (a : ℝ) * b * rangeCost q Y A L := by unfold rangeCost; positivity
  have hcard := hs.card ha hb ht
  rcases le_total (A * q * T) (Y : ℝ) with hsmall | hbig
  · have hh := sawRow_trivial ha hb hab hq hy hc (fun n hn => (hp n hn).2.2) hl hlog
    refine (sum_le_sum fun p _ => (abs_sub _ _).trans (add_le_add (hh p t) (hh p u))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (le_trans (b := 160 * ((a : ℝ) * b * rangeCost q Y A L)) ?_
        (by linarith only [hnn]))
    unfold rangeCost; field_simp
    have hmul := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ tau q * L)
    linarith only [hmul]
  let m := ⌈A * q * T / Y⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hml : A * q * T ≤ (m : ℝ) * Y := (div_le_iff₀ hy').mp (Nat.le_ceil _)
  have hmu : (m : ℝ) * Y ≤ 2 * A * q * T := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ A * q * T / Y)
    have hh := mul_le_mul_of_nonneg_right h.le hy'.le
    rw [add_mul, div_mul_cancel₀ _ hy'.ne'] at hh
    unfold m; linarith only [hh, hbig]
  have hqT : (q : ℝ) * T ≤ m * (Y : ℝ) := le_trans (by
    linarith only [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (q : ℝ) * T)]) hml
  have hp' (n : ℕ) (hn : n ∈ P) : n.Prime ∧ 2 * m < n ∧ n ≤ Y := by
    obtain ⟨hn, he, hle⟩ := hp n hn
    refine ⟨hn, Nat.cast_lt (α := ℝ) |>.mp ?_, hle⟩
    push_cast; apply lt_of_mul_lt_mul_right _ hy'.le; linarith only [he, hmu]
  refine (rowError_block ha hb hab hq ht hs hm hy hc hqT hp' hl hlog htn hun).trans ?_
  have he : 1200 * S.card * Y * tau q * L / m ≤ 48000 * (a : ℝ) * b * rangeCost q Y A L := by
    unfold rangeCost; field_simp
    have h1 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ q * A * tau q * L)
    have h2 := mul_le_mul_of_nonneg_right hml (by positivity : 0 ≤ (a : ℝ) * b * tau q * L)
    linarith only [h1, h2]
  have hser := seriesCost_bound (a := a) hb hq ht hl hA hmu hpow
  linarith only [hser, he, hnn]

theorem rowError_total {a b q c D Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (hD : 0 < D) {S : Finset (ℕ × ℕ)}
    (hs : ∀ p ∈ S, p.1 ∈ Icc 1 D ∧ p.2 < p.1 ∧ p.1.Coprime q ∧ p.1 ∣ a + b * (q * p.2) ^ 2)
    (hy : q ≤ Y) (hc : c.Coprime q)
    {A L : ℝ} (hA : 1 ≤ A) (hl : 0 ≤ L) (hpow : (q : ℝ) ^ 3 * D * A ^ 4 ≤ (Y : ℝ) ^ 2)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * D < (n : ℝ) * Y ∧ n ≤ Y)
    (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t u : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (hun : ∀ n ∈ P, |u n| ≤ 2 * Y) :
    (∑ p ∈ S, rowError a b q c P t u p) ≤ ((Nat.log 2 D : ℝ) + 1) *
      (12100000 * (a : ℝ) * b * rangeCost q Y A L) := by
  have hA0 : 0 < A := by linarith
  apply dyadic_cover hD hs _ (by unfold rangeCost tau; positivity)
  intro T ht htd R _ hr
  refine range_block ha hb hab hq ht hr hy hc hA hl (le_trans (by gcongr) hpow) ?_ hlog htn hun
  intro n hn
  obtain ⟨hp, hlt, hle⟩ := hp n hn
  exact ⟨hp, lt_of_le_of_lt (by gcongr) hlt, hle⟩

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
