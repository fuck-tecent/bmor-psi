import Conjectures.Goldbach.Ogp12ErdosDistinct.Discard

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

variable {X G A B θ : ℝ} {q a : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}

lemma square_sum {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) : Summable fun z => ‖f z‖ ^ 2 := by
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun z hz => ?_
  simp [show f z = 0 from not_ne_iff.mp fun h => hz (hf.mem_toFinset.mpr h)]

lemma line_contraction (hq : 0 < q) (hp : NormalKernel X q w p) {g : ℤ × ℤ → ℂ}
    (hg : (Function.support g).Finite) :
    ∑' z, ‖lineOp q w p g z‖ ^ 2 ≤ ∑' z, ‖g z‖ ^ 2 := by
  have h := (Conjectures.QuadraticPrimes.FiLineAveragingCommutation q 0 w p
    (by exact_mod_cast (show 1 ≤ q from hq)) hp.1.1).2.2.1 g (square_sum hg)
  rw [hp.2, one_pow, one_mul] at h; exact h

lemma line_minus (hp : (Function.support p).Finite) (q : ℕ) (w : ℤ × ℤ) (f g : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    lineOp q w p (f - g) z = lineOp q w p f z - lineOp q w p g z := by
  have hz (k : ℤ) (hk : k ∉ hp.toFinset) : p k = 0 := not_ne_iff.mp fun h => hk (hp.mem_toFinset.mpr h)
  have he (F : ℤ × ℤ → ℂ) : lineOp q w p F z = ∑ k ∈ hp.toFinset, p k * F (shift q w k z) :=
    tsum_eq_sum (fun k hk => by rw [hz k hk, zero_mul])
  simp only [he, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma line_transfer (hq : 0 < q) (hp : NormalKernel X q w p) (f g : ℤ × ℤ → ℂ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    {S : Finset (ℤ × ℤ)} (hs : Function.support (f - g) ⊆ S) (hb : ∀ z, ‖(f - g) z‖ ≤ 1) :
    ∑' z, ‖lineOp q w p f z‖ ^ 2 ≤ 2 * (∑' z, ‖lineOp q w p g z‖ ^ 2) + 2 * S.card := by
  have hd := S.finite_toSet.subset hs
  have hsum (F : ℤ × ℤ → ℂ) (hF : (Function.support F).Finite) :=
    square_sum (line_finite hp.1.1 hF q w)
  have he : ∑' z, ‖lineOp q w p (f - g) z‖ ^ 2 ≤ (S.card : ℝ) := by
    refine (line_contraction hq hp hd).trans ?_
    rw [tsum_eq_sum (s := S) (fun z hz => by
      simp [show (f - g) z = 0 from not_ne_iff.mp fun h => hz (hs h)])]
    exact (sum_le_card_nsmul _ _ 1 fun z _ => pow_le_one₀ (norm_nonneg _) (hb z)).trans_eq (by simp)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)) _)
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((hsum g hg).mul_left 2) ((hsum _ hd).mul_left 2)]
  refine (hsum f hf).tsum_le_tsum (fun z => ?_) (((hsum g hg).mul_left 2).add ((hsum _ hd).mul_left 2))
  rw [line_minus hp.1.1]
  have h := norm_sub_le (lineOp q w p f z - lineOp q w p g z) (-lineOp q w p g z)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    nlinarith only [sq_nonneg (‖lineOp q w p f z - lineOp q w p g z‖ - ‖lineOp q w p g z‖)])

lemma mask_finite (q a : ℕ) (w : ℤ × ℤ) {g : ℤ × ℤ → ℂ} (hg : (Function.support g).Finite) :
    (Function.support (mask q a w g)).Finite := hg.subset (mask_support Set.Subset.rfl q a w)

lemma amp_window (hw : 0 < rad w) {z : ℤ × ℤ} (hz : mask q a w (amplitude X w) z ≠ 0) :
    z ∈ window X q a w := by
  obtain ⟨hm, ha⟩ := mask_ne hz
  obtain ⟨_, hp, hu, _⟩ := amplitude_bound ha
  exact mem_window.mpr ⟨Nat.mul_pos hw ((Nat.zero_le _).trans_lt hp), hu, hm⟩

lemma amp_norm (hw : 0 < rad w) (q a : ℕ) (z : ℤ × ℤ) : ‖mask q a w (amplitude X w) z‖ ≤ 1 := by
  rw [amplitude_eq_band X hw]; unfold mask; split
  · exact band_bound _ _ _ _
  · simp

def frozenBand (X A : ℝ) := mobiusBand true (largeCut X) ⌊A ^ 2⌋₊

lemma freeze_eq (hs : A ^ 2 * B ^ 2 = X) (hw : (rad w : ℝ) ≤ B ^ 2) {z : ℤ × ℤ}
    (hz : rad z ≤ ⌊A ^ 2⌋₊) : amplitude X w z = frozenBand X A z := by
  have hn : rad w * rad z ≤ ⌊X⌋₊ := Nat.le_floor (by
    rw [Nat.cast_mul, mul_comm]
    exact (mul_le_mul ((Nat.cast_le.mpr hz).trans (Nat.floor_le (sq_nonneg A))) hw (by positivity) (sq_nonneg _)).trans_eq hs)
  simp [amplitude, frozenBand, mobiusBand, hz, hn]

lemma freeze_drop (_hg : 1 ≤ G) (hs : A ^ 2 * B ^ 2 = X) (hw : 0 < rad w)
    (hu : (rad w : ℝ) ≤ B ^ 2) (hl : B ^ 2 - B ^ 2 / G ^ 8 ≤ rad w) (q a : ℕ) :
    Function.support (mask q a w (amplitude X w) - mask q a w (frozenBand X A)) ⊆ dropped X G q a w ∧
    ∀ z, ‖(mask q a w (amplitude X w) - mask q a w (frozenBand X A)) z‖ ≤ 1 := by
  have he (z : ℤ × ℤ) (hz : rad z ≤ ⌊A ^ 2⌋₊) :
      (mask q a w (amplitude X w) - mask q a w (frozenBand X A)) z = 0 := by
    simp only [Pi.sub_apply, mask, freeze_eq hs hu hz, sub_self]
  have hf (z : ℤ × ℤ) (hz : ¬ rad z ≤ ⌊A ^ 2⌋₊) :
      (mask q a w (amplitude X w) - mask q a w (frozenBand X A)) z = mask q a w (amplitude X w) z := by
    simp [mask, frozenBand, mobiusBand, hz]
  constructor
  · intro z hz
    have hn : ¬ rad z ≤ ⌊A ^ 2⌋₊ := fun h => hz (he z h)
    have hmask : mask q a w (amplitude X w) z ≠ 0 := (hf z hn) ▸ (show _ ≠ 0 from hz)
    refine mem_filter.mpr ⟨amp_window hw hmask, Or.inr (Or.inr ?_)⟩
    have hlt := lt_of_not_ge (mt Nat.le_floor hn)
    rw [Nat.cast_mul, ← hs]
    calc
      _ = (B ^ 2 - B ^ 2 / G ^ 8) * A ^ 2 := by ring
      _ ≤ rad w * A ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left hlt (by positivity)
  · intro z; by_cases h : rad z ≤ ⌊A ^ 2⌋₊
    · simp [he z h]
    · rw [hf z h]; exact amp_norm hw q a z

lemma freeze_transfer (hg : 1 ≤ G) (hs : A ^ 2 * B ^ 2 = X) (hq : 0 < q) (a : ℕ) (hw : 0 < rad w)
    (hu : (rad w : ℝ) ≤ B ^ 2) (hl : B ^ 2 - B ^ 2 / G ^ 8 ≤ rad w) (hp : NormalKernel X q w p) :
    energy X q a w p ≤ 2 * packetEnergy q a w p (frozenBand X A) + 2 * (dropped X G q a w).card := by
  rw [energy_packet hq a hw hp.1]
  obtain ⟨hd, hb⟩ := freeze_drop hg hs hw hu hl q a
  exact line_transfer hq hp _ _ (mask_finite _ _ _ ((disc X).finite_toSet.subset (amplitude_support hw)))
    (mask_finite _ _ _ (band_support _ _ _)) hd hb

def idle := boxPower 0 1

lemma idle_kernel (hx : 0 ≤ X) (q : ℕ) (w : ℤ × ℤ) : NormalKernel X q w idle :=
  normal_box (by decide) (by simpa using hx)

lemma idle_cost (hx : 0 ≤ X) (hq : 0 < q) (a : ℕ) (hw : 0 < rad w)
    (hbad : G ^ 4 < tau q ∨ G < tau (rad w)) :
    energy X q a w idle ≤ 2 * (dropped X G q a w).card := by
  have hp := idle_kernel hx q w
  rw [energy_packet hq a hw hp.1, packetEnergy]
  refine (line_contraction hq hp (mask_finite _ _ _ ((disc X).finite_toSet.subset (amplitude_support hw)))).trans ?_
  have hs (z : ℤ × ℤ) (hz : z ∉ dropped X G q a w) : mask q a w (amplitude X w) z = 0 := by
    by_contra hn
    have he := amp_window hw hn
    apply hz; refine mem_filter.mpr ⟨he, ?_⟩
    rcases hbad with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (h.trans_le (Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd (Nat.ne_of_gt (mem_window.mp he).1) (dvd_mul_right _ _))))))
  rw [tsum_eq_sum (s := dropped X G q a w) (fun z hz => by simp [hs z hz])]
  refine (sum_le_card_nsmul _ _ 1 (fun z _ => pow_le_one₀ (norm_nonneg _) (amp_norm hw q a z))).trans ?_
  rw [nsmul_eq_mul, mul_one]; linarith [Nat.cast_nonneg (α := ℝ) (dropped X G q a w).card]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
