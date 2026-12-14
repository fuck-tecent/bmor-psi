import Conjectures.Goldbach.Ogp12SmallPrimes.DiagonalFirst

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter ArithmeticFunction
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (unitModuli beta smallCut largeCut typeII log_large)
noncomputable section

def entry (b U V d r : ℕ) (z : ℕ × ℤ) : ℝ :=
  if V < value b z / d ∧ Ogp12DiagonalWeighted_aux.residual d r z = 0 then
    (moebius (value b z / d) : ℝ) * beta U d else 0

lemma entry_sum {b n d : ℕ} (hd : 1 ≤ d) (U V : ℕ) {z : ℕ × ℤ} (hn : value b z = n)
    (hu : z.1.Coprime n) : (∑ r ∈ roots b d, entry b U V d r z) =
    if d ∣ n then (if V < n / d then (moebius (n / d) : ℝ) * beta U d else 0) else 0 := by
  subst n
  let _ : NeZero d := ⟨by omega⟩
  by_cases hv : d ∣ value b z
  · obtain ⟨r, ⟨hr, he⟩, huniq⟩ := root_unique hu hv
    rw [ite_eq_left hv, sum_eq_single_of_mem r hr]
    · simp only [entry, he, and_true]
    · intro s hs hne
      exact ite_eq_right fun h => hne (huniq s ⟨hs, h.2⟩)
  · rw [ite_eq_right hv]
    refine sum_eq_zero fun r hr => ite_eq_right fun h => hv ?_
    rw [← ZMod.natCast_eq_zero_iff, root_equation h.2, ((root_iff _ _).mp hr).2, mul_zero]

lemma typeII_roots {b N : ℕ} {z : ℕ × ℤ} (hn : value b z ∈ Icc 1 N)
    (hu : z.1.Coprime (value b z)) (U V : ℕ) : typeII U V (value b z) =
    ∑ d ∈ Icc 1 N, ∑ r ∈ roots b d, entry b U V d r z := by
  let n := value b z
  have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  let f := fun j : ℕ => if V < j then (moebius j : ℝ) * beta U (n / j) else 0
  have he : typeII U V n = ∑ j ∈ n.divisors, f j := by rw [typeII, sum_filter]
  rw [show value b z = n from rfl, he, ← Nat.sum_div_divisors]
  have hs : n.divisors ⊆ Icc 1 N := fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2⟩
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    rw [entry_sum (Nat.pos_of_mem_divisors hd) U V (show value b z = n from rfl) hu,
      ite_eq_left hd']
    dsimp only [f]
    rw [Nat.div_div_self hd' hn0]
  · intro d hd hnot
    rw [entry_sum (mem_Icc.mp hd).1 U V (show value b z = n from rfl) hu]
    exact ite_eq_right fun hh => hnot (Nat.mem_divisors.mpr ⟨hh, hn0⟩)

def row (b : ℕ) (X θ : ℝ) (q c d r : ℕ) := ∑ z ∈ primitive b X q c,
  entry b (smallCut X θ) (largeCut X) d r z

lemma second_rows {b : ℕ} (hb : 1 ≤ b) (X θ : ℝ) (q c : ℕ) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ)) : second b X θ q c =
    ∑ d ∈ Icc 1 ⌊X⌋₊, ∑ r ∈ roots b d, row b X θ q c d r := by
  rw [second]
  calc
    _ = ∑ z ∈ primitive b X q c, ∑ d ∈ Icc 1 ⌊X⌋₊, ∑ r ∈ roots b d,
        entry b (smallCut X θ) (largeCut X) d r z := by
      refine sum_congr rfl fun z hz => ?_
      have hu := primitive_coprime hb hbx hz
      obtain ⟨hr, _, _⟩ := mem_filter.mp hz
      rw [typeII_roots (box_value hb (mem_filter.mp hr).1) hu]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

def rowCost (b : ℕ) (X θ : ℝ) (c : ℕ → ℕ) (d r : ℕ) :=
  ∑ q ∈ unitModuli X θ c, |row b X θ q (c q) d r|

def rowEnergy (b : ℕ) (X θ : ℝ) (c : ℕ → ℕ) (T : ℕ) :=
  ∑ d ∈ Icc T (2 * T), ∑ r ∈ roots b d, rowCost b X θ c d r ^ 2

def RowSaving (θ E : ℝ) (S : ℕ → Prop) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
  ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ c : ℕ → ℕ, ∀ T : ℕ, 1 ≤ T → T ≤ ⌊X⌋₊ →
    (T : ℝ) * rowEnergy b X θ c T ≤ (X / Real.log X ^ j) ^ 2

lemma root_mass {b T : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ T) :
    (∑ d ∈ Icc T (2 * T), ((roots b d).card : ℝ)) ≤ 20 * b * T := by
  let : NeZero b := ⟨by omega⟩
  let U := (Icc T (2 * T)).sigma (roots b)
  let proj : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.1, p.2)
  have hinj : Function.Injective proj := by
    rintro ⟨d, r⟩ ⟨e, s⟩ he
    simp only [proj, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  have heq : ((U.image proj).card : ℝ) = ∑ d ∈ Icc T (2 * T), ((roots b d).card : ℝ) := by
    rw [card_image_of_injOn hinj.injOn, card_sigma, Nat.cast_sum]
  rw [← heq]
  have hm : ∀ p ∈ U.image proj, p.1 % b ∈ range b := fun p _ => mem_range.mpr (Nat.mod_lt _ hb)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine le_trans (b := ∑ _color ∈ range b, 20 * (T : ℝ)) (sum_le_sum ?_) (by
    rw [sum_const, nsmul_eq_mul, card_range]; exact le_of_eq (by ring))
  intro color _
  refine RootBlock.card (β := b) (color := color) (q := 1) ht ?_
  intro p hp
  obtain ⟨hp, hc⟩ := mem_filter.mp hp
  obtain ⟨⟨d, r⟩, hu, rfl⟩ := mem_image.mp hp
  obtain ⟨hd, hr⟩ := mem_sigma.mp hu
  refine ⟨hd, ((root_iff _ _).mp hr).1, ?_, hc⟩
  change d ∣ b * (1 * r) ^ 2 + 1
  rw [one_mul, add_comm, Nat.dvd_iff_mod_eq_zero]
  simpa [form] using (mem_filter.mp hr).2

lemma row_block {b T : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ T) {X θ : ℝ} {c : ℕ → ℕ}
    {B : ℝ} (hB : 0 ≤ B) (he : (T : ℝ) * rowEnergy b X θ c T ≤ B ^ 2) :
    (∑ d ∈ Icc T (2 * T), ∑ r ∈ roots b d, rowCost b X θ c d r) ≤ 20 * b * B := by
  let S := (Icc T (2 * T)).sigma (roots b)
  have hc : (S.card : ℝ) ≤ 20 * b * T := by
    simpa only [S, card_sigma, Nat.cast_sum] using root_mass hb ht
  have hs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p => rowCost b X θ c p.1 p.2)
  rw [sum_sigma, sum_sigma] at hs
  have hp : 0 ≤ rowEnergy b X θ c T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hb1 : 1 ≤ 20 * (b : ℝ) := by linarith [(Nat.one_le_cast.mpr hb : (1 : ℝ) ≤ b)]
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ((mul_le_mul_of_nonneg_right hc hp).trans ?_)
  rw [mul_assoc (20 * (b : ℝ)), mul_pow]
  exact mul_le_mul (le_self_pow₀ hb1 (by decide : 2 ≠ 0)) he (by positivity) (by positivity)

lemma dyadic_sum {N : ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ T : ℕ, 1 ≤ T → T ≤ N → ∑ d ∈ Icc T (2 * T), f d ≤ B) :
    ∑ d ∈ Icc 1 N, f d ≤ ((Nat.log 2 N : ℝ) + 1) * B := by
  have hi (k : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 N) (ht : ∀ d ∈ S, d < 2 ^ k) :
      ∑ d ∈ S, f d ≤ k * B := by
    induction k generalizing S with
    | zero =>
      have hempty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun d hd =>
        (ht d hd).not_ge (by simpa using (mem_Icc.mp (hs hd)).1)
      simp [hempty]
    | succ k ih =>
      rw [← sum_filter_add_sum_filter_not S (fun d => d < 2 ^ k), Nat.cast_succ, add_mul, one_mul]
      refine add_le_add (ih _ (Subset.trans (filter_subset _ _) hs) fun d hd => (mem_filter.mp hd).2) ?_
      rcases le_or_gt (2 ^ k) N with hle | hgt
      · refine (sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hf d)).trans (h _ (by exact Nat.one_le_pow k 2 (by decide)) hle)
        intro d hd
        obtain ⟨hd, hn⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨le_of_not_gt hn, by simpa only [pow_succ'] using (ht d hd).le⟩
      · refine le_trans (le_of_eq (sum_eq_zero fun d hd => ?_)) hb
        obtain ⟨hd, hn⟩ := mem_filter.mp hd
        exact (hn ((mem_Icc.mp (hs hd)).2.trans_lt hgt)).elim
  simpa using hi (Nat.log 2 N + 1) _ (Subset.refl (Icc 1 N)) (fun d hd =>
    (mem_Icc.mp hd).2.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N))

theorem second_estimate {θ E : ℝ} {S : ℕ → Prop} (h : RowSaving θ E S) : SecondSaving θ E S := by
  intro j
  let k := ⌈E⌉₊
  filter_upwards [eventually_ge_atTop 1, log_large 60, h (k + 2 + j), small_bound E] with X hx hl he hs
  intro b hb hbx hS c
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hb' : (b : ℝ) ≤ Real.log X ^ k := hbx.trans (by
    simpa only [k, Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ Real.log X) (Nat.le_ceil E))
  let N := ⌊X⌋₊
  have hn : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hlog : (Nat.log 2 N : ℝ) + 1 ≤ 3 * Real.log X := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ X := le_trans
      (by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)) (Nat.floor_le hx'.le)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ∑ d ∈ Icc 1 N, ∑ r ∈ roots b d, |row b X θ q (c q) d r| := by
      refine sum_le_sum fun q _ => ?_
      rw [second_rows (by omega : 1 ≤ b) _ _ _ _ (hs b hbx)]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ = ∑ d ∈ Icc 1 N, ∑ r ∈ roots b d, rowCost b X θ c d r := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ((Nat.log 2 N : ℝ) + 1) * (20 * b * (X / Real.log X ^ (k + 2 + j))) := by
      refine dyadic_sum _ (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (by positivity) ?_
      exact fun T ht htN => row_block (by omega : 1 ≤ b) ht (by positivity) (he b hb hbx hS c T ht htN)
    _ ≤ 3 * Real.log X * (20 * Real.log X ^ k * (X / Real.log X ^ (k + 2 + j))) := by gcongr
    _ = 60 * (X / Real.log X ^ (1 + j)) := by
      rw [pow_add, pow_add, pow_add, pow_one]; field_simp; ring
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
