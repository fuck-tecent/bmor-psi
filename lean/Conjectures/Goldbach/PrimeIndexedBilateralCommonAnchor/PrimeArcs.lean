import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Comparison

open Finset
namespace BilateralAnchor
noncomputable section

def primeDFT (N M L : ℕ) [NeZero L] : ℝ :=
  ∑ t ∈ range (N / H N + 1), blockError N L (roughWeight M) t

end
end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- All divisor periods in the truncated sieve are separated from resonance. -/
def Far (M k : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) (δ : ℝ) : Prop :=
  ∀ T ∈ (primesTo M).powerset, T.card ≤ k →
    δ ≤ ‖1 - ZMod.stdAddChar (((∏ p ∈ T, p : ℕ) : ZMod L) * r)‖

theorem far_neg (M k : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) (δ : ℝ) :
    Far M k (-r) δ ↔ Far M k r δ := by
  have h (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
    simpa only [map_sub, map_one] using Complex.norm_conj (1 - z)
  simp only [Far, mul_neg, AddChar.map_neg_eq_conj, h]

private theorem arc_geom {L : ℕ} [NeZero L] (r : ZMod L) (δ : ℝ)
    (hd : 0 < δ) (hf : δ ≤ ‖1 - ZMod.stdAddChar r‖) (u v : ℕ) :
    ‖∑ n ∈ Ico u v, ZMod.stdAddChar r ^ n‖ ≤ 2 / δ := by
  by_cases huv : u ≤ v
  · have hχ : ‖ZMod.stdAddChar r‖ = 1 := Circle.norm_coe _
    rw [norm_sub_rev] at hf
    rw [le_div_iff₀ hd]
    refine (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans ?_
    rw [← norm_mul, geom_sum_Ico_mul _ huv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, hχ, one_pow, one_pow]
    norm_num
  · rw [Ico_eq_empty_of_le (le_of_not_ge huv), sum_empty, norm_zero]
    positivity

theorem far_divisor {L : ℕ} [NeZero L] (r : ZMod L) (δ : ℝ)
    (hd : 0 < δ) (d : ℕ) (hd' : 0 < d)
    (hf : δ ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖) (a b : ℕ) :
    ‖∑ n ∈ (Icc a b).filter (fun n => d ∣ n), ZMod.stdAddChar ((n : ZMod L) * r)‖ ≤
      2 / δ := by
  let u := (a + d - 1) / d
  let v := b / d + 1
  have hmem (n : ℕ) : n ∈ Ico u v ↔ n * d ∈ Icc a b := by
    unfold u v
    rw [mem_Ico, mem_Icc, ← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul hd', Nat.succ_mul, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd']
    omega
  refine le_trans (le_of_eq (congrArg norm ?_)) (arc_geom _ δ hd hf u v)
  symm
  apply sum_nbij' (fun n => n * d) (fun n => n / d)
  · intro n hn
    exact mem_filter.mpr ⟨(hmem n).mp hn, dvd_mul_left d n⟩
  · intro n hn
    rw [hmem, Nat.div_mul_cancel (mem_filter.mp hn).2]
    exact (mem_filter.mp hn).1
  · exact fun n _ => Nat.mul_div_cancel _ hd'
  · exact fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  · intro n _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- On a separated frequency each divisor contributes a bounded geometric sum,
independently of the length and position of the interval. -/
theorem far_trunc (M k : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) (δ : ℝ) (hM : 3 ≤ M)
    (hd : 0 < δ) (hf : Far M k r δ) (a b : ℕ) :
    ‖∑ n ∈ Icc a b, (truncWeight M k n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * r)‖ ≤
      (M : ℝ) ^ k * scaleM M * (2 / δ) := by
  let S := (primesTo M).powerset.filter (fun T => T.card ≤ k)
  let D := fun T : Finset ℕ => ∏ p ∈ T, p
  let χ := fun n : ℕ => ZMod.stdAddChar ((n : ZMod L) * r)
  have hexp :
      (∑ n ∈ Icc a b, (truncWeight M k n : ℂ) * χ n) =
        ∑ T ∈ S, (scaleM M : ℂ) * (-1 : ℂ) ^ T.card *
          ∑ n ∈ (Icc a b).filter (fun n => D T ∣ n), χ n := by
    simp only [truncWeight, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, mul_sum, sum_mul, S, D]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp [mul_assoc]
  rw [hexp]
  have hscale : 0 ≤ scaleM M := zero_le_one.trans (scaleM_bound M hM).1
  have hs : (S.card : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast subset_bound M k hM
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ S, scaleM M * (2 / δ) := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hsub, hcard⟩ := mem_filter.mp hT
      have hp : 0 < D T :=
        prod_pos fun p h => (mem_filter.mp (mem_powerset.mp hsub h)).2.pos
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale,
        norm_pow, norm_neg, norm_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (far_divisor r δ hd (D T) hp (hf T hsub hcard) a b) hscale
    _ = (S.card : ℝ) * (scaleM M * (2 / δ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def outerWindow (N L t : ℕ) :=
  Icc (t * H N - 12 * H N) (min N (t * H N + L))

noncomputable def innerWindow (N t : ℕ) :=
  Icc (N - (t * H N + H N)) (N - t * H N)

private theorem dft_reindex_bound {L : ℕ} [NeZero L] (r q c : ZMod L)
    (F : ZMod L → ℝ) (f : ℕ → ℝ) (B : ℝ) (S : Finset ℕ) (code : ℕ → ZMod L)
    (hinj : Set.InjOn code S) (hoff : ∀ z ∉ S.image code, F z = 0)
    (hon : ∀ n ∈ S, F (code n) = f n)
    (hphase : ∀ n ∈ S, -(code n * r) = c + (n : ZMod L) * q)
    (hB : 0 ≤ B)
    (hb : ‖∑ n ∈ S, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * q)‖ ≤ B) :
    ‖ZMod.dft (fun z => (F z : ℂ)) r‖ ≤ B := by
  rw [ZMod.dft_apply, ← sum_subset (subset_univ (S.image code)) (by
    intro z _ hz
    simp [hoff z hz]), sum_image hinj]
  by_cases h : S.Nonempty
  · have he :
        (∑ n ∈ S, ZMod.stdAddChar (-(code n * r)) • (F (code n) : ℂ)) =
        ZMod.stdAddChar c * ∑ n ∈ S, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * q) := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [hon n hn, hphase n hn, AddChar.map_add_eq_mul, smul_eq_mul]
      ring
    rw [he, norm_mul, AddChar.norm_apply, one_mul]
    exact hb
  · simpa [not_nonempty_iff_eq_empty.mp h] using hB

theorem wing_sum_bound (N L t : ℕ) [NeZero L] (r : ZMod L) (f : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (h₀ : f 0 = 0) (hN : f N = 0)
    (hb : ∀ a b, Icc a b ⊆ outerWindow N L t →
      ‖∑ n ∈ Icc a b, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * (-r))‖ ≤ B) :
    ‖ZMod.dft (fun z => (wing N L t f z : ℂ)) r‖ ≤ B := by
  let S := Icc (max 1 (t * H N - 12 * H N)) (min (N - 1) (t * H N + L - 12 * H N - 1))
  let code := fun n : ℕ => ((n + 12 * H N - t * H N : ℕ) : ZMod L)
  have hval (n : ℕ) (hn : n ∈ S) : (code n).val = n + 12 * H N - t * H N := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    exact ZMod.val_natCast_of_lt (by omega)
  have hsub : S ⊆ outerWindow N L t := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine dft_reindex_bound r (-r)
    ((((t * H N : ℕ) : ZMod L) - ((12 * H N : ℕ) : ZMod L)) * r)
    (wing N L t f) f B S code ?_ ?_ ?_ ?_ hB (hb _ _ hsub)
  · intro m hm n hn he
    have hv := congrArg ZMod.val he
    rw [hval m hm, hval n hn] at hv
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    omega
  · intro z hz
    unfold wing
    let x := min N (t * H N + z.val - 12 * H N)
    by_cases h : x = 0
    · change f x = 0
      rw [h, h₀]
    by_cases h' : x = N
    · change f x = 0
      rw [h', hN]
    have hl := z.val_lt
    exfalso
    apply hz
    refine mem_image.mpr ⟨x, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · unfold x at *
      omega
    · unfold x at *
      omega
    · unfold code
      rw [show x + 12 * H N - t * H N = z.val by unfold x at *; omega,
        ZMod.natCast_zmod_val]
  · intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    rw [wing, hval n hn, show min N (t * H N + (n + 12 * H N - t * H N) - 12 * H N) = n
      by omega]
  · intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    unfold code
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    ring

theorem center_sum_bound (N L t : ℕ) [NeZero L] (r : ZMod L) (f : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (_h₀ : f 0 = 0) (_hN : f N = 0)
    (hL : 25 * H N < L) (hh : 36 * H N + 6 ≤ N)
    (hb : ∀ a b, Icc a b ⊆ innerWindow N t →
      ‖∑ n ∈ Icc a b, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * r)‖ ≤ B) :
    ‖ZMod.dft (fun z => (center N L t f z : ℂ)) r‖ ≤ B := by
  let S := Icc (max (N / 3) (N - (t * H N + H N) + 1)) (min (2 * N / 3) (N - t * H N))
  let code := fun n : ℕ => ((N - n - t * H N + 12 * H N : ℕ) : ZMod L)
  have hval (n : ℕ) (hn : n ∈ S) : (code n).val = N - n - t * H N + 12 * H N := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    exact ZMod.val_natCast_of_lt (by omega)
  have hsub : S ⊆ innerWindow N t := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine dft_reindex_bound r r
    ((((t * H N : ℕ) : ZMod L) - N - ((12 * H N : ℕ) : ZMod L)) * r)
    (center N L t f) f B S code ?_ ?_ ?_ ?_ hB (hb _ _ hsub)
  · intro m hm n hn he
    have hv := congrArg ZMod.val he
    rw [hval m hm, hval n hn] at hv
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    omega
  · intro z hz
    unfold center
    apply ite_eq_right
    rintro ⟨hl, hr, hmax, hrow⟩
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hrow
    apply hz
    refine mem_image.mpr ⟨N - (t * H N + z.val - 12 * H N), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold code
    rw [show N - (N - (t * H N + z.val - 12 * H N)) - t * H N + 12 * H N = z.val by omega,
      ZMod.natCast_zmod_val]
  · intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    have hx : t * H N + (code n).val - 12 * H N = N - n := by rw [hval n hn]; omega
    unfold center
    rw [hx, show N - (N - n) = n by omega, hval n hn]
    exact ite_eq_left ⟨by omega, by omega, Nat.sub_le _ _, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
    unfold code
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring

end BilateralAnchor

open Finset
namespace BilateralAnchor
noncomputable section

def windows (N L t : ℕ) := outerWindow N L t ∪ innerWindow N t

private theorem thin_set (h D : ℕ) (s : Finset ℕ) (hh : 1 ≤ h)
    (hp : ∀ i ∈ s, ∀ j ∈ s, j * h ≤ i * h + D * h) :
    s.card ≤ D + 1 := by
  by_cases hn : s.Nonempty
  · let m := s.min' hn
    have hm : m ∈ s := min'_mem _ hn
    have hs : s ⊆ Icc m (m+D) := by
      intro i hi
      exact mem_Icc.mpr ⟨min'_le s _ hi,
        Nat.le_of_mul_le_mul_right (by rw [add_mul]; exact hp _ hm _ hi) hh⟩
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem window_overlap (N L u : ℕ) (hL : L ≤ 50 * H N) (hh : 1 ≤ H N) :
    ((range (N / H N + 1)).filter fun t => u ∈ windows N L t).card ≤ 65 := by
  let s := range (N / H N + 1)
  have he : (s.filter fun t => u ∈ windows N L t) =
      (s.filter fun t => u ∈ outerWindow N L t) ∪ (s.filter fun t => u ∈ innerWindow N t) := by
    ext
    simp only [windows, mem_union, mem_filter]
    tauto
  rw [he]
  refine (card_union_le _ _).trans (Nat.add_le_add
    (thin_set (H N) 62 _ hh ?_) (thin_set (H N) 1 _ hh ?_))
  · intro i hi j hj
    have hi' := (mem_Icc.mp (mem_filter.mp hi).2).2
    have hj' := (mem_Icc.mp (mem_filter.mp hj).2).1
    omega
  · intro i hi j hj
    have hi' := (mem_Icc.mp (mem_filter.mp hi).2).1
    have hj' := (mem_Icc.mp (mem_filter.mp hj).2).2
    have ht : j ≤ N / H N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
    have hu := (Nat.le_div_iff_mul_le hh).mp ht
    omega

theorem sum_windows (N L : ℕ) (hL : L ≤ 50 * H N) (hh : 1 ≤ H N)
    (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ t ∈ range (N / H N + 1), ∑ u ∈ windows N L t, f u ≤
      65 * ∑ u ∈ Icc 0 N, f u := by
  have he (t : ℕ) : (∑ u ∈ windows N L t, f u) =
      ∑ u ∈ Icc 0 N, if u ∈ windows N L t then f u else 0 := by
    rw [← sum_filter]
    congr 1
    ext u
    simp only [mem_filter, windows, mem_union, outerWindow, innerWindow, mem_Icc]
    omega
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_overlap N L u hL hh) (hf _)

end
end BilateralAnchor

open Finset
namespace BilateralAnchor
noncomputable section

def arcSum {L : ℕ} [NeZero L] (r : ZMod L) (f : ℕ → ℝ) (a b : ℕ) : ℂ :=
  ∑ n ∈ Icc a b, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * r)

theorem arcSum_sub {L : ℕ} [NeZero L] (r : ZMod L) (f g : ℕ → ℝ) (a b : ℕ) :
    arcSum r (fun n => f n - g n) a b = arcSum r f a b - arcSum r g a b := by
  simp only [arcSum, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem arcSum_le {L : ℕ} [NeZero L] (r : ZMod L) (f : ℕ → ℝ)
    (a b : ℕ) (S : Finset ℕ) (h : Icc a b ⊆ S) :
    ‖arcSum r f a b‖ ≤ ∑ n ∈ S, |f n| := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg (f _))
  refine sum_le_sum fun n _ => ?_
  simp

theorem zero_ends (N M : ℕ) (hn : 4 ≤ N) (he : Even N) (hM : 3 ≤ M) :
    w 0 - roughWeight M 0 = 0 ∧ w N - roughWeight M N = 0 := by
  have h2 : 2 ∈ primesTo M := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩, Nat.prime_two⟩
  have hz (n : ℕ) (hd : 2 ∣ n) : roughWeight M n = 0 := by
    exact ite_eq_right fun h => h 2 h2 ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
  have hd := even_iff_two_dvd.mp he
  have hnp : ¬ N.Prime := fun hp => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  rw [hz 0 (dvd_zero _), hz N hd]
  simp [w, hnp]

theorem block_from_intervals (N L M t : ℕ) [NeZero L] (hL : 25 * H N < L)
    (hh : 36 * H N + 6 ≤ N) (he : Even N) (hM : 3 ≤ M)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ (r : ZMod L) (a b : ℕ), Icc a b ⊆ windows N L t →
      ‖arcSum r (fun n => w n - roughWeight M n) a b‖ ≤ B) :
    blockError N L (roughWeight M) t ≤ B := by
  obtain ⟨h₀,hN⟩ := zero_ends N M (by omega) he hM
  let f := fun n => w n - roughWeight M n
  have hw (z : ZMod L) : wing N L t w z - wing N L t (roughWeight M) z =
      wing N L t f z := rfl
  have hc (z : ZMod L) : center N L t w z - center N L t (roughWeight M) z =
      center N L t f z := by
    unfold center
    split <;> simp [f]
  unfold blockError
  simp_rw [hw, hc]
  refine sup'_le _ _ (fun r _ => max_le ?_ ?_)
  · exact center_sum_bound N L t r f B hB h₀ hN hL hh
      (fun a b hs => h r a b (hs.trans subset_union_right))
  · exact wing_sum_bound N L t r f B hB h₀ hN
      (fun a b hs => h (-r) a b (hs.trans subset_union_left))

/-- Separate the prime minor arcs, the major arc discrepancy, and the
two explicit sieve errors. -/
theorem split_arcs (N L M k : ℕ) [NeZero L] (hL : 25 * H N < L) (hu : L ≤ 50 * H N)
    (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (he : Even N) (hM : 3 ≤ M)
    (δ : ℝ) (hδ : 0 < δ)
    (F G : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t) (hG : ∀ t, 0 ≤ G t)
    (hf : ∀ t ∈ range (N / H N + 1), ∀ (r : ZMod L), Far M k r δ →
      ∀ a b, Icc a b ⊆ windows N L t → ‖arcSum r w a b‖ ≤ F t)
    (hg : ∀ t ∈ range (N / H N + 1), ∀ (r : ZMod L), ¬ Far M k r δ →
      ∀ a b, Icc a b ⊆ windows N L t →
        ‖arcSum r (fun n => w n - truncWeight M k n) a b‖ ≤ G t) :
    primeDFT N M L ≤
      (∑ t ∈ range (N / H N + 1), F t) + (∑ t ∈ range (N / H N + 1), G t) +
      ((N / H N + 1 : ℕ) : ℝ) * ((M : ℝ)^k * scaleM M * (2/δ)) +
      65 * ∑ n ∈ Icc 0 N, |roughWeight M n - truncWeight M k n| := by
  let K := (M : ℝ)^k * scaleM M * (2 / δ)
  let e := fun n => roughWeight M n - truncWeight M k n
  have hK : 0 ≤ K := by
    have := (scaleM_bound M hM).1
    unfold K
    have : 0 ≤ scaleM M := by linarith
    positivity
  have h₁ (t) (ht : t ∈ range (N / H N + 1)) :
      blockError N L (roughWeight M) t ≤ F t + G t + K + ∑ n ∈ windows N L t, |e n| := by
    have hf₀ := hF t
    have hg₀ := hG t
    apply block_from_intervals N L M t hL hn he hM _ (by positivity)
    intro r a b hs
    have heq : arcSum r (fun n => w n - roughWeight M n) a b =
        arcSum r (fun n => w n - truncWeight M k n) a b - arcSum r e a b := by
      simp only [e, arcSum_sub]
      abel
    rw [heq]
    refine (norm_sub_le ..).trans (add_le_add ?_ (arcSum_le r e a b _ hs))
    by_cases h : Far M k r δ
    · rw [arcSum_sub]
      exact (norm_sub_le ..).trans (add_le_add
        ((hf t ht r h a b hs).trans (le_add_of_nonneg_right hg₀))
        (far_trunc M k r δ hM hδ h a b))
    · exact (hg t ht r h a b hs).trans (by linarith)
  refine (sum_le_sum h₁).trans ?_
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact add_le_add le_rfl (sum_windows N L hu hh (fun n => |e n|) (fun _ => abs_nonneg _))

end
end BilateralAnchor

open Finset

namespace BilateralAnchor

def past (N j m : ℕ) := Icc (m + 1 - j) (min m N)

private theorem past_eq_shifts (N j m : ℕ) (hm : m ≤ N) (f : ℕ → ℝ) :
    (∑ n ∈ past N j m, f n) = ∑ i ∈ range j, if i ≤ m then f (m - i) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => m - i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi', hi''⟩ := mem_filter.mp hi
    have := mem_range.mp hi'
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi k hk e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hk).2
    omega
  · intro n hn
    obtain ⟨hl, hr⟩ := mem_Icc.mp hn
    exact ⟨m - n, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩

private theorem smooth_translate (N j a b i : ℕ) (hi : i ≤ j) (hb : b ≤ N)
    (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ n ≤ N, |f n| ≤ B) :
    |(∑ n ∈ Icc a b, f n) - (∑ m ∈ Icc a b, if i ≤ m then f (m - i) else 0)| ≤
      2 * (j : ℝ) * B := by
  let S := Icc a b
  let T := Ico (a - i) (b + 1 - i)
  have he : (∑ m ∈ S, if i ≤ m then f (m - i) else 0) = ∑ n ∈ T, f n := by
    rw [← sum_filter]
    refine sum_bij (fun m _ => m - i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      obtain ⟨hm', hm''⟩ := mem_filter.mp hm
      obtain ⟨hl, hr⟩ := mem_Icc.mp hm'
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro m hm n hn e
      have := (mem_filter.mp hm).2
      have := (mem_filter.mp hn).2
      omega
    · intro n hn
      obtain ⟨hl, hr⟩ := mem_Ico.mp hn
      exact ⟨n + i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hend (U : Finset ℕ) (x : ℕ) (hu : U ⊆ Ico (x - i) x) (hn : ∀ n ∈ U, n ≤ N) :
      |∑ n ∈ U, f n| ≤ (j : ℝ) * B := by
    have hcard : U.card ≤ j := by
      refine (card_le_card hu).trans ?_
      rw [Nat.card_Ico]
      omega
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul U (fun n => |f n|) B (fun n hn' => hf n (hn n hn'))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have hr : |∑ n ∈ S \ T, f n| ≤ (j : ℝ) * B := by
    apply hend (S \ T) (b + 1)
    · intro n hn
      simp only [S, T, mem_sdiff, mem_Icc, mem_Ico] at hn
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro n hn
      exact (mem_Icc.mp (mem_sdiff.mp hn).1).2.trans hb
  have hl : |∑ n ∈ T \ S, f n| ≤ (j : ℝ) * B := by
    apply hend (T \ S) a
    · intro n hn
      simp only [S, T, mem_sdiff, mem_Icc, mem_Ico] at hn
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro n hn
      have := (mem_Ico.mp (mem_sdiff.mp hn).1).2
      omega
  change |(∑ n ∈ S, f n) - (∑ m ∈ S, if i ≤ m then f (m - i) else 0)| ≤ _
  rw [he, ← sum_sdiff_sub_sum_sdiff]
  exact (abs_sub _ _).trans ((add_le_add hr hl).trans (le_of_eq (by ring)))

/-- A running sum averaged over the selected interval has a loss only at its two ends. -/
theorem smooth_bound (N j a b : ℕ) (hj : 0 < j) (hb : b ≤ N)
    (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ n ≤ N, |f n| ≤ B) :
    |∑ n ∈ Icc a b, f n| ≤ (∑ m ∈ Icc a b, |∑ n ∈ past N j m, f n|) / (j : ℝ) +
      2 * j * B := by
  let X := ∑ n ∈ Icc a b, f n
  let Y := fun m => ∑ n ∈ past N j m, f n
  let Z := fun i => ∑ m ∈ Icc a b, if i ≤ m then f (m - i) else 0
  have hsum : (∑ m ∈ Icc a b, Y m) = ∑ i ∈ range j, Z i := by
    unfold Z
    rw [sum_comm (s := range j)]
    exact sum_congr rfl fun m hm => past_eq_shifts N j m ((mem_Icc.mp hm).2.trans hb) f
  have herr : |(j : ℝ) * X - ∑ m ∈ Icc a b, Y m| ≤ (j : ℝ) * (2 * j * B) := by
    rw [hsum, show (j : ℝ) * X = ∑ _i ∈ range j, X by simp [nsmul_eq_mul], ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range j, 2 * (j : ℝ) * B := sum_le_sum fun i hi =>
        smooth_translate N j a b i (mem_range.mp hi).le hb f B hB hf
      _ = _ := by simp [nsmul_eq_mul]
  have hpos : (0 : ℝ) < j := by exact_mod_cast hj
  have htotal : (j : ℝ) * |X| ≤ (∑ m ∈ Icc a b, |Y m|) + (j : ℝ) * (2 * j * B) := by
    calc
      _ = |(j : ℝ) * X| := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ |∑ m ∈ Icc a b, Y m| + |(j : ℝ) * X - ∑ m ∈ Icc a b, Y m| := by
        simpa using abs_add_le (∑ m ∈ Icc a b, Y m) ((j : ℝ) * X - ∑ m ∈ Icc a b, Y m)
      _ ≤ _ := add_le_add (abs_sum_le_sum_abs _ _) herr
  change |X| ≤ (∑ m ∈ Icc a b, |Y m|) / (j : ℝ) + 2 * j * B
  rw [← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith only [htotal]

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def apCost (N L D j t : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 D, ∑ y ∈ (range d).filter (fun y => y.Coprime d),
    (∑ m ∈ windows N L t, |(∑ n ∈ past N j m with n % d = y, w n) -
      ((past N j m).card : ℝ) / d.totient|) / (j : ℝ)) +
    2 * j * (Real.log N + 1)

theorem apCost_nonneg (N L D j t : ℕ) : 0 ≤ apCost N L D j t := by
  unfold apCost
  refine add_nonneg (sum_nonneg fun d _ => sum_nonneg fun y _ => ?_) (by positivity)
  exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- A single cost for the two block windows controls every subinterval and
every reduced residue class with modulus at most D. -/
theorem apCost_spec (N L D j t d y a b : ℕ) (hn : 2 ≤ N) (hj : 0 < j)
    (hd : d ∈ Icc 1 D) (hy : y < d) (hc : y.Coprime d)
    (hab : Icc a b ⊆ windows N L t) :
    |(∑ n ∈ Icc a b with n % d = y, w n) - ((Icc a b).card : ℝ) / d.totient| ≤
      apCost N L D j t := by
  by_cases h : a ≤ b
  swap
  · simpa [Icc_eq_empty_of_lt (by omega : b < a)] using apCost_nonneg N L D j t
  have hb : b ≤ N := by
    rcases mem_union.mp (hab (right_mem_Icc.mpr h)) with ho | hi
    · exact (mem_Icc.mp ho).2.trans (min_le_left _ _)
    · exact (mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
  let f := fun n : ℕ => (if n % d = y then w n else 0) - 1 / (d.totient : ℝ)
  have hphi : (1 : ℝ) ≤ d.totient := by
    exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (mem_Icc.mp hd).1)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hf (n : ℕ) (hn' : n ≤ N) : |f n| ≤ Real.log N + 1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split
      next =>
        rw [abs_of_nonneg (w_nonneg n)]
        unfold w
        split
        next hp => exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn')
        next => exact hlog
      next => simpa using hlog
    · rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hphi |>.trans (by norm_num)
  have he (U : Finset ℕ) :
      (∑ n ∈ U, f n) = (∑ n ∈ U with n % d = y, w n) - (U.card : ℝ) / d.totient := by
    unfold f
    rw [sum_sub_distrib, sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  let C := fun q v : ℕ => (∑ m ∈ windows N L t,
    |(∑ n ∈ past N j m with n % q = v, w n) - ((past N j m).card : ℝ) / q.totient|) / (j : ℝ)
  have hC (q v : ℕ) : 0 ≤ C q v :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  rw [← he]
  refine (smooth_bound N j a b hj hb f (Real.log N + 1) (by positivity) hf).trans ?_
  unfold apCost
  refine add_le_add_left ?_ _
  calc
    _ ≤ C d y := by
      simp_rw [he]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hab (fun _ _ _ => abs_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ ∑ v ∈ (range d).filter (fun v => v.Coprime d), C d v :=
      single_le_sum (fun v _ => hC d v) (mem_filter.mpr ⟨mem_range.mpr hy, hc⟩)
    _ ≤ ∑ q ∈ Icc 1 D, ∑ v ∈ (range q).filter (fun v => v.Coprime q), C q v :=
      single_le_sum (fun q _ => sum_nonneg fun v _ => hC q v) hd

end BilateralAnchor

open Finset
namespace BilateralAnchor
noncomputable section

open Classical in
/-- The non-normalized character error, with the main term on the principal character. -/
def arcWinErr {d : ℕ} (a : ℕ → ℝ) (χ : DirichletCharacter ℂ d) (I : Finset ℕ) : ℂ :=
  (∑ v ∈ I, (a v : ℂ) * χ (v : ZMod d)) - (if χ = 1 then (I.card : ℂ) else 0)

open Classical in
private theorem arc_projection {d : ℕ} [NeZero d] (a : ℕ → ℝ) (I : Finset ℕ)
    (y : ℕ) (hy : y < d) (hc : y.Coprime d) :
    (((∑ v ∈ I.filter (fun v => v % d = y), a v) -
      (I.card : ℝ) / (d.totient : ℝ) : ℝ) : ℂ) =
      (∑ χ : DirichletCharacter ℂ d, χ (y : ZMod d)⁻¹ * arcWinErr a χ I) / d.totient := by
  have hu : IsUnit (y : ZMod d) := (ZMod.isUnit_iff_coprime y d).mpr hc
  have hi : IsUnit (y : ZMod d)⁻¹ :=
    isUnit_of_dvd_one ⟨(y : ZMod d), (ZMod.inv_mul_of_unit _ hu).symm⟩
  have hp : (d.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hsum : (∑ χ : DirichletCharacter ℂ d, χ (y : ZMod d)⁻¹ *
      ∑ v ∈ I, (a v : ℂ) * χ (v : ZMod d)) =
      (∑ v ∈ I.filter (fun v => v % d = y), (a v : ℂ)) * (d.totient : ℂ) := by
    simp only [mul_sum]
    rw [sum_comm, sum_filter, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    have hswap (χ : DirichletCharacter ℂ d) :
        χ (y : ZMod d)⁻¹ * ((a v : ℂ) * χ (v : ZMod d)) =
          (a v : ℂ) * (χ (y : ZMod d)⁻¹ * χ (v : ZMod d)) := mul_left_comm _ _ _
    simp_rw [hswap]
    rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hy, eq_comm (a := y)]
    split_ifs <;> simp
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  simp only [arcWinErr, mul_sub, sum_sub_distrib, hsum]
  rw [sub_div, mul_div_cancel_right₀ _ hp,
    sum_eq_single_of_mem (1 : DirichletCharacter ℂ d) (mem_univ _)]
  · simp [MulChar.one_apply hi]
  · intro χ _ hχ
    simp [hχ]

private theorem arc_single_window {d : ℕ} [NeZero d] (a : ℕ → ℝ) (I : Finset ℕ)
    (y : ℕ) (hy : y < d) (hc : y.Coprime d) :
    |(∑ v ∈ I.filter (fun v => v % d = y), a v) - (I.card : ℝ) / (d.totient : ℝ)| ^ 2 ≤
      (∑ χ : DirichletCharacter ℂ d, ‖arcWinErr a χ I‖ ^ 2) / d.totient := by
  have hn : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  rw [← Real.norm_eq_abs, ← Complex.norm_real, arc_projection a I y hy hc,
    norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((∑ χ : DirichletCharacter ℂ d, ‖arcWinErr a χ I‖) / (d.totient : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    _ ≤ _ := by
      simpa only [hn] using (sum_div_card_sq_le_sum_sq_div_card
        (s := univ) (f := fun χ : DirichletCharacter ℂ d => ‖arcWinErr a χ I‖))

/-- A common mean-square bound for the characters gives the same bound
on each reduced residue class over the entire family of windows. -/
theorem ms_residue {d : ℕ} [NeZero d] (a : ℕ → ℝ) (S : Finset ℕ)
    (J : ℕ → Finset ℕ) (B : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ d, (∑ m ∈ S, ‖arcWinErr a χ (J m)‖ ^ 2) ≤ B)
    (y : ℕ) (hy : y < d) (hc : y.Coprime d) :
    (∑ m ∈ S, |(∑ v ∈ (J m).filter (fun v => v % d = y), a v) -
      ((J m).card : ℝ) / (d.totient : ℝ)| ^ 2) ≤ B := by
  have hp : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  refine (sum_le_sum (fun m _ => arc_single_window a (J m) y hy hc)).trans ?_
  rw [← sum_div, sum_comm, div_le_iff₀ hp]
  refine (sum_le_sum (fun χ _ => h χ)).trans_eq ?_
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul, mul_comm]

theorem ms_prime_residue (a : ℕ → ℝ)
    (hms : ∃ C : ℝ, 0 < C ∧ ∀ (n d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      2 ≤ n → d ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ range (n + 1 + h),
        ‖arcWinErr a χ (Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
        C * (n : ℝ) * h * (Real.log n) ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d h y : ℕ), 2 ≤ n → d ≤ n → 1 ≤ h → h ≤ n →
      y < d → y.Coprime d →
      (∑ m ∈ range (n + 1 + h),
        |(∑ v ∈ (Icc (m + 1 - h) (min m n)).filter (fun v => v % d = y), a v) -
          ((Icc (m + 1 - h) (min m n)).card : ℝ) / (d.totient : ℝ)| ^ 2) ≤
        C * (n : ℝ) * h * (Real.log n) ^ 4 := by
  obtain ⟨C, hC, hm⟩ := hms
  refine ⟨C, hC, ?_⟩
  intro n d h y hn hd hh hhn hy hc
  let _ : NeZero d := ⟨by omega⟩
  exact ms_residue (d := d) a (range (n + 1 + h))
    (fun m => Icc (m + 1 - h) (min m n)) _
    (fun χ => hm n d h χ hn hd hh hhn) y hy hc

end
end BilateralAnchor

open Finset

namespace BilateralAnchor

def WindowMS (C : ℝ) : Prop :=
  ∀ (n d h y : ℕ), 2 ≤ n → d ≤ n → 1 ≤ h → h ≤ n → y < d → y.Coprime d →
    (∑ m ∈ range (n + 1 + h),
      |(∑ v ∈ (Icc (m + 1 - h) (min m n)).filter (fun v => v % d = y), w v) -
        ((Icc (m + 1 - h) (min m n)).card : ℝ) / (d.totient : ℝ)| ^ 2) ≤
      C * (n : ℝ) * h * (Real.log n) ^ 4

private theorem window_first_moment (N L j : ℕ) (hL : L ≤ 50 * H N)
    (hh : 1 ≤ H N) (hn : 2 ≤ N) (hj : 1 ≤ j) (C : ℝ) (hc : 0 < C)
    (E : ℕ → ℝ) (he : ∀ m, 0 ≤ E m)
    (hs : (∑ m ∈ range (N + 1 + j), E m ^ 2) ≤ C * (N : ℝ) * j * (Real.log N)^4) :
    (∑ t ∈ range (N / H N + 1), (∑ m ∈ windows N L t, E m) / (j : ℝ)) ≤
      130 * Real.sqrt C * N * (Real.log N)^2 / Real.sqrt j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h₂ : (∑ m ∈ Icc 0 N, E m ^ 2) ≤ C * (N : ℝ) * j * (Real.log N)^4 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) hs
    intro m hm
    exact mem_range.mpr (by have := (mem_Icc.mp hm).2; omega)
  have h₁ : (∑ _m ∈ Icc 0 N, (1 : ℝ)^2) ≤ 4 * (N : ℝ) := by
    rw [one_pow, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    exact_mod_cast (by omega : N + 1 - 0 ≤ 4 * N)
  have hm : (∑ m ∈ Icc 0 N, E m) ≤ 2 * Real.sqrt C * N * (Real.log N)^2 * Real.sqrt j := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ _m ∈ Icc 0 N, (1 : ℝ)^2) * ∑ m ∈ Icc 0 N, E m ^ 2 := by
        simpa only [one_mul] using sum_mul_sq_le_sq_mul_sq (Icc 0 N) (fun _ => (1 : ℝ)) E
      _ ≤ 4 * (N : ℝ) * (C * N * j * (Real.log N)^4) :=
        mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hj'.le]
        ring
  rw [← sum_div]
  calc
    _ ≤ 65 * (2 * Real.sqrt C * N * (Real.log N)^2 * Real.sqrt j) / (j : ℝ) :=
      div_le_div_of_nonneg_right ((sum_windows N L hL hh E he).trans
        (mul_le_mul_of_nonneg_left hm (by norm_num))) hj'.le
    _ = _ := by
      rw [div_eq_div_iff hj'.ne' (Real.sqrt_pos.mpr hj').ne']
      calc
        _ = 130 * Real.sqrt C * N * (Real.log N)^2 * (Real.sqrt j)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hj'.le]

theorem sum_apCost (N L D j : ℕ) (hL : L ≤ 50 * H N) (hh : 1 ≤ H N)
    (hn : 2 ≤ N) (hD : D ≤ N) (hj : 1 ≤ j) (hj' : j ≤ N)
    (C : ℝ) (hc : 0 < C) (hms : WindowMS C) :
    (∑ t ∈ range (N / H N + 1), apCost N L D j t) ≤
      (D : ℝ)^2 * (130 * Real.sqrt C * N * (Real.log N)^2 / Real.sqrt j) +
        ((N / H N + 1 : ℕ) : ℝ) * (2 * j * (Real.log N + 1)) := by
  let B := 130 * Real.sqrt C * N * (Real.log N)^2 / Real.sqrt j
  have hB : 0 ≤ B := by unfold B; positivity
  unfold apCost
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range]
  refine add_le_add_left ?_ _
  rw [sum_comm]
  calc
    _ ≤ ∑ _d ∈ Icc 1 D, (D : ℝ) * B := by
      refine sum_le_sum fun d hd => ?_
      have hdD := (mem_Icc.mp hd).2
      rw [sum_comm]
      calc
        _ ≤ ∑ _y ∈ (range d).filter (fun y => y.Coprime d), B := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hy', hcop⟩ := mem_filter.mp hy
          exact window_first_moment N L j hL hh hn hj C hc
            (fun m => |(∑ v ∈ past N j m with v % d = y, w v) -
              ((past N j m).card : ℝ) / d.totient|) (fun _ => abs_nonneg _)
            (hms N d j y hn (hdD.trans hD) hj hj' (mem_range.mp hy') hcop)
        _ ≤ (D : ℝ) * B := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hB
          have hcard := (card_filter_le (range d) (fun y => y.Coprime d)).trans
            ((card_range d).le.trans hdD)
          exact_mod_cast hcard
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, sq, mul_assoc]

end BilateralAnchor
