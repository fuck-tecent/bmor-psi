import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part017
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part029

/- Dec12CoarseGap.  -/
section
open Filter Finset HalfGapEuler
namespace PrimeHalfGap
open MovingScale Dispersion.Geometry

noncomputable def gapTerm (w m d : ℕ) : ℝ :=
  (weight d - Wheel.weight w d) * weight (m-d) * weight (m+d)

def CoarseGapUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    ∀ M, X ≤ M → M ≤ 2*X → ∀ B : Finset ℕ, B ⊆ centers M (width X) →
    (∑ m ∈ B, ∑ d ∈ Ioc (width X) (2*width X), gapTerm w m d) ≤ ε*(width X:ℝ)^2

noncomputable def pairedSieve (w X m : ℕ) : ℝ :=
  let z := cutoff 192 X
  triple (Wheel.weight w) (Wheel.weight z) (Wheel.weight z) (width X) m

def MixedUpper : Prop :=
  ∀ w : ℕ, 5 ≤ w → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ M, X ≤ M → ∀ m ∈ centers M (width X),
    pairedSieve w X m ≤ (width X:ℝ)*(localModel X m + 54/(w:ℝ)*Z X m + ε)

theorem gap_split (w X M m : ℕ) :
    count (width X) m = (∑ d ∈ Ioc (width X) (2*width X), gapTerm w m d) +
      fixedGapPairDifference w X M m + pairedSieve w X m := by
  unfold count term fixedGapPairDifference shiftedPairKernel gapTerm pairedSieve triple
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

private theorem pair_l1_on_subset (w : ℕ) (hw : 5 ≤ w) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ M, X ≤ M → M ≤ 2*X → ∀ B : Finset ℕ, B ⊆ centers M (width X) →
      (∑ m ∈ B, fixedGapPairDifference w X M m) ≤ ε*(width X:ℝ)^2 := by
  filter_upwards [fixedGapPair_global w hw (ε^2) (by positivity)] with X hx
  intro M hlo hhi B hb
  let H := width X
  let f := fixedGapPairDifference w X M
  have hcard : (B.card : ℝ) ≤ H := by
    exact_mod_cast (card_le_card hb).trans ((card_filter_le ..).trans (by simp [H]))
  have hsq : ∑ m ∈ B, f m ^ 2 ≤ ε^2 * (H:ℝ)^3 :=
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)).trans (hx M hlo hhi)
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) f
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
  apply le_of_sq_le_sq _ (by positivity)
  exact cs.trans ((mul_le_mul hcard hsq (by positivity) (by positivity)).trans_eq
    (by dsimp only [H]; ring))

theorem frozen_of_coarse (hg : CoarseGapUpper) (hs : MixedUpper) : FrozenHalfGapStatement := by
  apply frozen_iff_center_excess.mpr
  obtain ⟨C,hC,hbound⟩ := Z_window_powers 1
  intro t ht δ hδ
  let ε := δ*t/4
  have he : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨w,hg',hw,hw'⟩ := ((hg ε he).and ((eventually_ge_atTop (5:ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (54*C/ε)))).exists
  have hwp : (0:ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hε : 54/(w:ℝ)*C ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hwp]
    exact (div_le_iff₀ he).mp hw' |>.trans_eq (mul_comm _ _)
  filter_upwards [hg',pair_l1_on_subset w hw ε he,hs w hw ε he,quarter_negligible 1 zero_lt_one,
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with X hgX hpX hsX hq hh hX
  intro H M hlo hhi
  let B := (centers M H).filter (fun m => (H:ℝ)*(localModel X m + t) < count H m)
  have hb : B ⊆ centers M H := filter_subset _ _
  have hcard : (B.card:ℝ) ≤ H := by
    exact_mod_cast (card_le_card hb).trans ((card_filter_le ..).trans (by simp))
  have hz : (∑ m ∈ B, Z X m) ≤ C*H := by
    have h := hbound X M H hhi (width_le hX) (by simpa only [one_mul] using hq)
    simp only [pow_one] at h
    exact (sum_le_sum_of_subset_of_nonneg (hb.trans (filter_subset _ _))
      (fun m _ _ => zero_le_one.trans (one_le_Z X m))).trans h
  have hH : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from hh)
  have row (m : ℕ) (hm : m ∈ B) :
      t*(H:ℝ) ≤ (∑ d ∈ Ioc H (2*H), gapTerm w m d) + fixedGapPairDifference w X M m +
        ((H:ℝ)*(54/(w:ℝ))*Z X m) + ε*(H:ℝ) := by
    have h : (H:ℝ)*(localModel X m + t) < count H m := (mem_filter.mp hm).2
    dsimp only [H] at h ⊢
    rw [gap_split w X M] at h
    linarith only [h,hsX M hlo m (hb hm)]
  have hu := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_right (a:=t*(H:ℝ)) _ (by positivity)
  calc
    _ ≤ _ := hu
    _ ≤ ε*(H:ℝ)^2 + ε*(H:ℝ)^2 + (H:ℝ)*(54/(w:ℝ))*(C*H) + (H:ℝ)*(ε*H) := by
      exact add_le_add (add_le_add (add_le_add (hgX M hlo hhi B hb) (hpX M hlo hhi B hb))
        (mul_le_mul_of_nonneg_left hz (by positivity)))
        (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (H:ℝ))
      dsimp only [ε] at h ⊢
      linarith only [h]

end PrimeHalfGap
end
