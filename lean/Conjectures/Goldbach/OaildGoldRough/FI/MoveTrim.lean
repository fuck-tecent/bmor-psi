import Conjectures.Goldbach.OaildGoldRough.FI.MoveCosts
import Conjectures.Goldbach.OaildGoldRough.FI.MoveRare

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveTrim.lean, Apache-2.0. -/

/-!
# Removing short variables that share a prime with the target

The product of the two variables then has a large common prime with
the target. We use the second moment bound for a restricted product set
from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part010, together with
the row expansion and coefficient bound from Part011 (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

private theorem trim_source {L n : ℕ} {A : ℕ → ℝ} (h : trim L A n ≠ 0) :
    A n ≠ 0 := by
  intro ha
  exact h (by simp [trim, ha])

theorem trim_units (L : ℕ) (A : ℕ → ℝ) : ShortUnits L (trim L A) := by
  intro n hn
  by_contra h
  exact hn (by simp [trim, h])

theorem trim_inside {L : ℕ} {B A : ℕ → ℝ} (h : Inside L B A) :
    Inside L B (trim L A) :=
  fun n m hn hm => h n m (trim_source hn) hm

theorem trim_physical {H P M N : ℕ} {B A : ℕ → ℝ}
    (h : R4Physical H P M N B A) (L : ℕ) : R4Physical H P M N B (trim L A) := by
  refine ⟨h.short, h.order, h.lower, h.upper, h.exponent, h.half, h.left,
    fun n hn => h.right n (trim_source hn),
    fun n m hn => h.inside n m (trim_source hn),
    fun n hn => h.rough n (trim_source hn), h.longWeight, ?_⟩
  intro n
  unfold trim
  split
  · exact h.shortWeight n
  · rw [abs_zero]
    positivity

private def trimModuli (H L Q D R : ℕ) :=
  qBand L Q ×ˢ dBand H L D ×ˢ r4Rs H R

private theorem trimModuli_sub (H L Q D R : ℕ) :
    trimModuli H L Q D R ⊆ r4Moduli H Q D R :=
  product_subset_product (filter_subset _ _)
    (product_subset_product (filter_subset _ _) (Subset.refl _))

private def trimPairs (L M N : ℕ) (A : ℕ → ℝ) :=
  (r4Support L M N).filter (fun p => ¬L.Coprime p.2 ∧ A p.2 ≠ 0)

private theorem trim_rows (H L M N Q D R : ℕ) (B A : ℕ → ℝ)
    (γ ell : ℕ → ℕ → ℂ) :
    moveForm H L Q D R γ ell (r4Rect L M N B A) =
      ∑ p ∈ r4MN M N, ∑ t ∈ trimModuli H L Q D R, r4Entry L B A γ ell p t := by
  rw [sum_comm]
  simp only [moveForm, r4Rect, trimModuli, r4MN, sum_product, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_sum, r3_hbKernel_cast, r4Entry, r4Weight, ablTripleModulus,
    mul_assoc]

private theorem trim_diff (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (hi : Inside L B A)
    (γ ell : ℕ → ℕ → ℂ) :
    moveForm H L Q D R γ ell (r4Rect L M N B A) -
      moveForm H L Q D R γ ell (r4Rect L M N B (trim L A)) =
      ∑ p ∈ trimPairs L M N A, ∑ t ∈ trimModuli H L Q D R, r4Entry L B A γ ell p t := by
  rw [trim_rows, trim_rows, ← sum_sub_distrib, trimPairs, r4Support, filter_filter, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hc : L.Coprime p.2
  · have ht : trim L A p.2 = A p.2 := ite_eq_left hc
    simp [r4Entry, r4Weight, ht, hc]
  by_cases ha : A p.2 = 0
  · simp [r4Entry, r4Weight, trim, ha]
  by_cases hb : B p.1 = 0
  · simp [r4Entry, r4Weight, hb]
  have hin := hi p.2 p.1 ha hb
  simp [r4Entry, r4Weight, trim, hc, ha, hin]

private theorem trim_pair_support {H L M N : ℕ} {A : ℕ → ℝ} (hLH : L ≤ H)
    {p : ℕ × ℕ} (hp : p ∈ trimPairs L M N A) : p ∈ r4Support H M N := by
  obtain ⟨hm, hl⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨hm, hl.trans_le hLH⟩

private theorem trim_pair_mem {H P L M N : ℕ} {B A : ℕ → ℝ} (h : R4Physical H P M N B A)
    (hLH : L ≤ H) {p : ℕ × ℕ} (hp : p ∈ trimPairs L M N A) :
    p.1 * p.2 ∈ (moveRare H L H).erase L := by
  classical
  have hm := (mem_erase.mp (r4_support_mem (trim_pair_support hLH hp))).2
  obtain ⟨hs, hnc, ha⟩ := mem_filter.mp hp
  obtain ⟨q, hq, hqL, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hl := (mem_filter.mp hs).2
  refine mem_erase.mpr ⟨hl.ne, mem_filter.mpr ⟨hm, q, hq, hqL, ?_, hqn.trans (dvd_mul_left _ _)⟩⟩
  exact lt_of_not_ge fun hle => h.rough p.2 ha q (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hq⟩) hqn

private theorem trim_log_loss {X L Y Z : ℝ} {W a : ℕ} (hX : 0 ≤ X) (hL : 8 ≤ L)
    (hY : 0 ≤ Y) (hy : Y ≤ X / L ^ (1 + 11 * 2 + 2 * W + a * 2))
    (hz : Z ^ 2 ≤ 8 * (1 * L ^ 11) ^ 2 * Y * X * (1 + L) ^ W) :
    Z ≤ X / L ^ a := by
  have hL0 : 0 < L := by linarith
  have hLL : 1 + L ≤ L ^ 2 := by nlinarith
  have hs : Z ^ 2 ≤ (X / L ^ a) ^ 2 := by
    refine hz.trans ?_
    calc
      _ ≤ L * (1 * L ^ 11) ^ 2 * (X / L ^ (1 + 11 * 2 + 2 * W + a * 2)) * X * (L ^ 2) ^ W := by
        gcongr
      _ = _ := by
        rw [pow_add, pow_add L (1 + 11 * 2), pow_add L 1, pow_one,
          pow_mul L 11, pow_mul L 2, pow_mul L a]
        field_simp
  exact le_of_sq_le_sq hs (by positivity)

private def trimLoss (J : ℕ) : ℕ :=
  (2 ^ (4 * (11 + 1)) - 1) + (2 ^ (4 * (J + J + J + 3)) - 1) +
    2 * (2 * 2 ^ (J + J + J + 2))

theorem trim_error (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
      ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A →
      ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
      ‖moveForm H L Q D R γ ell (r4Rect L M N B A) -
        moveForm H L Q D R γ ell (r4Rect L M N B (trim L A))‖ ≤ (H : ℝ) / (Real.log H) ^ a := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  filter_upwards [ht.eventually r4_moduli_mem, hlog.eventually_ge_atTop 8,
    ht.eventually (moveRare_card (1 + 11 * 2 + 2 * trimLoss J + a * 2))]
    with k hmod hlog hrare
  classical
  intro H L _ hH hLH M N B A hp hi Q D R hs γ ell hγ he _
  have hH0 : 0 < H := by unfold H; positivity
  have hL0 : 0 < L := by change H ≤ 2 * L at hH; omega
  let I := (moveRare H L H).erase L
  have hI : I ⊆ (Ioc 0 H).erase L :=
    erase_subset_erase _ (filter_subset _ _)
  have hiCard : (I.card : ℝ) ≤ (H : ℝ) / (Real.log H) ^ (1 + 11 * 2 + 2 * trimLoss J + a * 2) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (hrare L H hL0 hLH)
  have hT (t) (ht : t ∈ trimModuli H L Q D R) : ablTripleModulus t ∈ Ioc 0 H :=
    hmod _ _ _ _ hs t (trimModuli_sub _ _ _ _ _ ht)
  have hbound := abl_dispersion_absolute_mass_sq_le_of_product_set hLH hH0 I hI
    (trimPairs L M N A) (fun _ => trimModuli H L Q D R)
    (fun _ hm => trim_pair_mem hp hLH hm) (fun _ _ => hT) (r4Weight B A γ ell)
    (by positivity : 0 ≤ 1 * (Real.log H) ^ 11)
    (fun _ hm t hn => r4_weight_bound hp hγ he (trim_pair_support hLH hm)
      (trimModuli_sub _ _ _ _ _ hn) (hT t hn))
  rw [trim_diff _ _ _ _ _ _ _ _ _ hi]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => norm_sum_le _ _)).trans ?_)
  exact trim_log_loss (W := trimLoss J) (Nat.cast_nonneg H) hlog (Nat.cast_nonneg I.card) hiCard hbound

end FIGold
