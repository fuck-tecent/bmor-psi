import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.WeakProduct

noncomputable section
open Finset Erdos12Proof
open scoped ComplexConjugate Classical

namespace KcNpcShift.Gram

variable {ι : Type*}

def transform (I : Finset ι) (b : ι → ℂ) (x : ι → ℝ) (a : ℝ) : ℂ :=
  ∑ n ∈ I, b n * unitExp (a * x n)

def tone (J : ℕ) (j : ℤ) : ℝ := 2 * (j : ℝ) / (J : ℝ)

def Rows (J : ℕ) (I : Finset ι) (β x : ι → ℝ) (M w : ℝ) : Prop :=
  ∀ D : Finset ℤ, D ⊆ Icc (-(J : ℤ)) (J : ℤ) → D.Nonempty → D.card ≤ J →
    (∑ q ∈ D, ‖transform I (fun n => (β n : ℂ)) x (tone J q)‖) ≤
      M * (D.card : ℝ) ^ (1 - 2*w)

private theorem mass {I P : Finset ι} {β x : ι → ℝ} {J : ℕ} {H M w : ℝ}
    (hJ : 0 < J) (hPI : P ⊆ I) (hnn : ∀ n ∈ I, 0 ≤ β n)
    (hβ : ∀ n ∈ P, β n = H) (hr : Rows J I β x M w) :
    (P.card : ℝ) * H ≤ M := by
  have hzero : ({0} : Finset ℤ) ⊆ Icc (-(J : ℤ)) (J : ℤ) := by
    intro q hq
    have hq0 := mem_singleton.mp hq
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h := hr {0} hzero (singleton_nonempty _) (by rw [card_singleton]; exact hJ)
  have hz : transform I (fun n => (β n : ℂ)) x (tone J 0) =
      ((∑ n ∈ I, β n : ℝ) : ℂ) := by
    simp [transform, tone, unitExp, Complex.ofReal_sum]
  rw [sum_singleton, hz, Complex.norm_of_nonneg (sum_nonneg hnn),
    card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h
  calc
    _ = ∑ _n ∈ P, H := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ n ∈ P, β n := sum_congr rfl (fun n hn => (hβ n hn).symm)
    _ ≤ ∑ n ∈ I, β n := sum_le_sum_of_subset_of_nonneg hPI (fun n hn _ => hnn n hn)
    _ ≤ M := h

private theorem pairing {P : Finset ι} {E : Finset ℕ} {b : ι → ℂ}
    {x : ι → ℝ} {a : ℕ → ℝ} {v : ℝ} (hv : 0 < v)
    (hb : ∀ n ∈ P, ‖b n‖ ≤ 1)
    (hlarge : ∀ j ∈ E, v ≤ ‖transform P b x (a j)‖) :
    ∃ c : ℕ → ℂ, (∀ j ∈ E, ‖c j‖ = 1) ∧
      (v * (E.card : ℝ)) ^ 2 ≤ (P.card : ℝ) *
        ∑ n ∈ P, ‖trigPolynomial E c a (x n)‖ ^ 2 := by
  let F := fun j => transform P b x (a j)
  let c := fun j => aligningPhase (F j)
  let g := fun n => trigPolynomial E c a (x n)
  refine ⟨c, ?_, ?_⟩
  · intro j hj
    exact aligningPhase_norm (norm_ne_zero_iff.mp (ne_of_gt (hv.trans_le (hlarge j hj))))
  have hpair : (∑ j ∈ E, c j * F j) = ∑ n ∈ P, b n * g n := by
    simp only [F, transform, g, trigPolynomial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
    ring
  have halign : (∑ j ∈ E, c j * F j) = ((∑ j ∈ E, ‖F j‖ : ℝ) : ℂ) := by
    simp only [c, aligningPhase_mul, Complex.ofReal_sum]
  have hsmall : v * (E.card : ℝ) ≤ ∑ n ∈ P, ‖g n‖ := by
    calc
      _ = ∑ _j ∈ E, v := by simp [mul_comm]
      _ ≤ ∑ j ∈ E, ‖F j‖ := sum_le_sum hlarge
      _ = ‖∑ n ∈ P, b n * g n‖ := by
        rw [← hpair, halign, Complex.norm_of_nonneg (sum_nonneg fun j _ => norm_nonneg (F j))]
      _ ≤ ∑ n ∈ P, ‖b n * g n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ P, ‖g n‖ := by
        apply sum_le_sum
        intro n hn
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb n hn)
  apply (pow_le_pow_left₀ (by positivity) hsmall 2).trans
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, g] using
    (Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun n => ‖g n‖))

private theorem gram_identity (E : Finset ℕ) (c : ℕ → ℂ) (a : ℕ → ℝ)
    (I : Finset ι) (β x : ι → ℝ) :
    ((∑ n ∈ I, β n * ‖trigPolynomial E c a (x n)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ E, ∑ l ∈ E, (c j * conj (c l)) *
        transform I (fun n => (β n : ℂ)) x (a j - a l) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, trigPolynomial_norm_sq,
    transform, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun n _ => ?_
  ring

private theorem gram_le {E : Finset ℕ} {c : ℕ → ℂ} (a : ℕ → ℝ)
    (I : Finset ι) (β x : ι → ℝ) (hnn : ∀ n ∈ I, 0 ≤ β n)
    (hc : ∀ j ∈ E, ‖c j‖ = 1) :
    (∑ n ∈ I, β n * ‖trigPolynomial E c a (x n)‖ ^ 2) ≤
      ∑ j ∈ E, ∑ l ∈ E, ‖transform I (fun n => (β n : ℂ)) x (a j - a l)‖ := by
  have hn : 0 ≤ ∑ n ∈ I, β n * ‖trigPolynomial E c a (x n)‖ ^ 2 :=
    sum_nonneg (fun n h => mul_nonneg (hnn n h) (sq_nonneg _))
  rw [← Complex.norm_of_nonneg hn, gram_identity]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  simp only [norm_mul, Complex.norm_conj, hc j hj, hc l hl, one_mul, le_refl]


private theorem row_le {I : Finset ι} {β x : ι → ℝ} {J : ℕ} {M w : ℝ}
    (hr : Rows J I β x M w) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {E : Finset ℕ} (hE : E ⊆ range J) (hne : E.Nonempty) {j : ℕ} (hj : j ∈ E) :
    (∑ l ∈ E, ‖transform I (fun n => (β n : ℂ)) x
      (tone J (s * (j : ℤ)) - tone J (s * (l : ℤ)))‖) ≤
        M * (E.card : ℝ) ^ (1 - 2*w) := by
  let q := fun l : ℕ => s * ((j : ℤ) - (l : ℤ))
  have hinj : Set.InjOn q (↑E : Set ℕ) := by
    intro l _ m _ he
    rcases hs with h | h <;> simp only [q, h, one_mul, neg_mul] at he <;> omega
  have hD : E.image q ⊆ Icc (-(J : ℤ)) (J : ℤ) := by
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    have hj' := mem_range.mp (hE hj)
    have hl' := mem_range.mp (hE hl)
    apply mem_Icc.mpr
    rcases hs with h | h <;> simp only [q, h, one_mul, neg_mul] <;> constructor <;> omega
  have heq : (E.image q).card = E.card := Finset.card_image_iff.mpr hinj
  have hcard : E.card ≤ J := by simpa only [card_range] using card_le_card hE
  have hrow := hr (E.image q) hD (hne.image q) (heq.trans_le hcard)
  rw [heq, sum_image hinj] at hrow
  refine le_trans (le_of_eq ?_) hrow
  apply sum_congr rfl
  intro l _
  have he : tone J (s * (j : ℤ)) - tone J (s * (l : ℤ)) = tone J (q l) := by
    simp only [tone, q]
    push_cast
    ring
  rw [he]

private theorem absorb {v t w p H M Y : ℝ} (ht : 0 < t) (hH : 0 < H) (hM : 0 ≤ M)
    (hp : 0 ≤ p) (hcard : p * H ≤ M) (hl : (v * t) ^ 2 ≤ p * Y)
    (hy : H * Y ≤ t * (M * t ^ (1 - 2*w))) :
    v * t ^ w ≤ M / H := by
  have ht' : t ^ (1 - 2*w) * (t ^ w) ^ 2 = t := by
    rw [← Real.rpow_natCast (t ^ w) 2, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht, show 1 - 2*w + w * ((2 : ℕ) : ℝ) = 1 by push_cast; ring,
      Real.rpow_one]
  have hx : (v * t ^ w * H) ^ 2 * t ^ 2 ≤ M ^ 2 * t ^ 2 := by
    calc
      _ = (v * t) ^ 2 * H ^ 2 * (t ^ w) ^ 2 := by ring
      _ ≤ p * Y * H ^ 2 * (t ^ w) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) (sq_nonneg _)
      _ = (p * H) * (H * Y) * (t ^ w) ^ 2 := by ring
      _ ≤ M * (t * (M * t ^ (1 - 2*w))) * (t ^ w) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_left hy (mul_nonneg hp hH.le)).trans
          (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = M ^ 2 * t * (t ^ (1 - 2*w) * (t ^ w) ^ 2) := by ring
      _ = M ^ 2 * t ^ 2 := by rw [ht']; ring
  have hs := (mul_le_mul_iff_of_pos_right (sq_pos_of_pos ht)).mp hx
  rw [le_div_iff₀ hH]
  by_contra hn
  have hbig : M < v * t ^ w * H := lt_of_not_ge hn
  nlinarith [mul_pos (sub_pos.mpr hbig) (show 0 < v * t ^ w * H + M by linarith)]

/-- Passing from the nonnegative majorant to arbitrary bounded weights on the survivors.
The row estimates are on signed integer labels, before any doubling of a grid phase. -/
theorem gridWeak {P I : Finset ι} {β x : ι → ℝ} {H M w : ℝ} {J : ℕ}
    (hJ : 0 < J) (hPI : P ⊆ I) (hnn : ∀ n ∈ I, 0 ≤ β n)
    (hH : 0 < H) (hM : 0 ≤ M) (hβ : ∀ n ∈ P, β n = H)
    (hr : Rows J I β x M w) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (b : ι → ℂ) (hb : ∀ n ∈ P, ‖b n‖ ≤ 1) :
    GridWeak (range J) (fun j : ℕ => ‖transform P b x (tone J (s * (j : ℤ)))‖)
      (M / H) w := by
  apply gridWeak_of_level (fun _ _ => norm_nonneg _) (div_nonneg hM hH.le)
  intro E hE hne v hv hlarge
  let a := fun j : ℕ => tone J (s * (j : ℤ))
  obtain ⟨c,hc,hl⟩ := pairing (a := a) (x := x) hv hb hlarge
  have hcard := mass hJ hPI hnn hβ hr
  have ht : 0 < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  apply absorb ht hH hM (Nat.cast_nonneg P.card) hcard hl
  calc
    _ = ∑ n ∈ P, β n * ‖trigPolynomial E c a (x n)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun n hn => by rw [hβ n hn])
    _ ≤ ∑ n ∈ I, β n * ‖trigPolynomial E c a (x n)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hPI (fun n hn _ => mul_nonneg (hnn n hn) (sq_nonneg _))
    _ ≤ _ := gram_le a I β x hnn hc
    _ ≤ ∑ _j ∈ E, M * (E.card : ℝ) ^ (1 - 2*w) :=
      sum_le_sum (fun _ hj => row_le hr hs hE hne hj)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end KcNpcShift.Gram
end
