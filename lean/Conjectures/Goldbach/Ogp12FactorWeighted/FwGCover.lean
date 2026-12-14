import Conjectures.Goldbach.Ogp12FactorWeighted.FwGRank

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

open Conjectures.Goldbach.Ogp12FiWeighted_aux

def loss (B R Z : ℝ) (q : ℕ) := (16 * B * tau q * boxCost q B ^ 2) * (25 * R * Z) ^ 3

variable {S T : Finset Pt} {B R D Z U : ℝ} {q a : ℕ} {t : ℝ × ℝ}

lemma loss_pos (hq : 0 < q) (hb : 0 < B) (hr : 0 < R) (hz : 0 < Z) :
    0 < loss B R Z q := by
  have ht := one_le_tau hq
  unfold loss boxCost liftCost
  positivity

lemma large_differences (hp : PrimitiveSet S) (hb : Enclosed S B) (hB : 0 < B)
    (hr : 0 < R) (hz : 0 < Z) (ht : T ⊆ S) (hs : 50 * R * Z < B ^ 2)
    (hd : B ^ 2 < T.card * R * Z) (hq : 0 < q)
    (hsq : Squarefree q) (ha : a.Coprime q) (hc : Circle T q a) :
    ∃ x y, Frame S x y ∧ ∃ W ⊆ S, Frame (S ∪ diffs W) x y ∧
      B ^ 6 < (diffs W).card * loss B R Z q := by
  have hnt : 50 < T.card := by
    have hh : (50 : ℝ) < T.card := by
      apply (mul_lt_mul_iff_left₀ (mul_pos hr hz)).mp
      linarith only [hs,hd]
    exact_mod_cast hh
  have hn : 2 < S.card := by have := card_le_card ht;omega
  obtain ⟨x,y,h⟩ := frame_exists hp hn
  obtain ⟨W,hw,hw',hf⟩ := enlarge_frame h ht (card_pos.mp (by omega))
  refine ⟨x,y,h,W,hw.trans ht,hf,?_⟩
  have hnw : 2 ≤ W.card := by omega
  have hk := difference_size hq hsq ha hB.le (S := W) (fun z h => hb z (ht (hw h)))
    (fun z h => hc z (hw h)) hnw
  have ht' : (T.card : ℝ) ≤ 25 * W.card := by exact_mod_cast hw'
  have hh : B^2 < W.card * (25 * R * Z) := by
    linarith only [hd,mul_le_mul_of_nonneg_right ht' (mul_pos hr hz).le]
  calc
    B ^ 6 = (B ^ 2) ^ 3 := by ring
    _ < (W.card * (25 * R * Z)) ^ 3 := pow_lt_pow_left₀ hh (sq_nonneg _) (by decide)
    _ ≤ _ := by
      rw [mul_pow,loss,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem covering (hp : PrimitiveSet S) (hb : Enclosed S B) (hB : 0 < B)
    (hr : 0 < R) (hz : 0 < Z) (ht : T ⊆ S) (hs : 50 * R * Z < B ^ 2)
    (hd : B ^ 2 < T.card * R * Z) (hq : 0 < q)
    (hsq : Squarefree q) (ha : a.Coprime q) (hc : Circle T q a)
    (hD : 0 < D) (he : ∀ w ∈ S, NearInteger D (phaseDot w t))
    (hthin : 324 * D * loss B R Z q ≤ B ^ 4)
    (horder : 18 * loss B R Z q * R ≤ B ^ 4 * U) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ s : ℝ × ℝ, RationalPoint d s ∧
      (S.card : ℝ) * d ≤ 18 * B ^ 2 ∧ (S.card : ℝ) * d * displacement t s ≤ 18 * B * D ∧
      (d : ℝ) * R ≤ U := by
  obtain ⟨x,y,h,W,hw,hf,hsize⟩ := large_differences hp hb hB hr hz ht hs hd hq hsq ha hc
  have hl := loss_pos hq hB hr hz
  have hbig : 324 * B ^ 2 * D < (diffs W).card := by
    apply (mul_lt_mul_iff_left₀ hl).mp
    linarith only [hsize,mul_le_mul_of_nonneg_left hthin (sq_nonneg B)]
  obtain ⟨d,hd',s,hs',hm,he',hu⟩ := amplified_cover h hf hw hb hD hbig he
  refine ⟨d,hd',s,hs',hm,he',?_⟩
  apply (mul_le_mul_iff_right₀ (pow_pos hB 6)).mp
  calc
    _ ≤ (diffs W).card * loss B R Z q * (d * R) := by
      exact mul_le_mul_of_nonneg_right hsize.le (by positivity)
    _ = ((diffs W).card * (d : ℝ)) * (loss B R Z q * R) := by ring
    _ ≤ (18 * B ^ 2) * (loss B R Z q * R) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left horder (sq_nonneg B)]

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
