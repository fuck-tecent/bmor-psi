import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.AssembleWeight
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Bucket
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Tail

/-!
The integral model tested with the signed weight. Complete small moduli
give nonnegative quadratic forms. The remaining terms are dominated by
the same positive expression appearing in the additive large sieve.
-/

noncomputable section
namespace PrimeMid
open Finset

namespace Assembly

variable {X R D l : ℕ} {A : Finset ℕ}

/-- Contribution with least common multiple equal to l. -/
def term (A : Finset ℕ) (R D l : ℕ) : ℝ :=
  ∑ z ∈ bucket R D l, B A (fun a b => kp V z.1 a b * kp U z.2 a b) 1 1

theorem model_terms (hA : Good X A) (R D : ℕ) :
    mass A D (model R) = ∑ l ∈ Q (R * D), term A R D l := by
  let F : ℕ × ℕ → Ker := fun z a b => kp V z.1 a b * kp U z.2 a b
  calc
    _ = B A (fun a b => ∑ q ∈ Q R, ∑ d ∈ Q D, F (q,d) a b) 1 1 := by
      refine B_congr ?_ _ _
      intro a ha b hb
      have haX := (hA.mem a ha).2.1
      have hbX := (hA.mem b hb).2.2
      rw [model_eq_sum_V R (show b ≤ 2 * a by omega), W, sum_mul]
      simp only [F, mul_sum]
    _ = ∑ q ∈ Q R, ∑ d ∈ Q D, B A (F (q,d)) 1 1 := by
      rw [B_pointwise_sum A (Q R) (fun q a b => ∑ d ∈ Q D, F (q,d) a b)]
      exact sum_congr rfl fun q _ => B_pointwise_sum A (Q D) (fun d => F (q,d))
    _ = _ := bucket_sum R D (fun z => B A (F z) 1 1)

theorem exact_term (hA : Good X A) (hDR : D ≤ R) (hRX : R ≤ X) (hl : l ∈ Q D) :
    term A R D l = B A (kp K l) 1 1 := by
  unfold term
  rw [← B_pointwise_sum A (bucket R D l) (fun z a b => kp V z.1 a b * kp U z.2 a b)]
  exact B_congr (fun _ ha _ hb => bucket_eq hA hDR hRX hl ha hb) 1 1

theorem main_lower (hA : Good X A) (hD : 1 ≤ D) (hDR : D ≤ R) (hRX : R ≤ X) :
    (A.card : ℝ) ^ 2 ≤ ∑ l ∈ Q D, term A R D l := by
  have h1 : 1 ∈ Q D := by simp [Q, hD]
  calc
    _ = term A R D 1 := by
      rw [exact_term hA hDR hRX h1, B_one_one]
      simp [kp, sq]
    _ ≤ _ := by
      refine single_le_sum ?_ h1
      intro l hl
      rw [exact_term hA hDR hRX hl]
      exact kp_K_pos A l 1

theorem abs_term (hA : Good X A) (hDR : D ≤ R) (hRX : R ≤ X) (hl : Squarefree l) :
    |term A R D l| ≤ (40 : ℝ)^l.primeFactors.card * B A (kp C l) 1 1 := by
  let M := (10 : ℝ)^l.primeFactors.card * B A (kp C l) 1 1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ bucket R D l, M := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      obtain ⟨hq,hd⟩ := mem_product.mp hz
      obtain ⟨hq0,hqR⟩ := mem_Icc.mp (mem_filter.mp hq).1
      obtain ⟨hd0,hdD⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have hdom := kp_VU_dom hA (hqR.trans hRX) (hdD.trans (hDR.trans hRX)) hq0 hd0
      have hb := hdom.abs_B_le 1
      rw [he] at hb
      change _ ≤ B A (((10:ℝ)^l.primeFactors.card) • kp C l) 1 1 at hb
      rw [B_smul] at hb
      exact hb
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((bucket R D l).card : ℝ) ≤ (4:ℝ)^l.primeFactors.card := by
        exact_mod_cast bucket_card (R := R) (D := D) hl
      have hM : 0 ≤ M := mul_nonneg (by positivity) (B_C_nonneg A hl)
      refine (mul_le_mul_of_nonneg_right hcard hM).trans_eq ?_
      dsimp only [M]
      rw [← mul_assoc, ← mul_pow]
      norm_num

theorem lower (hA : Good X A) (hD : 1 ≤ D) (hDR : D ≤ R) (hRX : R ≤ X) :
    (A.card : ℝ) ^ 2 -
      (∑ l ∈ (Q (R * D)).filter (D < ·),
        (40 : ℝ) ^ l.primeFactors.card * B A (kp C l) 1 1) ≤ mass A D (model R) := by
  have hDRD : D ≤ R * D := Nat.le_mul_of_pos_left D (hD.trans hDR)
  have hs : (Q (R * D)).filter (fun l => ¬D < l) = Q D := by
    ext l
    simp only [Q, mem_filter, mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨⟨hl, _⟩, hsf⟩, hd⟩
      exact ⟨⟨hl, hd⟩, hsf⟩
    · rintro ⟨⟨hl,hd⟩,hsf⟩
      exact ⟨⟨⟨hl, hd.trans hDRD⟩, hsf⟩, hd⟩
  rw [model_terms hA, ← sum_filter_add_sum_filter_not (Q (R * D)) (D < ·),
    hs, add_comm, sub_eq_add_neg]
  refine add_le_add (main_lower hA hD hDR hRX) ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun l hl => ?_
  have hsf := (mem_filter.mp (mem_filter.mp hl).1).2
  exact (abs_le.mp (abs_term hA hDR hRX hsf)).1

end Assembly
end PrimeMid
