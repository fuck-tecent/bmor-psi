import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Faces

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def represents (w : Fin m → ℝ) (L : ℕ → Bool) :=
  ∀ k < 2^m, L k = true ↔ mass w (face m k) < border

variable {w : Fin m → ℝ} {L : ℕ → Bool}

theorem allN_of {n : ℕ} {f : ℕ → Bool} (h : ∀ i < n, f i = true) :
    allN n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allN,Bool.and_eq_true]
    exact ⟨ih fun j hj => h j (by omega), h n (by omega)⟩

theorem test_sign (T : Finset (Fin m)) :
    (if Nat.mod T.card 2 = 0 then (1:ℝ) else 0) -
    (if Nat.mod T.card 2 = 1 then (1:ℝ) else 0) = sign T := by
  rcases Nat.even_or_odd T.card with e|e
  · rw [sign,e.neg_one_pow]
    have he := Nat.even_iff.mp e
    norm_num [show Nat.mod T.card 2 = 0 from he]
  · rw [sign,e.neg_one_pow]
    have he := Nat.odd_iff.mp e
    norm_num [show Nat.mod T.card 2 = 1 from he]

theorem portion_correct (h : represents w L) (k : ℕ) :
    (portion m L k 0 : ℝ) - portion m L k 1 = alt w border (face m k) := by
  rw [portion,portion,addN_spec,addN_spec,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,
    alt,low,sum_filter,powerset_sum,← sum_faces]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Bool.and_eq_true,beq_iff_eq,
    h j j.isLt, face_sub j.isLt, face_card]
  by_cases a : face m j ⊆ face m k
  · by_cases b : mass w (face m j) < border
    · simpa [a,b] using test_sign (face m j)
    · simp [a,b]
  · simp [a]

theorem singles_correct (h : represents w L) (k : ℕ) :
    allN m (fun i => !(k.testBit i) || L (2^i)) = true ↔
      ∀ i ∈ face m k, w i < border := by
  have hs (i : Fin m) : L (2^i.val) = true ↔ w i < border := by
    rw [h _ (Nat.pow_lt_pow_right (by decide : 1<2) i.isLt),face_one]
    simp [mass]
  constructor
  · intro ha i hi
    have e := allN_spec ha i
    rw [mem_face] at hi
    simpa [hi,hs i] using e
  · intro ha
    apply allN_of
    intro i hi
    by_cases ht : k.testBit i = true
    · have hh := (hs ⟨i,hi⟩).mpr (ha ⟨i,hi⟩ (mem_face.mpr ht))
      rw [Bool.or_eq_true]
      exact Or.inr hh
    · simp [ht]

theorem sat_sub (a b : ℕ) :
    ((a-b:ℕ):ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_right (by exact sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]

end
end RadicalSieve.Mesh
