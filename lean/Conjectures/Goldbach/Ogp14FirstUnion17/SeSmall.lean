import Conjectures.Goldbach.Ogp14FirstUnion17.SeDP
import Conjectures.Goldbach.Ogp14FirstUnion17.SeLimit

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace FirstUnion.Seventeen

def front (a : ℕ) := (Icc a 3001).filter Nat.Prime

lemma next_front (a b : ℕ) (ha : a.Prime) (hb : a < b) (hc : b ≤ 3001)
    (gap : ∀ i < b, a < i → ¬ Nat.Prime i) :
    front a = insert a (front b) := by
  ext i
  simp only [front,mem_filter,mem_Icc,mem_insert]
  constructor
  · rintro ⟨⟨ia,hi⟩,hp⟩
    by_cases eq : i = a
    · exact Or.inl eq
    have bi : b ≤ i := le_of_not_gt fun x => gap i x (by omega) hp
    exact Or.inr ⟨⟨bi,hi⟩,hp⟩
  rintro (rfl|⟨⟨bi,hi⟩,hp⟩)
  · exact ⟨⟨le_rfl,by omega⟩,ha⟩
  exact ⟨⟨by omega,hi⟩,hp⟩

lemma next_step (a b : ℕ) (ha : a.Prime) (hb : a < b) (hc : b ≤ 3001)
    (gap : ∀ i < b, a < i → ¬ Nat.Prime i)
    (hn : ∀ U S, S ⊆ front 2 → 0 ≤ value S U) (h : ℕ → ℚ) (hz : h 0 = 0)
    (lower : ∀ U, h (Finset.card U) ≤ value (front b) U)
    (T : Finset ℤ) : Artin190.step a h T.card ≤ value (front a) T := by
  let : Fact a.Prime := ⟨ha⟩
  have pos := hn T (front a) (filter_subset_filter _ (Icc_subset_Icc_left ha.two_le))
  rw [next_front a b ha hb hc gap] at pos ⊢
  exact step_bound a _ (by simp [front,not_le.mpr hb]) h hz lower T pos

lemma point_bound (T : Finset ℤ) (hT : T.card = 17)
    (hn : ∀ U S, S ⊆ front 2 → 0 ≤ value S U)
    (lower : ∀ U, Artin190.base (Finset.card U) ≤ value (front 8) U) :
    2304758/10000000 < value (front 2) T := by
  have h7 := next_step 7 8 (by decide) (by decide) (by decide) (by decide) hn _
    (by simp [Artin190.base]) lower
  have h5 := next_step 5 7 (by decide) (by decide) (by decide) (by decide) hn _
    (by simp [Artin190.step]) h7
  have h3 := next_step 3 5 (by decide) (by decide) (by decide) (by decide) hn _
    (by simp [Artin190.step]) h5
  have h2 := next_step 2 3 (by decide) (by decide) (by decide) (by decide) hn _
    (by simp [Artin190.step]) h3 T
  rw [hT] at h2
  apply lt_of_lt_of_le _ h2
  change 2304758/10000000 < Artin190.h₂ 17
  linarith only [Artin190.dp_bound]

lemma small_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (hT : T.card = 17) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop, 0.23047 * H ≤
      mass H X (fun p => 13 ≤ (T.filter fun t => Small.passes P {t} (primes 3001) p).card) := by
  have pos : (2304758:ℚ)/10000000 < value (primes 3001) T :=
    point_bound T hT (value_nonneg P hP hi hs) (base_bound P hP hi hs)
  have pp : (0.23047:ℝ) < (value (primes 3001) T : ℝ) := by
    have k := Rat.cast_lt (K := ℝ) |>.mpr pos
    norm_num at k
    linarith
  have lim := value_limit P hP hi hs T (primes 3001) (Subset.refl _) H hH
  exact (lim.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right pp hH))).mono
    (fun _ h => le_of_lt h)
end FirstUnion.Seventeen
end
