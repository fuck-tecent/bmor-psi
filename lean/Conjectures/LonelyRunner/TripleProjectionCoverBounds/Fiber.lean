import Conjectures.LonelyRunner.TripleProjectionCoverBounds.Grid

open Set
namespace TripleCover
noncomputable section

def err (a : ℤ) (c : ℕ) (t y : ℝ) (k : Fin 3) (z : ℤ) :=
  (c:ℝ)*((y+k.val)/3) + a*t - z

theorem nonthird {c : ℕ} (hc : 1 ≤ c ∧ c < 3) {k l : Fin 3} (h : k ≠ l) (z : ℤ) :
    ¬ (3:ℤ) ∣ (c:ℤ) * ((k.val:ℤ)-l.val) - 3*z := by
  have hor : c = 1 ∨ c = 2 := by omega
  rcases hor with rfl | rfl <;> omega

theorem one_hit {a : ℤ} {c : ℕ} {t y : ℝ} {k l : Fin 3} {z w : ℤ}
    (hc : 1 ≤ c ∧ c < 3)
    (hk : |err a c t y k z| < width c)
    (hl : |err a c t y l w| < width c) : k = l := by
  by_contra h
  let n : ℤ := (c:ℤ) * ((k.val:ℤ)-l.val) - 3*(z-w)
  have hn : ¬ (3:ℤ) ∣ n := nonthird hc h (z-w)
  have he : (n:ℝ) = 3*(err a c t y k z - err a c t y l w) := by
    unfold n err
    push_cast
    ring
  have hs : width c < 1/6 := by
    have h0 : (c:ℝ) < 3 := by exact_mod_cast hc.2
    unfold width
    linarith
  rw [abs_lt] at hk hl
  have h0 : (-1:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith
  norm_cast at h0
  omega

theorem fiber {a : Idx → ℤ} {c : Idx → ℕ} {t d y : ℝ}
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (hb : Broad a c t d)
    (hm : misses (triples c) a t y d) :
    ∃ f : Fin 3 → Idx, Function.Injective f ∧
      (Finset.univ.image f) ⊆ (triples c)ᶜ ∧
      ∀ k, ∃ z : ℤ, |err (a (f k)) (c (f k)) t y k z| < width (c (f k)) := by
  have h (k : Fin 3) : ∃ i, c i < 3 ∧ ∃ z : ℤ,
      |err (a i) (c i) t y k z| < width (c i) := by
    obtain ⟨i,z,hz⟩ := hb ((y+k.val)/3)
    by_cases hi : c i = 3
    · exfalso
      apply hm i (in_triples.mpr hi)
      refine ⟨z-k.val,?_⟩
      rw [if_pos hi,hi] at hz
      push_cast at hz ⊢
      rwa [show y + a i * t - ((z:ℝ)-k.val) =
        3*((y+k.val)/3) + a i * t - z by ring]
    · rw [if_neg hi] at hz
      exact ⟨i,lt_of_le_of_ne (hc i).2 hi,z,hz⟩
  choose f hf hz using h
  refine ⟨f,?_,?_,hz⟩
  · intro k l hkl
    obtain ⟨u,hu⟩ := hz k
    obtain ⟨w,hw⟩ := hz l
    rw [hkl] at hu
    exact one_hit ⟨(hc _).1,hf l⟩ hu hw
  · intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_compl,in_triples]
    exact (hf k).ne

theorem count_ex {c : Idx → ℕ} : ((triples c)ᶜ).card = 11 - (triples c).card := by
  simp [Finset.card_compl,Idx]

end
end TripleCover
