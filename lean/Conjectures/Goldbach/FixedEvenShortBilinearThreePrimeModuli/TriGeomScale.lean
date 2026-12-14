import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomFreq
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriKuzScale

/- TriGeomScale -/
section

/-! The two frequency intervals fit the hypotheses of the geometric sum
estimate, both for equal and for distinct primes. -/

noncomputable section
namespace Tri.Geom

variable {x D Q U E d b s s' t : ℕ}

theorem sizes (h : Scale x D Q U) :
    L x ≤ x ∧ F Q U ≤ x ∧ D ≤ x := by
  have hx : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by have := h.hx; omega)
  have ht : ∀ e : ℝ, e ≤ 1 → (x:ℝ)^e ≤ x := fun e he =>
    (Real.rpow_le_rpow_of_exponent_le hx he).trans_eq (Real.rpow_one _)
  refine ⟨ht _ (by norm_num), ?_, ?_⟩
  · have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast h.hq
    exact (div_le_self (Nat.cast_nonneg U) hq).trans (h.uhi.trans (ht _ (by norm_num)))
  · exact_mod_cast h.dhi.trans (ht _ (by norm_num))

theorem small (h : 4 * L x * B x D Q U ≤ (D:ℝ)) : 4*⌊L x * B x D Q U⌋₊ ≤ D := by
  have hb : 0 ≤ L x * B x D Q U := by unfold L B M; positivity
  have he : (4:ℝ) * ⌊L x * B x D Q U⌋₊ ≤ D := by
    linarith only [h, Nat.floor_le hb]
  exact_mod_cast he

theorem first_size (h : Scale x D Q U) (he : 0 < E) :
    ⌊L x * F Q U * D / E⌋₊ ≤ x^10 := by
  obtain ⟨hl,hf,hd⟩ := sizes h
  have hl' : 0 ≤ L x := by unfold L; positivity
  have hf' : 0 ≤ F Q U := by unfold F; positivity
  have hE : 1 ≤ (E:ℝ) := by exact_mod_cast he
  have hm : ((⌊L x * F Q U * D / E⌋₊:ℕ):ℝ) ≤ (x:ℝ)^3 := calc
    _ ≤ L x * F Q U * D / E := Nat.floor_le (by positivity)
    _ ≤ L x * F Q U * D := div_le_self (by positivity) hE
    _ ≤ (x:ℝ)*x*x := by gcongr
    _ = _ := by ring
  exact (show ⌊L x * F Q U * D / E⌋₊ ≤ x^3 by exact_mod_cast hm).trans
    (Nat.pow_le_pow_right (by have := h.hx; omega) (by decide))

theorem second_size (h : Scale x D Q U) (hb : 4*b ≤ D) (hs : s ≤ 2*D) (hs' : s' ≤ 2*D) :
    ceiling s s' b ≤ x^10 := by
  have hD := (sizes h).2.2
  have hx := h.hx
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 2 ≤ 10))
  rw [sq]
  unfold ceiling
  split
  · exact (by omega : 2*b ≤ x).trans (Nat.le_mul_of_pos_left _ (by omega))
  · calc
      b*(s+s') ≤ b*(4*x) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*b*x := by ring
      _ ≤ x*x := Nat.mul_le_mul_right _ (by omega)

theorem level_size (hd : 0 < D) (hs : D ≤ s) (hs' : D ≤ s') (hsu : s ≤ 2*D)
    (hsu' : s' ≤ 2*D) : D ≤ level s s' ∧ level s s' ≤ 4*D^2 := by
  unfold level
  split
  · exact ⟨hs, hsu.trans (by nlinarith)⟩
  · exact ⟨hs.trans (Nat.le_mul_of_pos_right _ (hd.trans_le hs')),
      (Nat.mul_le_mul hsu hsu').trans_eq (by ring)⟩

theorem ceiling_level (b : ℕ) (hs : D ≤ s) (hs' : D ≤ s') :
    ceiling s s' b * D ≤ 4*b * level s s' := by
  unfold ceiling level
  split
  · exact Nat.mul_le_mul (by omega) hs
  · calc
      _ = b*(s*D+s'*D) := by ring
      _ ≤ b*(s*s'+s'*s) := Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ hs') (Nat.mul_le_mul_left _ hs))
      _ = 2*b*(s*s') := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem kuz_box (h : Scale x D Q U) (he : 0 < E) (hd : 0 < d) (hed : (E:ℝ)*d ≤ F Q U)
    (hs : D ≤ s) (hsu : s ≤ 2*D) (hs' : D ≤ s') (hsu' : s' ≤ 2*D)
    (ht : D ≤ t) (htu : t ≤ 2*D) {J K : ℝ} (hj : 1/2 ≤ J) (hk : 1/2 ≤ K)
    (hj' : J ≤ ⌊L x * F Q U * D / E⌋₊)
    (hk' : K ≤ ceiling s s' ⌊L x * B x D Q U⌋₊) :
    KuzBox x D Q U E d (level s s') t J K := by
  obtain ⟨hr,hr'⟩ := level_size h.hd hs hs' hsu hsu'
  refine ⟨h, he, hd, hed, hr, hr', ht, htu, hj, hk, hj'.trans (Nat.floor_le ?_), ?_⟩
  · unfold L F
    positivity
  · have hb : 0 ≤ L x * B x D Q U := by unfold L B M; positivity
    apply (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg D)).trans
    calc
      _ ≤ 4 * (⌊L x * B x D Q U⌋₊:ℝ) * level s s' := by
        exact_mod_cast ceiling_level ⌊L x * B x D Q U⌋₊ hs hs'
      _ ≤ 4 * (L x * B x D Q U) * level s s' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le hb)
          (by norm_num)) (by positivity)
      _ = _ := by ring

end Tri.Geom
end

end
