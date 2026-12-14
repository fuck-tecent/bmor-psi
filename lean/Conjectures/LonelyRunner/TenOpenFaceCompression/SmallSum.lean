import Conjectures.LonelyRunner.TenOpenFaceCompression.Defs

namespace TFace
open Finset

lemma good_mod (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (i : Fin 10) (k : ℕ)
    (hh : 0<h) : good h a φ i (k % h) ↔ good h a φ i k := by
  have e : x h a φ i k = x h a φ i (k % h) + ((k/h * a i : ℕ):ℚ) := by
    have ek : (k:ℚ) = ((k % h:ℕ):ℚ) + (h:ℚ)*((k/h:ℕ):ℚ) := by
      exact_mod_cast (Nat.mod_add_div k h).symm
    unfold x
    rw [Nat.cast_mul,ek]
    field_simp
    ring
  unfold good
  rw [e,Int.fract_add_natCast]

lemma sumGrid {h D E w b : ℕ} (hd : 0<D) (he : 0<E) (eq : D*E=h)
    (hw : (w*b) % D=1 % D) (f : ℕ → ℤ) (hf : ∀ k, f (k % h)=f k) :
    (∑ z ∈ Finset.range D, ∑ t ∈ Finset.range E, f (w*z+D*t)) =
      ∑ k ∈ Finset.range h, f k := by
  let A := range D ×ˢ range E
  let g (p : ℕ × ℕ) := (w*p.1+D*p.2) % h
  have hinj : Set.InjOn g (A : Set (ℕ × ℕ)) := by
    rintro ⟨z,t⟩ hzt ⟨y,s⟩ hys hxy
    obtain ⟨hz,ht⟩ := mem_product.mp hzt
    obtain ⟨hy,hs⟩ := mem_product.mp hys
    have e : w*z+D*t ≡ w*y+D*s [MOD h] := hxy
    have ed := e.of_dvd (show D ∣ h from ⟨E,eq.symm⟩)
    have eqw : w*z ≡ w*y [MOD D] := by
      simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using ed
    have hwb : w*b ≡ 1 [MOD D] := hw
    have zb := eqw.mul_left b
    rw [← mul_assoc,← mul_assoc,mul_comm b w] at zb
    have ie := ((hwb.mul_right z).symm.trans zb).trans (hwb.mul_right y)
    rw [one_mul,one_mul] at ie
    have ey := ie.eq_of_lt_of_lt (mem_range.mp hz) (mem_range.mp hy)
    subst y
    rw [← eq] at e
    have et := Nat.ModEq.mul_left_cancel' hd.ne' (Nat.ModEq.add_left_cancel' _ e)
    exact Prod.ext rfl (et.eq_of_lt_of_lt (mem_range.mp ht) (mem_range.mp hs))
  have hIm : A.image g = range h := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ (eq ▸ Nat.mul_pos hd he))
    · rw [card_image_of_injOn hinj,card_range]
      simp only [A,card_product,card_range,eq,le_refl]
  rw [← hIm,sum_image hinj]
  unfold A g
  rw [sum_product]
  simp only [hf]

end TFace
