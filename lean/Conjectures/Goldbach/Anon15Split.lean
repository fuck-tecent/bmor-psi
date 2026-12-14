import Mathlib

namespace SplitGauss

theorem trace_lift (w z : GaussianInt) (h : IsCoprime w (star w)) :
    ∃ t : ℤ, w ∣ (t : GaussianInt) - z := by
  obtain ⟨a,b,e⟩ := h
  let y := b * star w * z
  have tr : ((y.re + y.re : ℤ) : GaussianInt) = y + star y := by
    ext <;> simp
  refine ⟨y.re+y.re, ?_⟩
  rw [tr]
  have ey : y = (1-a*w)*z := by
    unfold y
    rw [show 1-a*w=b*star w by linear_combination -e]
  have es : star y = star z * (w * star b) := by
    simp [y,star_mul]
  refine ⟨star z * star b - a*z, ?_⟩
  rw [es,ey]
  ring

theorem dvd_nat (w : GaussianInt) (h : IsCoprime w (star w)) (m : ℕ)
    (e : w * star w = m) (n : ℕ) : w ∣ (n : GaussianInt) ↔ m ∣ n := by
  constructor
  · intro hn
    have hs : star w ∣ (n : GaussianInt) := by
      obtain ⟨t,ht⟩ := hn
      exact ⟨star t, by simpa [star_mul, mul_comm] using congrArg star ht⟩
    have hh := h.mul_dvd hn hs
    rw [e] at hh
    obtain ⟨t,ht⟩ := hh
    have : (m:ℤ) ∣ (n:ℤ) := ⟨t.re, by simpa using congrArg Zsqrtd.re ht⟩
    exact_mod_cast this
  · rintro ⟨t,rfl⟩
    rw [Nat.cast_mul, ← e]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
end SplitGauss

namespace SplitGauss

theorem quotient_iso (w : GaussianInt) (h : IsCoprime w (star w)) (m : ℕ)
    (e : w * star w = m) :
    Nonempty ((GaussianInt ⧸ Ideal.span ({w} : Set GaussianInt)) ≃+* ZMod m) := by
  let I := Ideal.span ({w} : Set GaussianInt)
  letI : CharP (GaussianInt ⧸ I) m := by
    constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.trans (dvd_nat w h m e n)
  let f := ZMod.castHom (dvd_refl m) (GaussianInt ⧸ I)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨t,ht⟩ := trace_lift w z h
    refine ⟨t,?_⟩
    rw [map_intCast, ← map_intCast (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ht
  exact ⟨(RingEquiv.ofBijective f ⟨ZMod.castHom_injective _, onto⟩).symm⟩

end SplitGauss

theorem Conjectures.Goldbach.Anon15Split : (by
  classical
  exact
    ∀ a : ℕ, 0 < a →
    let I := Ideal.span ({(⟨2,1⟩ : GaussianInt)^a} : Set GaussianInt)
    Nonempty ((GaussianInt ⧸ I) ≃+* ZMod (5^a))) := by
  intro a _
  let p : GaussianInt := ⟨2,1⟩
  have hc : IsCoprime p (star p) := by
    refine ⟨-1,⟨1,1⟩,?_⟩
    decide
  have hp : p * star p = 5 := by decide
  apply SplitGauss.quotient_iso (p^a)
  · rw [star_pow]
    exact hc.pow
  · rw [star_pow, ← mul_pow, hp]
    norm_num
