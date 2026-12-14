import Conjectures.Erdos.Ms19PortraitGap.Collision
import Conjectures.Erdos.Ms19PortraitGap.Specialize
import Conjectures.Erdos.Ms19PortraitGap.Marked

/-! One nonzero function for each possible word of signs at infinity.
Each function absorbs the divisor-period loss at every finite place. -/

namespace Portrait

abbrev Word (n : ℕ) := Fin n → Bool
def signs {n : ℕ} (w : Word n) (i : ℕ) : ℤ :=
  if h : 0 < n then (if w ⟨i % n,Nat.mod_lt i h⟩ then 1 else -1) else 1

def weights (n : ℕ) (w : Word n) : ℤ × ℤ :=
  if signal n (signs w) 0 = 0 then (1,0)
  else (-signal n (signs w) 1,signal n (signs w) 0)

lemma weights_ne (n : ℕ) (w : Word n) : (weights n w).1 ≠ 0 ∨ (weights n w).2 ≠ 0 := by
  unfold weights
  split <;> simp_all

lemma kill_signs (n : ℕ) (w : Word n) :
    combo n (signs w) (weights n w).1 (weights n w).2 = 0 := by
  unfold weights combo
  split
  · simp_all
  · simp; ring

section
variable {R : Type} [CommRing R] {n : ℕ}

def sample (n : ℕ) (x : ℕ → R) (w : Word n) : R :=
  if n = 1 then 1 else if n = 2 then x 1 - x 0
  else combo n x (weights n w).1 (weights n w).2

def packet (n : ℕ) (x : ℕ → R) : R := ∏ w : Word n, sample n x w

lemma map_sample {S : Type} [CommRing S] (f : R →+* S) (n : ℕ) (x : ℕ → R) (w : Word n) :
    f (sample n x w) = sample n (f ∘ x) w := by
  unfold sample
  split_ifs <;> simp [map_combo]

lemma sample_payable [IsDomain R] (c p : R) (hn : 0 < n) (w : Word n) :
    payable (it c p) n (sample n (it c p) w) := by
  intro d hd hlt
  have hpos := Nat.pos_of_dvd_of_pos hd hn
  unfold sample
  split
  next => omega
  split
  next => rw [show d=1 by omega]
  let δ := it c p d - it c p 0
  let J := Ideal.span ({δ} : Set R)
  let f := Ideal.Quotient.mk J
  have hp : it (f c) (f p) d = f p := by
    rw [← it_map,← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton δ))
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem, map_combo]
  have hh : Function.Periodic (f ∘ it c p) d := by
    rw [show f ∘ it c p = it (f c) (f p) from funext (it_map f c p)]
    exact periodic hp
  change combo n (f ∘ it c p) _ _ = 0
  rw [combo,signal_zero hh hd hlt,signal_zero hh hd hlt,mul_zero,mul_zero,add_zero]

end

variable {K : Type} [Field K] [CharZero K] {c z p : K} {n t : ℕ}

theorem sample_nonzero (ht : Transcendental ℚ c) (h : Marked c z p t n) (w : Word n) :
    sample n (it c p) w ≠ 0 := by
  unfold sample
  split_ifs with h1 he
  · exact one_ne_zero
  ·
    apply sub_ne_zero.mpr
    intro e
    exact one_ne_zero (h.distinct (Set.mem_Iio.mpr (by omega : 1 < n)) h.pos e)
  ·
    have hn := h.pos
    exact independent_combo ht h.ret (by omega) h.distinct _ _ (weights_ne n w)

theorem packet_nonzero (ht : Transcendental ℚ c) (h : Marked c z p t n) :
    packet n (it c p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => sample_nonzero ht h w

end Portrait
