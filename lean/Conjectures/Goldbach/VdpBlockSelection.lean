import Mathlib

namespace VdpBlockAux
open Finset Complex

lemma rotate {s : Finset ℕ} {f : ℕ → ℂ} {u : ℂ} (hu : u ≠ 1)
    (g : ℕ → ℕ) (hm : ∀ x ∈ s, g x ∈ s)
    (hi : Set.InjOn g s) (he : ∀ x ∈ s, f (g x) = u * f x) :
    ∑ x ∈ s, f x = 0 := by
  have h : s.image g = s := eq_of_subset_of_card_le
    (by simpa [Finset.subset_iff] using hm) (card_image_of_injOn hi).ge
  have e : u * ∑ x ∈ s, f x = ∑ x ∈ s, f x := by
    rw [mul_sum, sum_congr rfl (fun x hx => (he x hx).symm), ← sum_image hi, h]
  exact (mul_eq_zero.mp (show (u - 1) * ∑ x ∈ s, f x = 0 by
    rw [sub_mul, one_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hu)

lemma phase_ne {b : ℕ} (hb : 0 < b) {v : ℤ} (hv : ¬ (b : ℤ) ∣ v) :
    exp (2 * (Real.pi : ℂ) * I * ((v : ℂ) / b)) ≠ 1 := by
  intro h
  obtain ⟨n,hn⟩ := exp_eq_one_iff.mp h
  have hn' : (v : ℂ) / b = n := mul_left_cancel₀
    (show 2 * (Real.pi : ℂ) * I ≠ 0 from mul_ne_zero
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    (hn.trans (mul_comm _ _))
  apply hv
  refine ⟨n, ?_⟩
  rw [mul_comm]
  exact_mod_cast (div_eq_iff (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne')).mp hn'

lemma phase_mod {b : ℕ} (hb : 0 < b) (d r : ℕ) :
    exp (2 * (Real.pi : ℂ) * I * ((r : ℂ) * ↑(d % b) / b)) =
    exp (2 * (Real.pi : ℂ) * I * ((r : ℂ) * d / b)) := by
  apply exp_eq_exp_iff_exists_int.mpr
  refine ⟨-((r : ℤ) * (d / b : ℕ)), ?_⟩
  have hd : (↑(d % b) : ℂ) + b * (↑(d / b) : ℂ) = d := by exact_mod_cast Nat.mod_add_div d b
  rw [show (↑(d % b) : ℂ) = d - b * (↑(d / b) : ℂ) by linear_combination hd]
  simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  ring

end VdpBlockAux

open VdpBlockAux Finset Complex in
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.VdpBlockSelection : (∀ (b h : ℕ) (hb : 2 ≤ b) (hh : 2 ≤ h) (χ : DirichletCharacter ℂ (b ^ h)) (c : ℤ), (∀ z : ℤ, χ ((1 + ((b ^ (h - 1) : ℕ) : ℤ) * z : ℤ) : ZMod (b ^ h)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * z : ℤ) : ℂ) / (b : ℂ)))) → ∀ (r : Fin h → ℕ) (a : ℕ), a < b → Nat.Coprime a b → ¬ ((b : ℤ) ∣ (a : ℤ) * (r ⟨h - 1, by omega⟩ : ℤ) - c) → (∑ x ∈ (Finset.range (b ^ h)).filter (fun x => x % b = a), Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ j : Fin h, (((r j * ((x / b ^ j.1) % b) : ℕ) : ℂ) / (b : ℂ)))) * starRingEnd ℂ (χ (x : ZMod (b ^ h)))) = 0) := by
  intro b h hb hh χ c hc r a ha _ hbad
  have bp : 0 < b := by omega
  let t : Fin h := ⟨h - 1, by omega⟩
  let B := b ^ t.val
  have hp : b ^ h = B * b := by
    unfold B
    rw [← pow_succ, show t.val + 1 = h by simp [t]; omega]
  have hd : b ∣ B := dvd_pow_self _ (by simp [t]; omega)
  let g := fun x => (x + B * a) % (b ^ h)
  refine rotate (phase_ne bp hbad) g ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    unfold g
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd a), add_zero, Nat.mod_mod]
    exact (mem_filter.mp hx).2
  · intro x hx y hy e
    exact (Nat.ModEq.add_right_cancel' (B*a) (show x + B*a ≡ y + B*a [MOD b^h] from e)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  intro x hx
  have hx' : x % b = a := (mem_filter.mp hx).2
  have ch : χ (g x : ZMod (b^h)) = χ (x : ZMod (b^h)) *
      exp (2 * (Real.pi : ℂ) * I * ((c : ℂ) / b)) := by
    have e : (g x : ZMod (b^h)) = (x : ZMod (b^h)) * ↑(1 + (B : ℤ) * (1 : ℤ)) := by
      have e1 : (B * x : ℕ) ≡ B * a [MOD b^h] := by
        rw [hp]
        exact Nat.ModEq.mul_left' B (show x ≡ a [MOD b] by exact hx'.trans (Nat.mod_eq_of_lt ha).symm)
      unfold g
      rw [ZMod.natCast_mod, Nat.cast_add, ← (ZMod.natCast_eq_natCast_iff ..).mpr e1]
      push_cast
      ring
    rw [e, map_mul]
    have h1 := hc 1
    rw [mul_one c] at h1
    exact congrArg (χ (x : ZMod (b^h)) * ·) h1
  let F := fun (x : ℕ) (j : Fin h) => (↑(r j * (x / b^j.val % b)) : ℂ) / b
  have low : ∑ j ∈ univ.erase t, F (g x) j = ∑ j ∈ univ.erase t, F x j := by
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    have lt : j.val + 1 ≤ t.val := by
      have : j.val ≠ t.val := fun e => ne (Fin.ext e)
      dsimp [t] at *
      omega
    have dvd : b ^ j.val * b ∣ B := by rw [← pow_succ]; exact pow_dvd_pow _ lt
    have eq : g x % (b ^ j.val * b) = x % (b ^ j.val * b) := by
      unfold g
      rw [Nat.mod_mod_of_dvd _ (hp.symm ▸ dvd_mul_of_dvd_left dvd b), Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd a), add_zero, Nat.mod_mod]
    unfold F
    rw [← Nat.mod_mul_right_div_self, eq, Nat.mod_mul_right_div_self]
  have top : g x / b ^ t.val % b = (x / B + a) % b := by
    change ((x + B*a) % (b^h)) / B % b = _
    rw [hp, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.add_mul_div_left _ _ (by unfold B; positivity)]
  have ph : exp (2 * (Real.pi : ℂ) * I * (∑ j, F (g x) j)) =
      exp (2 * (Real.pi : ℂ) * I * (∑ j, F x j)) *
      exp (2 * (Real.pi : ℂ) * I * ((a : ℂ) * r t / b)) := by
    rw [← add_sum_erase _ (F (g x)) (mem_univ t), ← add_sum_erase _ (F x) (mem_univ t), low,
      mul_add, exp_add, mul_add, exp_add]
    unfold F
    rw [top, Nat.cast_mul, Nat.cast_mul, phase_mod bp, phase_mod bp,
      ← exp_add, ← exp_add, ← exp_add]
    push_cast
    congr 1
    unfold B
    ring
  change exp (_ * (∑ j, F (g x) j)) * _ = _
  rw [ch, ph, map_mul, ← exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast, map_natCast]
  change _ = exp (_ * (↑((a : ℤ) * (r t : ℤ) - c) / (b : ℂ))) * (exp (_ * (∑ j, F x j)) * _)
  push_cast
  rw [show 2 * (Real.pi : ℂ) * I * ((a * (r t : ℂ) - c) / b) =
      2 * (Real.pi : ℂ) * I * (a * (r t : ℂ) / b) +
      2 * (Real.pi : ℂ) * -I * ((c : ℂ) / b) by ring, exp_add]
  ring
