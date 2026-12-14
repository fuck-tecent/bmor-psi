import Mathlib

open Finset

set_option maxHeartbeats 3000000 in

theorem Conjectures.Goldbach.OrigB54OddDirichletGoldbachProjectionChenInner : (letI := Classical.propDecidable;
∀ (N : ℕ) [NeZero N], Even N → 4 ≤ N →
  let U : Finset ℕ := (Finset.Icc 1 (N - 1)).filter (fun n => Nat.Coprime n N)
  let OddChars : Finset (DirichletCharacter ℂ N) :=
    Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1 : ZMod N) = -1)
  (∀ (F : ℕ → ℝ),
    let S : DirichletCharacter ℂ N → ℂ := fun χ => U.sum (fun n => ((F n : ℝ) : ℂ) * χ (n : ZMod N))
    U.sum (fun n => (U.filter (fun m => n + m = N)).sum (fun m => F n * F m)) =
      U.sum (fun n => (F n) ^ 2) - (2 / (Nat.totient N : ℝ)) * OddChars.sum (fun χ => ‖S χ‖ ^ 2)) ∧
  (∀ (P1 P2 : Finset ℕ), P1 ⊆ U → P2 ⊆ U → Disjoint P1 P2 →
    let S1 : DirichletCharacter ℂ N → ℂ := fun χ => P1.sum (fun n => χ (n : ZMod N))
    let S2 : DirichletCharacter ℂ N → ℂ := fun χ => P2.sum (fun n => χ (n : ZMod N))
    (2 / (Nat.totient N : ℝ)) * OddChars.sum (fun χ => ((S1 χ) * star (S2 χ)).re) =
      - ((P1.sum (fun n => (P2.filter (fun m => n + m = N)).card) : ℕ) : ℝ))) := by
  classical
  intro N inst _ hN U O
  have ht : (N.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N)).ne'
  have kernel (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      2 / (N.totient : ℝ) * ∑ χ ∈ O, (χ (x : ZMod N) * star (χ (y : ZMod N))).re =
      (if x = y then 1 else 0) - (if x + y = N then 1 else 0) := by
    simp only [U, mem_filter] at hx hy
    obtain ⟨bx, _⟩ := hx
    obtain ⟨by', cy⟩ := hy
    rw [mem_Icc] at bx by'
    have uy := (ZMod.isUnit_iff_coprime y N).mpr cy
    have h1 : ((y : ZMod N) = x) ↔ x = y :=
      ⟨fun h => ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega) |>.symm,
       fun h => by rw [h]⟩
    have h2 : ((y : ZMod N) = -(x : ZMod N)) ↔ x + y = N := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      constructor
      · intro hd
        have hle := Nat.le_of_dvd (by omega : 0 < x+y) hd
        by_contra hne
        have hh := Nat.le_of_dvd (by omega : 0 < x+y-N) (Nat.dvd_sub hd (dvd_refl N))
        omega
      · intro e; rw [e]
    have hc : (2 : ℂ) * ∑ χ ∈ O, χ (x : ZMod N) * star (χ (y : ZMod N)) =
        (if x = y then (N.totient : ℂ) else 0) - (if x + y = N then (N.totient : ℂ) else 0) := by
      have e1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ uy (x : ZMod N)
      have e2 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ uy (-(x : ZMod N))
      simp only [h1, h2] at e1 e2
      rw [← e1, ← e2, ← sum_sub_distrib]
      unfold O
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [MulChar.star_apply', MulChar.inv_apply,
        ← ZMod.inv_eq_of_mul_eq_one N _ _ (Ring.mul_inverse_cancel _ uy),
        show -(x : ZMod N) = -1 * (x : ZMod N) by ring, map_mul]
      rcases DirichletCharacter.even_or_odd χ with h|h
      · unfold DirichletCharacter.Even at h
        norm_num [h]
      · unfold DirichletCharacter.Odd at h
        rw [ite_eq_left h, h]
        ring
    have hr := congrArg Complex.re hc
    rw [Complex.mul_re] at hr
    simp only [Complex.re_sum, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.sub_re, apply_ite Complex.re, Complex.natCast_re,
      Complex.zero_re] at hr
    rw [div_mul_eq_mul_div, hr]
    split_ifs <;> field_simp <;> ring
  letI := Classical.propDecidable
  have bil (P Q : Finset ℕ) (hp : P ⊆ U) (hq : Q ⊆ U) (F : ℕ → ℝ) :
      2 / (N.totient : ℝ) * ∑ χ ∈ O,
        ((∑ x ∈ P, (F x : ℂ) * χ (x : ZMod N)) *
          star (∑ y ∈ Q, (F y : ℂ) * χ (y : ZMod N))).re =
      (∑ x ∈ P, ∑ y ∈ Q, if x = y then F x * F y else 0) -
      (∑ x ∈ P, ∑ y ∈ Q.filter (fun y => x + y = N), F x * F y) := by
    simp only [star_sum, sum_mul]
    simp only [mul_sum, Complex.re_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    have e (χ : DirichletCharacter ℂ N) :
        ((F x : ℂ) * χ (x : ZMod N) * star ((F y : ℂ) * χ (y : ZMod N))).re =
          (F x * F y) * (χ (x : ZMod N) * star (χ (y : ZMod N))).re := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal,
        show (F x : ℂ) * χ (x : ZMod N) * ((starRingEnd ℂ) (χ (y : ZMod N)) * (F y : ℂ)) =
          ((F x * F y : ℝ) : ℂ) * (χ (x : ZMod N) * (starRingEnd ℂ) (χ (y : ZMod N))) by push_cast; ring,
        Complex.re_ofReal_mul]
    simp only [e, ← mul_sum]
    rw [mul_left_comm, kernel x (hp hx) y (hq hy)]
    split_ifs <;> ring
  constructor
  · intro F S
    have h := bil U U (fun _ h => h) (fun _ h => h) F
    have e (χ : DirichletCharacter ℂ N) : (S χ * star (S χ)).re = ‖S χ‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    have d (x) (hx : x ∈ U) : (∑ y ∈ U, if x = y then F x * F y else 0) = F x ^ 2 := by
      simp [hx, pow_two]
    rw [sum_congr rfl d] at h
    simp only [← e]
    rw [show (2 / (N.totient : ℝ)) * ∑ χ ∈ O, (S χ * star (S χ)).re = _ from h]
    simp only [sum_filter]
    ring
  · intro P Q hp hq hd S T
    have h := bil P Q hp hq (fun _ => 1)
    have d (x) (hx : x ∈ P) : (∑ y ∈ Q, if x = y then (1 : ℝ) * 1 else 0) = 0 := by
      exact sum_eq_zero fun y hy => ite_eq_right (fun (e : x = y) => disjoint_left.mp hd hx (e.symm ▸ hy))
    rw [sum_congr rfl d] at h
    simpa [S, T] using h
