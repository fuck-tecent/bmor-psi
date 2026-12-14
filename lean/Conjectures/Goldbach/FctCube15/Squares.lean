import Mathlib.Tactic
import Mathlib.RingTheory.Int.Basic

namespace FctCube15

private theorem pow_rem (z k : ℤ) (n : ℕ) : z^n % k = (z % k)^n % k :=
  (show z ≡ z % k [ZMOD k] from (Int.emod_emod z k).symm).pow n

private theorem fourth_eight (z : ℤ) : z^4 % 8 = z % 2 := by
  rw [pow_rem]
  have h : z % 2 = z % 8 % 2 := by omega
  rw [h]
  have h₀ := Int.emod_nonneg z (by decide : (8:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 8)
  interval_cases z % 8 <;> decide

private theorem sq_eight (z : ℤ) : z^2 % 8 = 0 ∨ z^2 % 8 = 1 ∨ z^2 % 8 = 4 := by
  rw [pow_rem]
  have h₀ := Int.emod_nonneg z (by decide : (8:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 8)
  interval_cases z % 8 <;> decide

private theorem sq_three (z : ℤ) : z^2 % 3 = 0 ∨ z^2 % 3 = 1 := by
  rw [pow_rem]
  have h₀ := Int.emod_nonneg z (by decide : (3:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3)
  interval_cases z % 3 <;> decide

theorem modGH {v w : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2) :
    (v^4+30*v^2*w^2+45*w^4) % 3 = 1 ∧ (5*v^4+30*v^2*w^2+9*w^4) % 3 = 2 ∧
    (v % 2 = 0 → (v^4+30*v^2*w^2+45*w^4) % 8 = 5 ∧ (5*v^4+30*v^2*w^2+9*w^4) % 8 = 1) ∧
    (v % 2 = 1 → (v^4+30*v^2*w^2+45*w^4) % 8 = 1 ∧ (5*v^4+30*v^2*w^2+9*w^4) % 8 = 5) := by
  have h₁ : v^4 % 3 = 1 := by
    rw [pow_rem]
    rcases (show v % 3 = 1 ∨ v % 3 = 2 by omega) with h|h <;> rw [h] <;> decide
  have h₂ : (2:ℤ) ∣ v*w := by
    rcases (show (2:ℤ) ∣ v ∨ (2:ℤ) ∣ w by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have h₄ : (4:ℤ) ∣ v^2*w^2 := by
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd h₂ 2
  have hv := fourth_eight v
  have hw := fourth_eight w
  have mv : v^4 ≡ v % 2 [ZMOD 8] := by unfold Int.ModEq; rw [hv]; omega
  have mw : w^4 ≡ w % 2 [ZMOD 8] := by unfold Int.ModEq; rw [hw]; omega
  have mm : 30*(v^2*w^2) ≡ 0 [ZMOD 8] := by
    obtain ⟨u,hu⟩ := h₄
    rw [hu]
    unfold Int.ModEq
    omega
  have mg := (mv.add mm).add (mw.mul_left 45)
  have mh := ((mv.mul_left 5).add mm).add (mw.mul_left 9)
  unfold Int.ModEq at mg mh
  rw [mul_assoc 30, mg, mh]
  refine ⟨by omega,by omega,?_,?_⟩
  · intro h
    rw [h,show w % 2 = 1 by omega]
    decide
  · intro h
    rw [h,show w % 2 = 0 by omega]
    decide

private theorem nonneg_square {F b z : ℤ} (hF : 0 ≤ F) (hc : IsCoprime b F)
    (he : F*b=z^2) : ∃ r : ℤ, F = r^2 := by
  obtain ⟨r,h|h⟩ := Int.sq_of_isCoprime hc.symm he
  · exact ⟨r,h⟩
  · exact ⟨r, by nlinarith [sq_nonneg r]⟩

private theorem split_five {x A B F k s : ℤ} (hc : IsCoprime x A)
    (hk : IsCoprime k F) (hF : 0 ≤ F) (e : F=5*A+x^2*B) (hs : k*s^2=x*F) :
    ∃ r : ℤ, F = r^2 ∨ F = 5*r^2 := by
  have he : F*(k*x)=(k*s)^2 := by linear_combination -k*hs
  by_cases h : (5:ℤ) ∣ x
  · obtain ⟨u,hu⟩ := h
    let D := A+x*(u*B)
    have hd : F=5*D := by dsimp [D]; rw [e,hu]; ring
    have hx : IsCoprime x D := hc.add_mul_left_right _
    have h5 : IsCoprime 5 D := hx.of_isCoprime_of_dvd_left ⟨u,hu⟩
    have hkd : IsCoprime k D := hk.of_isCoprime_of_dvd_right (hd.symm ▸ dvd_mul_left D 5)
    obtain ⟨r,hr⟩ := nonneg_square (by omega : 0 ≤ D)
      (h5.mul_left (hkd.mul_left hx)) (show D*(5*(k*x))=(k*s)^2 by rw [← he,hd]; ring)
    exact ⟨r,.inr (by rw [hd,hr])⟩
  · have h5 : IsCoprime x 5 :=
      ((show Prime (5:ℤ) from Nat.prime_iff_prime_int.mp Nat.prime_five).coprime_iff_not_dvd.mpr h).symm
    have hx : IsCoprime x F := by
      rw [e,sq,mul_assoc x]
      exact (h5.mul_right hc).add_mul_left_right _
    obtain ⟨r,hr⟩ := nonneg_square hF (hk.mul_left hx) he
    exact ⟨r,.inl hr⟩

theorem splitG {v w k s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (hk : k=1 ∨ k=2) (hs : k*s^2 = v*(v^4+30*v^2*w^2+45*w^4)) :
    ∃ r : ℤ, v^4+30*v^2*w^2+45*w^4 = r^2 ∨ v^4+30*v^2*w^2+45*w^4 = 5*r^2 := by
  have h9 : IsCoprime v 9 :=
    (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right (n := 2)
  refine split_five (B:=v^2+30*w^2) (h9.mul_right (hc.pow_right (n := 4))) ?_
    (by positivity) (by ring) hs
  rcases hk with rfl|rfl
  · exact isCoprime_one_left
  · have ⟨_,_,he,ho⟩ := modGH h3 hp
    exact Int.prime_two.coprime_iff_not_dvd.mpr (by omega)

theorem splitH {v w k s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (hk : k=1 ∨ k=2) (hs : k*s^2 = w*(5*v^4+30*v^2*w^2+9*w^4)) :
    ∃ r : ℤ, 5*v^4+30*v^2*w^2+9*w^4 = r^2 ∨ 5*v^4+30*v^2*w^2+9*w^4 = 5*r^2 := by
  refine split_five (B:=30*v^2+9*w^2) (hc.symm.pow_right (n := 4)) ?_
    (by positivity) (by ring) hs
  rcases hk with rfl|rfl
  · exact isCoprime_one_left
  · have ⟨_,_,he,ho⟩ := modGH h3 hp
    exact Int.prime_two.coprime_iff_not_dvd.mpr (by omega)

theorem excludeG {v w s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hv : v % 2 = 0) (hw : w % 2 = 1) (hs : 2*s^2 = v*(v^4+30*v^2*w^2+45*w^4)) : False := by
  have hp : v % 2 ≠ w % 2 := by omega
  have ⟨hg,_,he,_⟩ := modGH h3 hp
  have hg' := (he hv).1
  obtain ⟨r,h|h⟩ := splitG hc h3 hp (.inr rfl) hs
  · have := sq_eight r; omega
  · have := sq_three r; omega

theorem excludeH {v w t : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hv : v % 2 = 0) (hw : w % 2 = 1) (ht : t^2 = w*(5*v^4+30*v^2*w^2+9*w^4)) : False := by
  have hp : v % 2 ≠ w % 2 := by omega
  have ⟨_,hh,he,_⟩ := modGH h3 hp
  have hh' := (he hv).2
  obtain ⟨r,h|h⟩ := splitH hc h3 hp (.inl rfl) ((one_mul _).trans ht)
  · have := sq_three r; omega
  · have := sq_eight r; omega

theorem residualG {v w s : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (hs : s^2 = v*(v^4+30*v^2*w^2+45*w^4)) :
    ∃ m r : ℤ, v=m^2 ∧ v^4+30*v^2*w^2+45*w^4 = r^2 := by
  have hg := (modGH h3 hp).1
  obtain ⟨r,hr|hr⟩ := splitG hc h3 hp (.inl rfl) ((one_mul _).trans hs)
  · rw [hr] at hs hg
    have hs' : IsSquare (v*r^2) := (isSquare_iff_exists_sq _).mpr ⟨s,hs.symm⟩
    obtain ⟨m,hm⟩ := (isSquare_iff_exists_sq _).mp
      (IsSquare.of_mul_right (by omega : r^2 ≠ 0) hs' (IsSquare.sq r))
    exact ⟨m,r,hm,hr⟩
  · have := sq_three r; omega

theorem residualH {v w t : ℤ} (hc : IsCoprime v w) (h3 : ¬(3:ℤ) ∣ v)
    (hp : v % 2 ≠ w % 2) (ht : 2*t^2 = w*(5*v^4+30*v^2*w^2+9*w^4)) :
    ∃ m r : ℤ, w=10*m^2 ∧ 5*v^4+30*v^2*w^2+9*w^4 = 5*r^2 := by
  have hh := (modGH h3 hp).2.1
  obtain ⟨r,hr|hr⟩ := splitH hc h3 hp (.inr rfl) ht
  · have := sq_three r; omega
  · rw [hr] at ht hh
    have ht' : IsSquare (10*w*r^2) :=
      (isSquare_iff_exists_sq _).mpr ⟨2*t, by linear_combination -2*ht⟩
    obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp
      (IsSquare.of_mul_right (by omega : r^2 ≠ 0) ht' (IsSquare.sq r))
    have hp5 : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
    have hd2 : (2:ℤ) ∣ a := Int.prime_two.dvd_of_dvd_pow (by omega : (2:ℤ) ∣ a^2)
    have hd5 : (5:ℤ) ∣ a := hp5.dvd_of_dvd_pow (by omega : (5:ℤ) ∣ a^2)
    obtain ⟨m,hm⟩ := (show (10:ℤ) ∣ a by omega)
    rw [hm,mul_pow] at ha
    norm_num at ha
    exact ⟨m,r,by omega,hr⟩

end FctCube15
