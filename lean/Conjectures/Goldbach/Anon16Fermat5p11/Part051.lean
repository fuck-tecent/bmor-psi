import Conjectures.Goldbach.Anon16Fermat5p11.Part039
import Conjectures.Goldbach.Anon16Fermat5p11.Part015

/-! The local consequences of a simultaneous eleventh power in the real quadratic ring. -/
namespace F511Twist

open Fermat511
variable {q : ℕ} {a : Fin 11} {u b v w : ℤ} {n : ℕ}

def LocalPower (p : ZMod q) (a : Fin 11) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^11 = ((v : ZMod q)+(2*p-1)*5^19*(u:ZMod q)^22) * p^a.val

structure AllLocal (a : Fin 11) (u v : ℤ) : Prop where
  at89L : LocalPower (10 : ZMod 89) a u v
  at89R : LocalPower (80 : ZMod 89) a u v
  at419L : LocalPower (21 : ZMod 419) a u v
  at419R : LocalPower (399 : ZMod 419) a u v
  at121L : LocalPower (37 : ZMod 121) a u v
  at121R : LocalPower (85 : ZMod 121) a u v

private theorem inverse (h : IsCoprime (q : ℤ) u) :
    ∃ j : ZMod q, (u:ZMod q)*j = 1 := by
  obtain ⟨s,t,ht⟩ := h
  refine ⟨t, ?_⟩
  rw [mul_comm]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_add, Int.cast_one] using congrArg (fun i : ℤ => (i: ZMod q)) ht

private theorem axis_nonzero [Fact q.Prime] (h4 : (4:ZMod q) ≠ 0)
    (hd : DWitness u b v w) (hu : (u : ZMod q) = 0) : (v : ZMod q) ≠ 0 := by
  have hb : (b:ZMod q) ≠ 0 := by
    intro hb
    obtain ⟨s,t,ht⟩ := hd.coprime
    have h := congrArg (fun i : ℤ => (i : ZMod q)) ht
    simp [hu,hb] at h
  intro hv
  apply mul_ne_zero h4 (pow_ne_zero 11 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^11)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 22 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^11 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^11)) :
    test n (coord ((w:ZMod q)*j^11) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^20*(u:ZMod q)^22 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^11) p a = 4*(t*j^2)^11 := by
    calc
      _ = ((w:ZMod q)^2*j^22 + (5^20+2*(2*p-1)*5^19)*((u:ZMod q)*j)^22) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^22 * (((v:ZMod q)+(2*p-1)*5^19*(u:ZMod q)^22) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

private theorem nz89 : (4 : ZMod 89) ≠ 0 := by decide
private theorem nz419 : (4 : ZMod 419) ≠ 0 := by decide

theorem sieve89 (hd : DWitness u b v w) (ht : AllLocal a u v) : a=0 ∨ a=7 := by
  have : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  by_cases h : (89:ℤ) ∣ u
  · have hu : (u:ZMod 89) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 89).mpr h
    exact Or.inl (check89zero a _ (axis_nonzero nz89 hd hu)
      (axis_test hu ht.at89L pass89) (axis_test hu ht.at89R pass89))
  · have cp : IsCoprime ((89:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 89)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check89 a _ (coord_test hd hj ht.at89L pass89) (coord_test hd hj ht.at89R pass89)

theorem sieve419 (hd : DWitness u b v w) (ht : AllLocal 7 u v) : False := by
  have : Fact (Nat.Prime 419) := ⟨by norm_num⟩
  by_cases h : (419:ℤ) ∣ u
  · have hu : (u:ZMod 419) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 419).mpr h
    exact check419zero _ (axis_nonzero nz419 hd hu)
      (axis_test hu ht.at419L pass419) (axis_test hu ht.at419R pass419)
  · have cp : IsCoprime ((419:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 419)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check419 _ (coord_test hd hj ht.at419L pass419) (coord_test hd hj ht.at419R pass419)

theorem sieve121 (hd : DWitness u b v w) (ht : AllLocal 0 u v) : (11:ℤ) ∣ u := by
  by_contra h
  have cp : IsCoprime ((121:ℕ):ℤ) u := by
    rw [show ((121:ℕ):ℤ) = ((11:ℕ):ℤ)^2 by norm_num]
    exact ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).coprime_iff_not_dvd.mpr h).pow_left
  obtain ⟨j,hj⟩ := inverse cp
  exact check121 _ (coord_test hd hj ht.at121L pass121) (coord_test hd hj ht.at121R pass121)

theorem local_sieve (hd : DWitness u b v w) (ht : AllLocal a u v) : a = 0 ∧ (11:ℤ) ∣ u := by
  rcases sieve89 hd ht with rfl|rfl
  · exact ⟨rfl, sieve121 hd ht⟩
  · exact False.elim (sieve419 hd ht)

end F511Twist
