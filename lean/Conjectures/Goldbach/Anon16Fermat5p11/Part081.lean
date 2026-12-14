import Conjectures.Goldbach.Anon16Fermat5p11.Part074

noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField Module
open scoped NumberField Real nonZeroDivisors
local instance hirSmall : Fact (Irreducible F511Half.f) := F511Quintic.hir

private theorem tiny2 {L : Type*} [Field L] (t : L) (h : g t = 0)
    (h2 : (2:L) = 0) (hp : t^4 = t) : False := by
  unfold g at h
  apply one_ne_zero (α:=L)
  linear_combination h + (t+1)*hp - (t^5+t^4-2*t^3-2*t^2+t)*h2

private theorem tiny3 {L : Type*} [Field L] (t : L) (h : g t = 0)
    (h3 : (3:L) = 0) (hp : t^3 = t) : False := by
  unfold g at h
  apply one_ne_zero (α:=L)
  linear_combination (t^2+1)*h + (-t^4-t^3-t^2+t)*hp + (t^5+t^2-t)*h3

theorem tiny {L : Type*} [Field L] [Fintype L] (t : L) (h : g t = 0) :
    5 ≤ Fintype.card L := by
  by_contra! e
  have hl := Fintype.one_lt_card (α:=L)
  have hc := Nat.cast_card_eq_zero L
  have hp := FiniteField.pow_card t
  rcases (by omega : Fintype.card L = 2 ∨ Fintype.card L = 3 ∨ Fintype.card L = 4) with n|n|n
  · rw [n] at hc hp
    apply tiny2 t h (by simpa using hc)
    rw [show 4 = (2:ℕ)*2 by decide,pow_mul,hp,hp]
  · rw [n] at hc hp
    exact tiny3 t h (by simpa using hc) hp
  · rw [n] at hc hp
    have hz : (2:L)^2=0 := by rw [show (2:L)^2=4 by ring]; simpa using hc
    exact tiny2 t h (sq_eq_zero_iff.mp hz) hp

theorem no_small_ideal {I : (Ideal O)⁰} (h : (I:Ideal O).IsPrime) :
    5 ≤ Ideal.absNorm (I:Ideal O) := by
  let P : Ideal O := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  let _ : Finite (O ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  let _ := Fintype.ofFinite (O ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  change 5 ≤ Ideal.absNorm P
  rw [hcard]
  apply tiny (Ideal.Quotient.mk P theta)
  simpa only [g,map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
     congrArg (Ideal.Quotient.mk P) theta_eq

theorem class_of_discr (hd : (NumberField.discr K).natAbs ≤ 11^4) :
    IsPrincipalIdealRing O := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hm
  have hd' : |(NumberField.discr K:ℝ)| ≤ 11^4 := by
    have hc : |NumberField.discr K| ≤ 11^4 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd
    exact_mod_cast hc
  have hs : √|(NumberField.discr K:ℝ)| ≤ 121 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  have hx : 5 ≤ (Ideal.absNorm (I:Ideal O):ℝ) := by exact_mod_cast no_small_ideal hI
  rw [degree,totally_real] at hm
  norm_num [Nat.factorial] at hm
  linarith

end F511Quintic
