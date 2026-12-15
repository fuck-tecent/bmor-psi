import Conjectures.Goldbach.Anon16Fermat7p11.Part12Units

noncomputable section
namespace F711.UnitCert
open Polynomial NumberField F711.Dyadic

section
variable {F R : Type} [Field F] [CommRing R]
  (f : F →+* R) (x : R) (h : x^11 = 0) (hn : x^10 ≠ 0)

include h hn in
theorem low_zero (p : F[X]) (k : ℕ) (hk : k ≤ 10)
    (hp : eval₂RingHom f x p * x^(10-k) = 0) : p.coeff k = 0 := by
  have hc : p.coeff 0 = 0 := by
    have e := congrArg (fun a => eval₂RingHom f x a * x^10) (divX_mul_X_add p)
    have e' : eval₂RingHom f x p * x^10 = 0 := by
      rw [show 10 = 10-k+k by omega, pow_add, ← mul_assoc, hp, zero_mul]
    rw [e',map_add,map_mul,coe_eval₂RingHom,eval₂_X,eval₂_C,add_mul,mul_assoc,
      ← pow_succ',h,mul_zero,zero_add] at e
    by_contra he
    exact hn ((IsUnit.map f (isUnit_iff_ne_zero.mpr he)).mul_right_eq_zero.mp e)
  cases k with
  | zero => exact hc
  | succ k =>
    rw [← coeff_divX]
    refine low_zero p.divX k (by omega) ?_
    rw [← divX_mul_X_add p,hc,map_zero,add_zero,map_mul,coe_eval₂RingHom,eval₂_X,
        mul_assoc,← pow_succ',show 10-(k+1)+1 = 10-k by omega] at hp
    exact hp

include h hn in
theorem ker_low (p q : F[X]) (hp : eval₂RingHom f x p = eval₂RingHom f x q) :
    X^11 ∣ p-q := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  apply low_zero f x h hn _ _ (by omega)
  rw [map_sub,hp,sub_self,zero_mul]

include h hn in
theorem onto [Finite F] [Finite R] (hc : Nat.card R = Nat.card F ^ 11) :
    Function.Surjective (eval₂RingHom f x) := by
  classical
  let P (a : Fin 11 → F) : F[X] := ∑ i, C (a i) * X^i.val
  have co (a : Fin 11 → F) (i : Fin 11) : (P a).coeff i = a i := by
    simp [P,coeff_C_mul,coeff_X_pow,Fin.val_inj]
  have hi : Function.Injective (fun a => eval₂RingHom f x (P a)) := by
    intro a b hab
    funext i
    have e := X_pow_dvd_iff.mp (ker_low f x h hn _ _ hab) i.val i.isLt
    rwa [coeff_sub,co,co,sub_eq_zero] at e
  have hb := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi,by rw [Nat.card_fun,Nat.card_fin,hc]⟩
  intro y
  obtain ⟨a,ha⟩ := hb.2 y
  exact ⟨P a,ha⟩

include h hn in
theorem diff_exists (hs : Function.Surjective (eval₂RingHom f x)) :
    ∃ D : R → R, (∀ y z, D (y*z) = D y * z + y * D z) ∧
      ∀ p, D (eval₂RingHom f x p) = eval₂RingHom f x (X * derivative p) := by
  let g := eval₂RingHom f x
  have hs2 := hs
  choose rep hr using hs2
  let D (y : R) := g (X * derivative (rep y))
  have spec (p : F[X]) : D (g p) = g (X * derivative p) := by
    apply sub_eq_zero.mp
    change g (X * derivative (rep (g p))) - g (X * derivative p) = 0
    obtain ⟨q,hq⟩ := ker_low f x h hn (rep (g p)) p (hr _)
    rw [← map_sub,← mul_sub,← map_sub,hq,derivative_mul,derivative_X_pow]
    have hx : g (X^11) = 0 := by rw [map_pow]; exact (congrArg (· ^ 11) (eval₂_X f x)).trans h
    rw [show (X : F[X]) * (C (↑(11:ℕ)) * X ^ (11-1) * q + X^11 * derivative q) =
      X^11 * (C 11 * q + X * derivative q) by norm_num; ring,map_mul,hx,zero_mul]
  refine ⟨D,?_,spec⟩
  intro y z
  obtain ⟨p,rfl⟩ := hs y
  obtain ⟨q,rfl⟩ := hs z
  change D (g p * g q) = D (g p) * g q + g p * D (g q)
  rw [← map_mul,spec,spec,spec,derivative_mul,map_mul,map_add,map_mul,map_mul,map_mul,map_mul]
  ring
end

theorem two_zero (E : Type) [Field E] : (2 : Residue E) = 0 := by
  rw [← map_ofNat (red E) 2]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

abbrev F8 := Residue K
local instance : basePrime.IsMaximal := base_maximal
local instance : Field F8 := Ideal.Quotient.field basePrime

def embed (E : Type) [Field E] [Algebra K E] : F8 →+* Residue E :=
  Ideal.Quotient.lift basePrime ((red E).comp (algebraMap (𝓞 K) (𝓞 E))) (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,map_ofNat,two_zero,zero_mul])

def theta : F8 := red K D4.θ

theorem theta_cubic : theta^3+theta^2-2*theta-1 = 0 := by
  have e := congrArg (red K) D4.cubic_θ
  rw [map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,map_zero] at e
  exact e

theorem card_f : Nat.card F8 = 8 := (Ideal.absNorm_eq_natCard basePrime).symm.trans base_norm

theorem card_r (E : Type) [Field E] [NumberField E] (h : Module.finrank ℚ E = 33) :
    Nat.card (Residue E) = 8^11 := by
  rw [Residue,← Ideal.absNorm_eq_natCard]
  simpa [RingOfIntegers.rank,h] using (Ideal.absNorm_span_natCast (S := 𝓞 E) 2)

theorem nil_index {E : Type} [Field E] [NumberField E] [Nontrivial (Residue E)]
    (a b : 𝓞 E) (ha : a^11 = 2*b) (hb : IsUnit (red E b)) :
    red E a ^ 11 = 0 ∧ red E a ^ 10 ≠ 0 := by
  have h : red E a ^ 11 = 0 := by rw [← map_pow,ha,map_mul,map_ofNat,two_zero,zero_mul]
  refine ⟨h,fun h0 => ?_⟩
  rw [← map_pow] at h0
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have he : b = y * a := by
    apply mul_left_cancel₀ (show (2:𝓞 E) ≠ 0 by norm_num)
    rw [← ha,pow_succ,hy,mul_assoc]
  rw [he,map_mul] at hb
  exact ((isUnit_of_mul_isUnit_right hb).pow 11).ne_zero h

end F711.UnitCert
