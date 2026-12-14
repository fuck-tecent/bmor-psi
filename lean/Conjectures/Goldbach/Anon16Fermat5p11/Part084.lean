import Conjectures.Goldbach.Anon16Fermat5p11.Part079
import Conjectures.Goldbach.Anon16Fermat5p11.Part025

namespace Fermat511.UnitCert
open Fermat511.C11 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 11) (he : b^11=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (11:ℕ))).injective
    change (Algebra.norm ℤ b)^11 = (2:ℤ)^11
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible

theorem unit_square_or_gap (hd : Module.finrank ℚ K = 11) (he : b^11=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r ≤ 5, Gap b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hx : (b:K)^11=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full hb he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,hn,g⟩ := hs i j hij
    apply g.no_square hb he (by omega) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd hx hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,hn,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  refine Or.inr ⟨n,hn,?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.mul_square hb (unit_not_dvd hb v)

end Fermat511.UnitCert
