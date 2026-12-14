import Conjectures.Goldbach.Anon16Fermat5p7.Part022

noncomputable section
namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField
local instance dprimeSound : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

theorem Vec.int_mul (v w : Vec) : (v.mul w).int = v.int * w.int := by
  apply Subtype.ext
  change ((v.mul w).int : D7Field) = (v.int : D7Field)*(w.int : D7Field)
  rw [Vec.coe_int,Vec.val_mul,Vec.coe_int,Vec.coe_int]

theorem Vec.int_seventh (v : Vec) : v.seventh.int = v.int^7 := by
  simp only [Vec.seventh,Vec.int_mul]
  ring

variable {F : Type*} [Field F] {p : ℕ} [CharP F p] (φ : 𝓞 D7Field →+* F)

theorem Vec.map_vanish (v : Vec) (h : v.vanish p = true) : φ v.int = 0 := by
  simp only [Vec.vanish,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  have hz {m : ℤ} (hm : m % p=0) : (m:F) = 0 := by
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero hm
    rw [hk,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero F p,zero_mul]
  simp only [Vec.int,map_add,map_mul,map_intCast,hz h0,hz h1,hz h2,hz h3,hz h4,
    hz h5,hz h6,zero_mul,add_zero]

theorem Vec.scale (v : Vec) :
    32*v.int = 32*(v.v0:𝓞 D7Field) + 32*v.v1*a + 16*v.v2*a^2 + 8*v.v3*a^3 +
    4*v.v4*a^4 + 2*v.v5*a^5 + v.v6*a^6 := by
  apply (show Function.Injective (algebraMap (𝓞 D7Field) D7Field) from fun _ _ h => Subtype.ext h)
  have he : algebraMap (𝓞 D7Field) D7Field v.int = v.val := v.coe_int
  have ha : algebraMap (𝓞 D7Field) D7Field a = alpha := rfl
  simp only [map_add,map_mul,map_pow,map_ofNat,map_intCast,he,ha,Vec.val,t]
  ring

theorem Vec.map_eval (v : Vec) (hp : p.Prime) (hp2 : p ≠ 2)
    (r : ℕ) (hr : φ a = r) (he : v.eval32 r % p = 0) : φ v.int = 0 := by
  have h2 : (2:F) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  have h32 : (32:F) ≠ 0 := by rw [show (32:F) = 2^5 by norm_num]; exact pow_ne_zero _ h2
  have hg : 32*φ v.int = (v.eval32 r : F) := by
    have hm := congrArg φ v.scale
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_intCast,hr,Vec.eval32,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using hm
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero he
  rw [hk,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero F p,zero_mul] at hg
  exact (mul_eq_zero.mp hg).resolve_left h32

theorem Cert.principal {P : Ideal (𝓞 D7Field)} (c : Cert)
    (hc : c.good (Ideal.absNorm P) = true) (hm : c.v.int ∈ P) :
    Submodule.IsPrincipal P := by
  simp only [Cert.good,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at hc
  obtain ⟨⟨⟨hv,hp⟩,hle⟩,hw⟩ := hc
  have hN : Ideal.absNorm (Ideal.span {c.v.int}) = c.w.v0.natAbs := by
    rw [Ideal.absNorm_span_singleton,c.v.norm c.w hv hw,Int.natAbs_neg]
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hm)
  rw [hJ,map_mul] at hN
  have h1 : Ideal.absNorm J = 1 := by
    have hpos : 0 < Ideal.absNorm P := hp.trans_le hle
    have hne : Ideal.absNorm J ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hN
      omega
    have ht := (Nat.mul_le_mul_left_iff hpos).mp
      (show Ideal.absNorm P * Ideal.absNorm J ≤ Ideal.absNorm P * 1 by
        rw [hN,mul_one]; exact hle)
    omega
  rw [Ideal.absNorm_eq_one_iff.mp h1, Ideal.mul_top] at hJ
  exact ⟨c.v.int, hJ.symm⟩


private theorem many_sound {cs : List Cert} {q : ℕ}
    (hc : cs.all (Cert.good q) = true) (hz : φ (prods cs).int = 0) :
    ∃ c : Cert, c.good q = true ∧ φ c.v.int = 0 := by
  induction cs with
  | nil =>
    have ho : (prods []).int = 1 := by simp [prods,Vec.int]
    rw [ho,map_one] at hz
    exact (one_ne_zero hz).elim
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hc
    rw [prods, Vec.int_mul, map_mul] at hz
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨c,hc.1,h⟩
    · exact ih hc.2 h

private theorem pow_simplify [Fintype F] (x : F) (k : ℕ) :
    x^(1+k*(Fintype.card F-1)) = x := by
  by_cases hx : x = 0
  · rw [hx,zero_pow (by omega)]
  · rw [pow_add, pow_one, Nat.mul_comm k, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx,
      one_pow,mul_one]

theorem Row.sound [Fintype F] (hp : p.Prime) (r : Row)
    (hr : r.check p (Fintype.card F) = true) :
    ∃ c : Cert, c.good (Fintype.card F) = true ∧ φ c.v.int = 0 := by
  have h7 : (φ a)^7 = 320 := by rw [← map_pow,a_power,map_ofNat]
  cases r with
  | ram c =>
    simp only [Row.check, Bool.and_eq_true] at hr
    have h := Vec.map_vanish φ c.v.seventh hr.2
    rw [Vec.int_seventh,map_pow] at h
    exact ⟨c,hr.1,eq_zero_of_pow_eq_zero h⟩
  | empty =>
    simp only [Row.check, Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hr
    obtain ⟨⟨⟨h2,h5⟩,he⟩,hne⟩ := hr
    have hn : φ a ≠ 0 := by
      intro hz
      have h := (CharP.cast_eq_zero_iff F p 320).mp (by simpa [hz] using h7.symm)
      rw [show 320=2^6*5 by decide] at h
      rcases hp.dvd_mul.mp h with hd|hd
      · exact h2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd)).symm
      · exact h5 (((by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp hd).symm
    exfalso
    apply hne
    apply (CharP.cast_eq_iff_mod_eq F p).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,←h7,←pow_mul,he,
      FiniteField.pow_card_sub_one_eq_one _ hn,Nat.cast_one]
  | many cs =>
    simp only [Row.check, Bool.and_eq_true] at hr
    exact many_sound φ hr.1 (Vec.map_vanish φ (prods cs) hr.2)
  | one s k c =>
    simp only [Row.check, Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨hp2,hs⟩,he⟩,hc⟩,hval⟩ := hr
    have hs7 := (CharP.cast_eq_iff_mod_eq F p).mpr hs
    rw [Nat.cast_pow,Nat.cast_ofNat,←h7] at hs7
    obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero he
    have ha : φ a = s := by
      calc
        _ = φ a ^ (1+k*(Fintype.card F-1)) := (pow_simplify _ _).symm
        _ = (s:F) ^ (1+k*(Fintype.card F-1)) := by rw [hd,pow_mul,pow_mul,hs7]
        _ = _ := pow_simplify _ _
    exact ⟨c,hc,Vec.map_eval φ c.v hp hp2 s ha hval⟩

end Fermat57.DSeptic
