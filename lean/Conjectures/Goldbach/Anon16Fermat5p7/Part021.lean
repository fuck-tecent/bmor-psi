import Conjectures.Goldbach.Anon16Fermat5p7.Part019

section
namespace Fermat57.DSeptic
structure Vec where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
deriving DecidableEq

def Vec.mul (v w : Vec) : Vec :=
  ⟨v.v0 * w.v0 + 10 * v.v1 * w.v6 + 10 * v.v2 * w.v5 + 10 * v.v3 * w.v4 + 10 * v.v4 * w.v3 + 10 * v.v5 * w.v2 + 10 * v.v6 * w.v1,
   v.v0 * w.v1 + v.v1 * w.v0 + 5 * v.v2 * w.v6 + 5 * v.v3 * w.v5 + 5 * v.v4 * w.v4 + 5 * v.v5 * w.v3 + 5 * v.v6 * w.v2,
   v.v0 * w.v2 + 2 * v.v1 * w.v1 + v.v2 * w.v0 + 5 * v.v3 * w.v6 + 5 * v.v4 * w.v5 + 5 * v.v5 * w.v4 + 5 * v.v6 * w.v3,
   v.v0 * w.v3 + 2 * v.v1 * w.v2 + 2 * v.v2 * w.v1 + v.v3 * w.v0 + 5 * v.v4 * w.v6 + 5 * v.v5 * w.v5 + 5 * v.v6 * w.v4,
   v.v0 * w.v4 + 2 * v.v1 * w.v3 + 2 * v.v2 * w.v2 + 2 * v.v3 * w.v1 + v.v4 * w.v0 + 5 * v.v5 * w.v6 + 5 * v.v6 * w.v5,
   v.v0 * w.v5 + 2 * v.v1 * w.v4 + 2 * v.v2 * w.v3 + 2 * v.v3 * w.v2 + 2 * v.v4 * w.v1 + v.v5 * w.v0 + 5 * v.v6 * w.v6,
   v.v0 * w.v6 + 2 * v.v1 * w.v5 + 2 * v.v2 * w.v4 + 2 * v.v3 * w.v3 + 2 * v.v4 * w.v2 + 2 * v.v5 * w.v1 + v.v6 * w.v0⟩

def Vec.plus (v : Vec) (k : ℤ) : Vec := { v with v0 := v.v0 + k }

noncomputable section
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField
local instance dprimeCoord : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

def t : D7Field := alpha/2

theorem t_pow : 2*t^7 = 5 := by
  rw [t, div_pow, alpha_power]
  norm_num

def entry (i : ℕ) (hi : i ≤ 6) : 𝓞 D7Field :=
    ⟨2*t^i, X^7-C (2^(7-i)*5^i), monic_X_pow_sub_C _ (by decide), by
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C, map_mul,map_pow,map_pow,map_ofNat,map_ofNat,
        sub_eq_zero,mul_pow,←pow_mul,Nat.mul_comm i 7,pow_mul, ← t_pow, mul_pow, ← mul_assoc,
        ← pow_add, Nat.sub_add_cancel (by omega)]⟩

def Vec.val (v : Vec) : D7Field := v.v0 + 2*(v.v1 * t^1 + v.v2 * t^2 + v.v3 * t^3 + v.v4 * t^4 + v.v5 * t^5 + v.v6 * t^6)
def Vec.int (v : Vec) : 𝓞 D7Field := v.v0 + v.v1 * entry 1 (by decide) + v.v2 * entry 2 (by decide) + v.v3 * entry 3 (by decide) + v.v4 * entry 4 (by decide) + v.v5 * entry 5 (by decide) + v.v6 * entry 6 (by decide)

theorem Vec.coe_int (v : Vec) : (v.int : D7Field) = v.val := by
  change algebraMap (𝓞 D7Field) D7Field v.int = _
  simp only [Vec.int, Vec.val, map_add, map_mul, map_intCast]
  have he (i : ℕ) (hi : i ≤ 6) : algebraMap (𝓞 D7Field) D7Field (entry i hi) = 2*t^i := rfl
  simp only [he]
  ring

theorem Vec.val_plus (v : Vec) (k : ℤ) : (v.plus k).val = v.val + k := by
  simp only [Vec.val, Vec.plus, Int.cast_add]
  ring

theorem Vec.val_mul (v w : Vec) : (v.mul w).val = v.val*w.val := by
  simp only [Vec.val, Vec.mul, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  linear_combination -2 * (v.v1 * w.v6 * t^0 + v.v2 * w.v5 * t^0 + v.v2 * w.v6 * t^1 + v.v3 * w.v4 * t^0 + v.v3 * w.v5 * t^1 + v.v3 * w.v6 * t^2 + v.v4 * w.v3 * t^0 + v.v4 * w.v4 * t^1 + v.v4 * w.v5 * t^2 + v.v4 * w.v6 * t^3 + v.v5 * w.v2 * t^0 + v.v5 * w.v3 * t^1 + v.v5 * w.v4 * t^2 + v.v5 * w.v5 * t^3 + v.v5 * w.v6 * t^4 + v.v6 * w.v1 * t^0 + v.v6 * w.v2 * t^1 + v.v6 * w.v3 * t^2 + v.v6 * w.v4 * t^3 + v.v6 * w.v5 * t^4 + v.v6 * w.v6 * t^5) * t_pow

end
end Fermat57.DSeptic
end

section
namespace Fermat57.DSeptic

def Vec.weight (v : Vec) : ℤ := 32*v.v1 + 16*v.v2 + 8*v.v3 + 4*v.v4 + 2*v.v5 + v.v6

def Vec.horner (v w : Vec) : Vec :=
  let y := v.plus w.v6
  let y := (y.mul v).plus w.v5
  let y := (y.mul v).plus w.v4
  let y := (y.mul v).plus w.v3
  let y := (y.mul v).plus w.v2
  let y := (y.mul v).plus w.v1
  (y.mul v).plus w.v0

def Vec.z : Vec := ⟨0,0,0,0,0,0,0⟩

noncomputable section
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField
local instance dprimeNorm : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

theorem Vec.deg (v : Vec) (hv : v.weight ≠ 0) : (minpoly ℚ v.val).natDegree = 7 := by
  have hd := minpoly.degree_dvd (IsIntegral.of_finite ℚ v.val)
  rw [Fermat57.DSeptic.degree] at hd
  rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hd with hone|hs
  · obtain ⟨r,hr⟩ := minpoly.natDegree_eq_one_iff.mp hone
    let f : ℚ[X] :=
      C (32*((v.v0:ℚ)-r)) + C (32*(v.v1:ℚ))*X + C (16*(v.v2:ℚ))*X^2 +
        C (8*(v.v3:ℚ))*X^3 + C (4*(v.v4:ℚ))*X^4 + C (2*(v.v5:ℚ))*X^5 +
        C (v.v6:ℚ)*X^6
    have hf : aeval alpha f = 0 := by
      simp only [f,map_add,map_mul,map_pow,aeval_X,aeval_C,map_sub,map_ofNat,map_intCast,hr,Vec.val,t]
      ring
    have hm : minpoly ℚ alpha = X^7-C 320 := by
      symm
      apply minpoly.eq_of_irreducible_of_monic
      · simpa only [Nat.cast_ofNat] using pure_irreducible (n:=320) (.inl rfl)
      · rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat,alpha_power,sub_self]
      · exact monic_X_pow_sub_C _ (by decide)
    have hn : f ≠ 0 := by
      intro hf0
      have h1 := congrArg (fun F : ℚ[X] => F.eval 1 - F.eval 0) hf0
      simp [f] at h1
      apply hv
      apply Int.cast_injective (α:=ℚ)
      simp only [Vec.weight,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_zero]
      linear_combination h1
    have hdeg := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ alpha hf) hn
    rw [hm,natDegree_X_pow_sub_C] at hdeg
    have hu : f.natDegree ≤ 6 := by unfold f; compute_degree!
    omega
  · exact hs

def Vec.lower (w : Vec) : ℚ[X] := C (w.v0:ℚ) + C (w.v1:ℚ)*X + C (w.v2:ℚ)*X^2 +
    C (w.v3:ℚ)*X^3 + C (w.v4:ℚ)*X^4 + C (w.v5:ℚ)*X^5 + C (w.v6:ℚ)*X^6

theorem Vec.min_eq (v w : Vec) (hv : v.weight ≠ 0) (hw : v.horner w = Vec.z) :
    minpoly ℚ v.val = X^7 + w.lower := by
  have hdeg : w.lower.degree < 7 := by unfold Vec.lower; compute_degree!
  have he : aeval v.val (X^7 + w.lower) = 0 := by
    have hh := congrArg Vec.val hw
    simp only [Vec.horner, Vec.val_plus, Vec.val_mul] at hh
    have hz : Vec.z.val = 0 := by simp [Vec.z,Vec.val]
    rw [hz] at hh
    simp only [Vec.lower, map_add, map_mul, map_pow, aeval_X, map_intCast]
    linear_combination hh
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ v.val))
    (monic_X_pow_add hdeg) (minpoly.dvd ℚ v.val he)
  rw [v.deg hv, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdeg), natDegree_X_pow]

theorem Vec.norm (v w : Vec) (hv : v.weight ≠ 0) (hw : v.horner w = Vec.z) :
    Algebra.norm ℤ v.int = -w.v0 := by
  have hS : (Algebra.adjoin ℚ ({v.val}:Set D7Field)).toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change finrank ℚ ↥(Algebra.adjoin ℚ ({v.val}:Set D7Field)) = _
    rw [(Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ v.val)).finrank,
      Algebra.adjoin.powerBasis_dim, v.deg hv, Fermat57.DSeptic.degree]
  have hg : Algebra.adjoin ℚ ({v.val}:Set D7Field) = ⊤ := by
    ext t
    change t ∈ (Algebra.adjoin ℚ ({v.val}:Set D7Field)).toSubmodule ↔ _
    rw [hS]
    simp
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ _) hg
  have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [← pb.finrank, Fermat57.DSeptic.degree, show pb.gen = v.val by rfl,
    v.min_eq w hv hw, coeff_zero_eq_eval_zero] at hpb
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int, Vec.coe_int, hpb]
  norm_num [Vec.lower]

end
end Fermat57.DSeptic
end
