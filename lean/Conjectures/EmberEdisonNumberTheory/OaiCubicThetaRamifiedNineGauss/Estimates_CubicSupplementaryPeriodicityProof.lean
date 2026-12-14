import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.CubeExtraction
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.Reciprocity
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.MixedPoisson

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 





noncomputable section
open scoped BigOperators
open UniqueFactorizationMonoid
noncomputable local instance oaiDecidableCubicRamifiedNinePeriodicity (p : Prop) : Decidable p :=
  Classical.propDecidable p
namespace CubicFirstMoment

private lemma omega_ne_zero : omega ≠ 0 := omega_primitive.ne_zero (by decide)

private lemma primary_coprime_three' {a : Eisenstein} (ha : primary a) :
    IsCoprime a 3 := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨1, -k, by linear_combination hk⟩

 
private lemma symbol_three_aux {a r x : Eisenstein}
    (ha : primary a) (hr : primary r) (hx : primary x)
    (hax : a - r = 3*x) (har : IsCoprime a r) :
    cubicSymbol a 3 = cubicSymbol r 3 := by
  have hrx : IsCoprime r x := by
    have h : IsCoprime r (3*x + r*1) := by
      rw [show 3*x + r*1 = a by linear_combination -hax]
      exact har.symm
    exact h.of_add_mul_left_right.of_mul_right_right
  have hn : cubicSymbol r x ≠ 0 := by
    intro hz
    have hh := norm_cubicSymbol_of_isCoprime hr hrx
    rw [hz, norm_zero] at hh
    norm_num at hh
  have hleft : cubicSymbol a (3*x) = cubicSymbol a (-r) :=
    cubicSymbol_congr (residue_eq_of_dvd_sub ⟨1, by linear_combination -hax⟩)
  have hright : cubicSymbol r a = cubicSymbol r (3*x) :=
    cubicSymbol_congr (residue_eq_of_dvd_sub ⟨1, by linear_combination hax⟩)
  rw [cubicSymbol_mul_upper ha, cubicSymbol_neg ha,
    cubic_reciprocity ha hr, hright, cubicSymbol_mul_upper hr] at hleft
  have hxa : cubicSymbol x a = cubicSymbol x r :=
    cubicSymbol_congr (residue_eq_of_dvd_sub ⟨3, by linear_combination hax⟩)
  rw [cubic_reciprocity ha hx,hxa,cubic_reciprocity hx hr] at hleft
  exact mul_right_cancel₀ hn hleft

 
lemma cubicSymbol_three_periodic {a b : Eisenstein} (ha : primary a) (hb : primary b)
    (hab : (9 : Eisenstein) ∣ a-b) : cubicSymbol a 3 = cubicSymbol b 3 := by
  obtain ⟨d, hd⟩ := hab
  obtain ⟨s, t, ht⟩ := (primary_coprime_three' hb).pow_right (n := 2)
  have ht' : s*b + t*9 = 1 := by convert ht using 1; norm_num
  let r := a - 3 - 9*a*t
  let x := 1 + 3*a*t
  let y := x - 3*d
  have hr : primary r := by
    obtain ⟨k,hk⟩ := ha
    exact ⟨k - 1 - 3*a*t, by dsimp [r]; linear_combination hk⟩
  have hx : primary x := ⟨a*t, by dsimp [x]; ring⟩
  have hy : primary y := ⟨a*t-d, by dsimp [y,x]; ring⟩
  have har : IsCoprime a r := by
    obtain ⟨u,v,hv⟩ := primary_coprime_three' ha
    refine ⟨u + v*(1-9*t), -v, ?_⟩
    dsimp [r]
    linear_combination hv
  have hbr : IsCoprime b r := by
    obtain ⟨u,v,hv⟩ := primary_coprime_three' hb
    refine ⟨u + v*a*s, -v, ?_⟩
    dsimp [r]
    linear_combination hv + v*a*ht'
  have hax : a-r = 3*x := by dsimp [r,x]; ring
  have hby : b-r = 3*y := by dsimp [r,y,x]; linear_combination -hd
  exact (symbol_three_aux ha hr hx hax har).trans
    (symbol_three_aux hb hr hy hby hbr).symm

lemma cubicSymbol_lambda_periodic {a b : Eisenstein} (ha : primary a) (hb : primary b)
    (hab : (9 : Eisenstein) ∣ a-b) : cubicSymbol a lambdaE = cubicSymbol b lambdaE := by
  have he := cubicSymbol_three_periodic ha hb hab
  have hsa : cubicSymbol a 3 = cubicSymbol a lambdaE ^ 2 := by
    rw [← neg_neg (3 : Eisenstein), ← lambdaE_sq, cubicSymbol_neg ha,
      cubicSymbol_pow_upper ha]
  have hsb : cubicSymbol b 3 = cubicSymbol b lambdaE ^ 2 := by
    rw [← neg_neg (3 : Eisenstein), ← lambdaE_sq, cubicSymbol_neg hb,
      cubicSymbol_pow_upper hb]
  rw [hsa,hsb] at he
  have hca := cubicSymbol_cube_of_isCoprime ha lambdaE (primary_coprime_lambda ha)
  have hcb := cubicSymbol_cube_of_isCoprime hb lambdaE (primary_coprime_lambda hb)
  calc
    cubicSymbol a lambdaE = (cubicSymbol a lambdaE ^ 2)^2 := by
      calc
        _ = cubicSymbol a lambdaE * cubicSymbol a lambdaE ^ 3 := by rw [hca,mul_one]
        _ = _ := by ring
    _ = (cubicSymbol b lambdaE ^ 2)^2 := congrArg (· ^ 2) he
    _ = cubicSymbol b lambdaE := by
      calc
        _ = cubicSymbol b lambdaE * cubicSymbol b lambdaE ^ 3 := by ring
        _ = _ := by rw [hcb,mul_one]


end CubicFirstMoment

end

end OAI
