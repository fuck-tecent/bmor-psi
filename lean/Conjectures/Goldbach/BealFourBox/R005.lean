import Mathlib
import Conjectures.Goldbach.BealFourBox.I000
import Conjectures.Goldbach.BealFourBox.N000
import Conjectures.Goldbach.BealFourBox.Y000
import Conjectures.Goldbach.BealFourBox.Y001
import Conjectures.Goldbach.BealFourBox.Y003

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Numerics
section
section
namespace OAI.NumberTheory.Beal.Numerics
theorem numericShort4Small : ((2 * 0.22362) : ℝ) ≤ (1 - (2 / 4)) :=
  P.le (P.mul (P.natCast 2) (P.sci 22362 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) (by decide +kernel))) (by decide +kernel)
theorem numericShort4Score : ((2 * 0.22362) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 4)) * ((2 * 1) - (1 - (2 / 4)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 22362 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) (by decide +kernel))))) ⟨⟨8660254037844383,10^16⟩,⟨8660254037844389,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericShort5Small : ((2 * 0.25609) : ℝ) ≤ (1 - (2 / 5)) :=
  P.le (P.mul (P.natCast 2) (P.sci 25609 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) (by decide +kernel))) (by decide +kernel)
theorem numericShort5Score : ((2 * 0.25609) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 5)) * ((2 * 1) - (1 - (2 / 5)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 25609 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) (by decide +kernel))))) ⟨⟨9165151389911677,10^16⟩,⟨9165151389911683,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericShort7Small : ((2 * 0.28297) : ℝ) ≤ (1 - (2 / 7)) :=
  P.le (P.mul (P.natCast 2) (P.sci 28297 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) (by decide +kernel))) (by decide +kernel)
theorem numericShort7Score : ((2 * 0.28297) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 7)) * ((2 * 1) - (1 - (2 / 7)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 28297 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) (by decide +kernel))))) ⟨⟨9583148474999095,10^16⟩,⟨9583148474999101,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericShort11Small : ((2 * 0.29906) : ℝ) ≤ (1 - (2 / 11)) :=
  P.le (P.mul (P.natCast 2) (P.sci 29906 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) (by decide +kernel))) (by decide +kernel)
theorem numericShort11Score : ((2 * 0.29906) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 11)) * ((2 * 1) - (1 - (2 / 11)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 29906 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) (by decide +kernel))))) ⟨⟨9833321660356331,10^16⟩,⟨9833321660356337,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericLong4Small : ((2 * 0.08986) : ℝ) ≤ (1 - (2 / 4)) :=
  P.le (P.mul (P.natCast 2) (P.sci 8986 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) (by decide +kernel))) (by decide +kernel)
theorem numericLong4Score : ((2 * 0.08986) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log 12) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 4)) * ((2 * 1) - (1 - (2 / 4)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 8986 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 (2^200-1) ⟨⟨24849066497879994,10^16⟩,⟨24849066497880012,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) (by decide +kernel))))) ⟨⟨8660254037844383,10^16⟩,⟨8660254037844389,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericLong5Small : ((2 * 0.11453) : ℝ) ≤ (1 - (2 / 5)) :=
  P.le (P.mul (P.natCast 2) (P.sci 11453 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) (by decide +kernel))) (by decide +kernel)
theorem numericLong5Score : ((2 * 0.11453) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log 12) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 5)) * ((2 * 1) - (1 - (2 / 5)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 11453 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 (2^200-1) ⟨⟨24849066497879994,10^16⟩,⟨24849066497880012,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) (by decide +kernel))))) ⟨⟨9165151389911677,10^16⟩,⟨9165151389911683,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericLong7Small : ((2 * 0.13496) : ℝ) ≤ (1 - (2 / 7)) :=
  P.le (P.mul (P.natCast 2) (P.sci 13496 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) (by decide +kernel))) (by decide +kernel)
theorem numericLong7Score : ((2 * 0.13496) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log 12) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 7)) * ((2 * 1) - (1 - (2 / 7)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 13496 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 (2^200-1) ⟨⟨24849066497879994,10^16⟩,⟨24849066497880012,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) (by decide +kernel))))) ⟨⟨9583148474999095,10^16⟩,⟨9583148474999101,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericLong11Small : ((2 * 0.14718) : ℝ) ≤ (1 - (2 / 11)) :=
  P.le (P.mul (P.natCast 2) (P.sci 14718 true 5))
    (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) (by decide +kernel))) (by decide +kernel)
theorem numericLong11Score : ((2 * 0.14718) : ℝ) ≤ ((2 * ((((Real.exp ((-((Real.log 12) / 4)) / 2)) * (Real.sqrt 4)) * (Real.sqrt ((1 - (2 / 11)) * ((2 * 1) - (1 - (2 / 11)))))) - 1)) / (4 - 1)) :=
  P.le (P.mul (P.natCast 2) (P.sci 14718 true 5))
    (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 (2^200-1) ⟨⟨24849066497879994,10^16⟩,⟨24849066497880012,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.natCast 4) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) (by decide +kernel))) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) (by decide +kernel))))) ⟨⟨9833321660356331,10^16⟩,⟨9833321660356337,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (by decide +kernel)
theorem numericSixCost : (((((Real.log 2) + (Real.log (Real.sqrt (4 - (1 ^ 2))))) + (max 0 ((Real.log 3) + (((2 * (Real.log 4)) + (2 * (((4 / (4 - 1)) * (Real.log 4)) - (Real.log (4 - 1))))) - 4.83)))) + ((Real.log 3) / 2)) : ℝ) ≤ 2.333 :=
  P.le (P.add (P.add (P.add (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow P.one 2)) ⟨⟨17320508075688769,10^16⟩,⟨17320508075688775,10^16⟩⟩ (by decide +kernel)) 72 (2^200-1) ⟨⟨5493061443340539,10^16⟩,⟨5493061443340557,10^16⟩⟩ (by decide +kernel))) (P.max P.zero (P.add (P.log (P.natCast 3) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel)) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.natCast 4) 72 (2^200-1) ⟨⟨13862943611198897,10^16⟩,⟨13862943611198915,10^16⟩⟩ (by decide +kernel))) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.natCast 4) (P.sub (P.natCast 4) P.one) (by decide +kernel)) (P.log (P.natCast 4) 72 (2^200-1) ⟨⟨13862943611198897,10^16⟩,⟨13862943611198915,10^16⟩⟩ (by decide +kernel))) (P.log (P.sub (P.natCast 4) P.one) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel))))) (P.sci 483 true 2))))) (P.div (P.log (P.natCast 3) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel)) (P.natCast 2) (by decide +kernel)))
    (P.sci 2333 true 3) (by decide +kernel)
theorem numericTwelveCost : (((((Real.log 2) + (Real.log (Real.sqrt (4 - (1 ^ 2))))) + (max 0 ((Real.log 12) + (((2 * (Real.log (31 / 8))) + (2 * ((((31 / 8) / ((31 / 8) - 1)) * (Real.log (31 / 8))) - (Real.log ((31 / 8) - 1))))) - 4.83)))) + ((Real.log 2) + ((Real.log 3) / 2))) : ℝ) ≤ 4.39 :=
  P.le (P.add (P.add (P.add (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow P.one 2)) ⟨⟨17320508075688769,10^16⟩,⟨17320508075688775,10^16⟩⟩ (by decide +kernel)) 72 (2^200-1) ⟨⟨5493061443340539,10^16⟩,⟨5493061443340557,10^16⟩⟩ (by decide +kernel))) (P.max P.zero (P.add (P.log (P.natCast 12) 72 (2^200-1) ⟨⟨24849066497879994,10^16⟩,⟨24849066497880012,10^16⟩⟩ (by decide +kernel)) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨13545456628053094,10^16⟩,⟨13545456628053112,10^16⟩⟩ (by decide +kernel))) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.log (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨13545456628053094,10^16⟩,⟨13545456628053112,10^16⟩⟩ (by decide +kernel))) (P.log (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) 72 (2^200-1) ⟨⟨10560526742493128,10^16⟩,⟨10560526742493146,10^16⟩⟩ (by decide +kernel))))) (P.sci 483 true 2))))) (P.add (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.div (P.log (P.natCast 3) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel)) (P.natCast 2) (by decide +kernel))))
    (P.sci 439 true 2) (by decide +kernel)
theorem numericCoef : ((4 * 0.2001) : ℝ) ≤ (((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt (31 / 8))) * (Real.sqrt ((2 / 3) * ((2 * 1) - (2 / 3))))) - 1)) / ((31 / 8) - 1)) + ((2 * ((((Real.exp ((-((Real.log 12) / 4)) / 2)) * (Real.sqrt (31 / 8))) * (Real.sqrt ((2 / 3) * ((2 * 1) - (2 / 3))))) - 1)) / ((31 / 8) - 1))) :=
  P.le (P.mul (P.natCast 4) (P.sci 2001 true 4))
    (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) ⟨⟨19685019685029524,10^16⟩,⟨19685019685029530,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.natCast 2) (P.natCast 3) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.natCast 2) (P.natCast 3) (by decide +kernel)))) ⟨⟨9428090415820630,10^16⟩,⟨9428090415820636,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 (2^200-1) ⟨⟨24849066497879994,10^16⟩,⟨24849066497880012,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) ⟨⟨19685019685029524,10^16⟩,⟨19685019685029530,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.natCast 2) (P.natCast 3) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.natCast 2) (P.natCast 3) (by decide +kernel)))) ⟨⟨9428090415820630,10^16⟩,⟨9428090415820636,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel))) (by decide +kernel)
theorem numericHK206 : (60 : ℝ) ≤ (206 * (Real.log 2)) :=
  P.le (P.natCast 60)
    (P.mul (P.natCast 206) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel))) (by decide +kernel)
theorem numericHC206 : (((4.39 + (0.2001 * (Real.log 2))) + ((Real.log (1 + 1)) / 3)) : ℝ) < ((0.2001 - (1 / 6)) * (206 * (Real.log 2))) :=
  P.lt (P.add (P.add (P.sci 439 true 2) (P.mul (P.sci 2001 true 4) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)))) (P.div (P.log (P.add P.one P.one) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.natCast 3) (by decide +kernel)))
    (P.mul (P.sub (P.sci 2001 true 4) (P.div P.one (P.natCast 6) (by decide +kernel))) (P.mul (P.natCast 206) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)))) (by decide +kernel)
theorem numericHK191 : (60 : ℝ) ≤ (191 * (Real.log 2)) :=
  P.le (P.natCast 60)
    (P.mul (P.natCast 191) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel))) (by decide +kernel)
theorem numericHC191 : (((4.39 + (0.2001 * (Real.log (256 / 255)))) + ((Real.log ((1 / 16) + 1)) / 3)) : ℝ) < ((0.2001 - (1 / 6)) * (191 * (Real.log 2))) :=
  P.lt (P.add (P.add (P.sci 439 true 2) (P.mul (P.sci 2001 true 4) (P.log (P.div (P.natCast 256) (P.natCast 255) (by decide +kernel)) 72 (2^200-1) ⟨⟨39138993211354,10^16⟩,⟨39138993211372,10^16⟩⟩ (by decide +kernel)))) (P.div (P.log (P.add (P.div P.one (P.natCast 16) (by decide +kernel)) P.one) 72 (2^200-1) ⟨⟨606246218164339,10^16⟩,⟨606246218164357,10^16⟩⟩ (by decide +kernel)) (P.natCast 3) (by decide +kernel)))
    (P.mul (P.sub (P.sci 2001 true 4) (P.div P.one (P.natCast 6) (by decide +kernel))) (P.mul (P.natCast 191) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)))) (by decide +kernel)
theorem numericExpense6 : ((((Real.log (Real.sqrt (4 - (1 ^ 2)))) + (max 0 ((Real.log ((2 * 3) * 1)) + (((2 * (Real.log (31 / 8))) + (2 * ((((31 / 8) / ((31 / 8) - 1)) * (Real.log (31 / 8))) - (Real.log ((31 / 8) - 1))))) - 4.83)))) + (((Real.log 3) / 2) + (Real.log 2))) : ℝ) ≤ 3.002 :=
  P.le (P.add (P.add (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow P.one 2)) ⟨⟨17320508075688769,10^16⟩,⟨17320508075688775,10^16⟩⟩ (by decide +kernel)) 72 (2^200-1) ⟨⟨5493061443340539,10^16⟩,⟨5493061443340557,10^16⟩⟩ (by decide +kernel)) (P.max P.zero (P.add (P.log (P.mul (P.mul (P.natCast 2) (P.natCast 3)) P.one) 72 (2^200-1) ⟨⟨17917594692280541,10^16⟩,⟨17917594692280559,10^16⟩⟩ (by decide +kernel)) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨13545456628053094,10^16⟩,⟨13545456628053112,10^16⟩⟩ (by decide +kernel))) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.log (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨13545456628053094,10^16⟩,⟨13545456628053112,10^16⟩⟩ (by decide +kernel))) (P.log (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) 72 (2^200-1) ⟨⟨10560526742493128,10^16⟩,⟨10560526742493146,10^16⟩⟩ (by decide +kernel))))) (P.sci 483 true 2))))) (P.add (P.div (P.log (P.natCast 3) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel)) (P.natCast 2) (by decide +kernel)) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel))))
    (P.sci 3002 true 3) (by decide +kernel)
theorem numericExpense4 : ((((Real.log (Real.sqrt (4 - (0 ^ 2)))) + (max 0 ((Real.log ((2 * 2) * 1)) + (((2 * (Real.log (21 / 8))) + (2 * ((((21 / 8) / ((21 / 8) - 1)) * (Real.log (21 / 8))) - (Real.log ((21 / 8) - 1))))) - 4.83)))) + (Real.log 2)) : ℝ) ≤ 2.020 :=
  P.le (P.add (P.add (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow P.zero 2)) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel)) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.max P.zero (P.add (P.log (P.mul (P.mul (P.natCast 2) (P.natCast 2)) P.one) 72 (2^200-1) ⟨⟨13862943611198897,10^16⟩,⟨13862943611198915,10^16⟩⟩ (by decide +kernel)) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨9650808960435861,10^16⟩,⟨9650808960435879,10^16⟩⟩ (by decide +kernel))) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.log (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨9650808960435861,10^16⟩,⟨9650808960435879,10^16⟩⟩ (by decide +kernel))) (P.log (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) 72 (2^200-1) ⟨⟨4855078157816999,10^16⟩,⟨4855078157817017,10^16⟩⟩ (by decide +kernel))))) (P.sci 483 true 2))))) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)))
    (P.sci 2020 true 3) (by decide +kernel)
theorem numericExpense3 : ((((Real.log (Real.sqrt (4 - (1 ^ 2)))) + (max 0 ((Real.log ((1 * 3) * 1)) + (((2 * (Real.log (15 / 8))) + (2 * ((((15 / 8) / ((15 / 8) - 1)) * (Real.log (15 / 8))) - (Real.log ((15 / 8) - 1))))) - 4.83)))) + ((Real.log 3) / 2)) : ℝ) ≤ 1.586 :=
  P.le (P.add (P.add (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow P.one 2)) ⟨⟨17320508075688769,10^16⟩,⟨17320508075688775,10^16⟩⟩ (by decide +kernel)) 72 (2^200-1) ⟨⟨5493061443340539,10^16⟩,⟨5493061443340557,10^16⟩⟩ (by decide +kernel)) (P.max P.zero (P.add (P.log (P.mul (P.mul P.one (P.natCast 3)) P.one) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel)) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨6286086594223732,10^16⟩,⟨6286086594223750,10^16⟩⟩ (by decide +kernel))) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) (P.sub (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.log (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨6286086594223732,10^16⟩,⟨6286086594223750,10^16⟩⟩ (by decide +kernel))) (P.log (P.sub (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) P.one) 72 (2^200-1) ⟨⟨-1335313926245235,10^16⟩,⟨-1335313926245217,10^16⟩⟩ (by decide +kernel))))) (P.sci 483 true 2))))) (P.div (P.log (P.natCast 3) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel)) (P.natCast 2) (by decide +kernel)))
    (P.sci 1586 true 3) (by decide +kernel)
theorem numericCap3 : (0.40026 : ℝ) ≤ ((2 / 3) * ((3 - 1) / 3)) :=
  P.le (P.sci 40026 true 5)
    (P.mul (P.div (P.natCast 2) (P.natCast 3) (by decide +kernel)) (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) (by decide +kernel))) (by decide +kernel)
theorem numericTame3 : ((2 * 0.40026) : ℝ) ≤ (((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt (31 / 8))) * (Real.sqrt (((3 - 1) / 3) * ((2 * 1) - ((3 - 1) / 3))))) - 1)) / ((31 / 8) - 1)) + ((2 * ((((Real.exp ((-((Real.log 12) / 4)) / 2)) * (Real.sqrt (31 / 8))) * (Real.sqrt (((3 - 1) / 3) * ((2 * 1) - ((3 - 1) / 3))))) - 1)) / ((31 / 8) - 1))) :=
  P.le (P.mul (P.natCast 2) (P.sci 40026 true 5))
    (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) ⟨⟨19685019685029524,10^16⟩,⟨19685019685029530,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) (by decide +kernel)))) ⟨⟨9428090415820630,10^16⟩,⟨9428090415820636,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 (2^200-1) ⟨⟨24849066497879994,10^16⟩,⟨24849066497880012,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) ⟨⟨19685019685029524,10^16⟩,⟨19685019685029530,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) (by decide +kernel)))) ⟨⟨9428090415820630,10^16⟩,⟨9428090415820636,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel))) (by decide +kernel)
theorem numericCap4 : (0.54638 : ℝ) ≤ ((5 / 6) * ((4 - 1) / 4)) :=
  P.le (P.sci 54638 true 5)
    (P.mul (P.div (P.natCast 5) (P.natCast 6) (by decide +kernel)) (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) (by decide +kernel))) (by decide +kernel)
theorem numericTame4 : ((2 * 0.54638) : ℝ) ≤ (((2 * ((((Real.exp ((-0) / 2)) * (Real.sqrt (21 / 8))) * (Real.sqrt (((4 - 1) / 4) * ((2 * 1) - ((4 - 1) / 4))))) - 1)) / ((21 / 8) - 1)) + ((2 * ((((Real.exp ((-((Real.log 2) / 2)) / 2)) * (Real.sqrt (21 / 8))) * (Real.sqrt (((4 - 1) / 4) * ((2 * 1) - ((4 - 1) / 4))))) - 1)) / ((21 / 8) - 1))) :=
  P.le (P.mul (P.natCast 2) (P.sci 54638 true 5))
    (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg P.zero) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) ⟨⟨16201851746019647,10^16⟩,⟨16201851746019653,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) (by decide +kernel)))) ⟨⟨9682458365518539,10^16⟩,⟨9682458365518545,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.natCast 2) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) ⟨⟨16201851746019647,10^16⟩,⟨16201851746019653,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) (by decide +kernel)))) ⟨⟨9682458365518539,10^16⟩,⟨9682458365518545,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel))) (by decide +kernel)
theorem numericCap7 : (0.70260 : ℝ) ≤ (1 * ((7 - 1) / 7)) :=
  P.le (P.sci 70260 true 5)
    (P.mul P.one (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) (by decide +kernel))) (by decide +kernel)
theorem numericTame7 : ((2 * 0.70260) : ℝ) ≤ (((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt (15 / 8))) * (Real.sqrt (((7 - 1) / 7) * ((2 * 1) - ((7 - 1) / 7))))) - 1)) / ((15 / 8) - 1)) + ((2 * ((((Real.exp ((-((Real.log (4 / 3)) / 4)) / 2)) * (Real.sqrt (15 / 8))) * (Real.sqrt (((7 - 1) / 7) * ((2 * 1) - ((7 - 1) / 7))))) - 1)) / ((15 / 8) - 1))) :=
  P.le (P.mul (P.natCast 2) (P.sci 70260 true 5))
    (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) ⟨⟨13693063937629149,10^16⟩,⟨13693063937629155,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) (by decide +kernel)))) ⟨⟨9897433186107867,10^16⟩,⟨9897433186107873,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) (by decide +kernel)) 72 (2^200-1) ⟨⟨2876820724517800,10^16⟩,⟨2876820724517818,10^16⟩⟩ (by decide +kernel)) (P.natCast 4) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) ⟨⟨13693063937629149,10^16⟩,⟨13693063937629155,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) (by decide +kernel)))) ⟨⟨9897433186107867,10^16⟩,⟨9897433186107873,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 15) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel))) (by decide +kernel)
theorem numericCap5 : (0.56758 : ℝ) ≤ ((5 / 6) * ((5 - 1) / 5)) :=
  P.le (P.sci 56758 true 5)
    (P.mul (P.div (P.natCast 5) (P.natCast 6) (by decide +kernel)) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) (by decide +kernel))) (by decide +kernel)
theorem numericTame5 : ((2 * 0.56758) : ℝ) ≤ (((2 * ((((Real.exp ((-0) / 2)) * (Real.sqrt (21 / 8))) * (Real.sqrt (((5 - 1) / 5) * ((2 * 1) - ((5 - 1) / 5))))) - 1)) / ((21 / 8) - 1)) + ((2 * ((((Real.exp ((-((Real.log 2) / 2)) / 2)) * (Real.sqrt (21 / 8))) * (Real.sqrt (((5 - 1) / 5) * ((2 * 1) - ((5 - 1) / 5))))) - 1)) / ((21 / 8) - 1))) :=
  P.le (P.mul (P.natCast 2) (P.sci 56758 true 5))
    (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg P.zero) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) ⟨⟨16201851746019647,10^16⟩,⟨16201851746019653,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) (by decide +kernel)))) ⟨⟨9797958971132709,10^16⟩,⟨9797958971132715,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.natCast 2) (by decide +kernel))) (P.natCast 2) (by decide +kernel)) 72 (2^200-1) (by decide +kernel)) (P.sqrt (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) ⟨⟨16201851746019647,10^16⟩,⟨16201851746019653,10^16⟩⟩ (by decide +kernel))) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) (by decide +kernel)) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) (by decide +kernel)))) ⟨⟨9797958971132709,10^16⟩,⟨9797958971132715,10^16⟩⟩ (by decide +kernel))) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel))) (by decide +kernel)
theorem numericEnough : ((((Real.log (1 + (Real.sqrt 2))) + (((Real.log (Real.sqrt (4 - (0 ^ 2)))) + (max 0 ((Real.log ((2 * 2) * 2)) + (((2 * (Real.log (21 / 8))) + (2 * ((((21 / 8) / ((21 / 8) - 1)) * (Real.log (21 / 8))) - (Real.log ((21 / 8) - 1))))) - 4.83)))) + (Real.log 2))) + ((Real.log 3) / 2)) : ℝ) ≤ (0.06758 * ((177 * (Real.log 2)) / 2)) :=
  P.le (P.add (P.add (P.log (P.add P.one (P.sqrt (P.natCast 2) ⟨⟨14142135623730947,10^16⟩,⟨14142135623730953,10^16⟩⟩ (by decide +kernel))) 72 (2^200-1) ⟨⟨8813735870195421,10^16⟩,⟨8813735870195439,10^16⟩⟩ (by decide +kernel)) (P.add (P.add (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow P.zero 2)) ⟨⟨19999999999999997,10^16⟩,⟨20000000000000003,10^16⟩⟩ (by decide +kernel)) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)) (P.max P.zero (P.add (P.log (P.mul (P.mul (P.natCast 2) (P.natCast 2)) (P.natCast 2)) 72 (2^200-1) ⟨⟨20794415416798350,10^16⟩,⟨20794415416798368,10^16⟩⟩ (by decide +kernel)) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨9650808960435861,10^16⟩,⟨9650808960435879,10^16⟩⟩ (by decide +kernel))) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) (by decide +kernel)) (P.log (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) 72 (2^200-1) ⟨⟨9650808960435861,10^16⟩,⟨9650808960435879,10^16⟩⟩ (by decide +kernel))) (P.log (P.sub (P.div (P.natCast 21) (P.natCast 8) (by decide +kernel)) P.one) 72 (2^200-1) ⟨⟨4855078157816999,10^16⟩,⟨4855078157817017,10^16⟩⟩ (by decide +kernel))))) (P.sci 483 true 2))))) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel)))) (P.div (P.log (P.natCast 3) 72 (2^200-1) ⟨⟨10986122886681087,10^16⟩,⟨10986122886681105,10^16⟩⟩ (by decide +kernel)) (P.natCast 2) (by decide +kernel)))
    (P.mul (P.sci 6758 true 5) (P.div (P.mul (P.natCast 177) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel))) (P.natCast 2) (by decide +kernel))) (by decide +kernel)
theorem numericOverhead : (9 : ℝ) ≤ ((Real.log (1 + (Real.sqrt 2))) + (((177 * (Real.log 2)) / 2) / 2)) :=
  P.le (P.natCast 9)
    (P.add (P.log (P.add P.one (P.sqrt (P.natCast 2) ⟨⟨14142135623730947,10^16⟩,⟨14142135623730953,10^16⟩⟩ (by decide +kernel))) 72 (2^200-1) ⟨⟨8813735870195421,10^16⟩,⟨8813735870195439,10^16⟩⟩ (by decide +kernel)) (P.div (P.div (P.mul (P.natCast 177) (P.log (P.natCast 2) 72 (2^200-1) ⟨⟨6931471805599444,10^16⟩,⟨6931471805599462,10^16⟩⟩ (by decide +kernel))) (P.natCast 2) (by decide +kernel)) (P.natCast 2) (by decide +kernel))) (by decide +kernel)
end OAI.NumberTheory.Beal.Numerics
end
end

-- OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Shape Real
namespace DegreeSix
variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}
def w (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def cap (p : Nat.Primes) := 2 / 3 * w p
lemma two (p : Nat.Primes) : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (w p) :=
  VExact.prime Nat.prime_two
lemma w_bounds (p : Nat.Primes) : 0 ≤ w p ∧ w p ≤ 1 := by
  unfold w; split <;> norm_num
lemma wild_hex (p : Nat.Primes) : hex.wild p.val = 2 * hex.vd p.val := by
  rw [vd]; ring
def Rate (s : Bool) (M i : ℝ) : Prop :=
  4 ≤ M ∧ 2*i ≤ 1 - 2/M ∧ 2*i ≤ score 4 (hex.weightLog s) 1 (1 - 2/M)
lemma short (h : ShortWeight a i) : Rate true a i := by
  cases h
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericShort4Small, OAI.NumberTheory.Beal.Numerics.numericShort4Score⟩
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericShort5Small, OAI.NumberTheory.Beal.Numerics.numericShort5Score⟩
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericShort7Small, OAI.NumberTheory.Beal.Numerics.numericShort7Score⟩
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericShort11Small, OAI.NumberTheory.Beal.Numerics.numericShort11Score⟩
lemma long (h : LongWeight b j) : Rate false b j := by
  cases h
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericLong4Small, OAI.NumberTheory.Beal.Numerics.numericLong4Score⟩
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericLong5Small, OAI.NumberTheory.Beal.Numerics.numericLong5Score⟩
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericLong7Small, OAI.NumberTheory.Beal.Numerics.numericLong7Score⟩
  · exact ⟨by norm_num, OAI.NumberTheory.Beal.Numerics.numericLong11Small, OAI.NumberTheory.Beal.Numerics.numericLong11Score⟩
def At (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p 4 (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p
variable {s : Bool} {m M : ℝ}
lemma active {r t : PadicAlgCl p.val} (hM : Rate s M i) (hm : M ≤ m)
    (h : JBound (r/t - ε s) (m/2) (m/2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    At p r t (i*m) := by
  rw [At, padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  let d := 1 - 2/M
  have ⟨M4, hi, score⟩ := hM
  change 2*i ≤ d at hi
  have M0 : 0 < M := by linarith
  have m0 : 0 ≤ m := by linarith
  have d0 : 0 < d := sub_pos.mpr ((div_lt_one M0).mpr (by linarith))
  have d1 : d ≤ 1 := sub_le_self _ (by positivity)
  have dt : m/2 * d ≤ m/2 - 1 := by
    dsimp [d]
    linear_combination (one_le_div M0).mpr hm
  have ha : hex.vd p.val < m/2 - hex.wild p.val := by
    rw [vd, wild]
    split <;> linarith
  let δ := hex.vd p.val + 2 * hex.vf p.val s
  have hδ : 0 ≤ δ := by
    cases s <;> simp [δ, vf, vd, wild] <;> split <;> norm_num
  have hd : hex.depth p.val s (m/2) = m/2 - δ := by
    rw [depth, wild_hex]; dsimp [δ]; ring
  rcases le_total (m/2 * d) δ with lt | ge
  · refine .light s h ha ?_
    rw [hd, add_min]
    apply le_min <;> dsimp [δ] at * <;> linarith [mul_le_mul_of_nonneg_right hi m0]
  · refine Local.scaled s (m/2 - δ/d) d (2*i) h ha (sub_nonneg.mpr ((div_le_iff₀ d0).mpr ge))
      d0.le d1 ?_ ?_ score ?_
    · rw [hd]
      gcongr
      exact (le_div_iff₀ d0).mpr (mul_le_of_le_one_right hδ d1)
    · rw [hd, sub_mul, div_mul_cancel₀ _ d0.ne']
      linarith
    · have hpay : δ/d * (2*i) ≤ δ :=
        (mul_le_mul_of_nonneg_left hi (by positivity)).trans (div_mul_cancel₀ _ d0.ne').le
      dsimp [δ] at *
      linear_combination hpay
lemma inactive {x y : PadicAlgCl p.val} {α β D : ℝ}
    (h : JExact (x/y) (α-β) (α-β-D))
    (hx : VExact p.val x α) (hy : VExact p.val y β) (hD : 0 ≤ D)
    (hcost : 3 * D ≤ α + β)
    (h₀ : 0 ≤ min α β) (h₁ : min α β ≤ w p) :
    At p x y 0 := by
  rw [At, padMin, hx.padVal, hy.padVal, cap, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive h hD ?_, by gcongr⟩
  rw [wild_hex, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine le_min (by linarith) ?_
  have : (α + β - |α - β|) / 2 ≤ min α β := by
    apply le_min <;> linarith [le_abs_self (α - β), neg_le_abs (α - β)]
  linarith
lemma at_C {x y : PadicAlgCl p.val} (hm : 3 ≤ m) (hc : JExact (y^2 - x^2) m (m-1))
    (hx : JExact x 0 (0-1)) :
    At p (y+x) (y-x) 0 := by
  have := w_bounds p
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
      (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩ <;>
    apply inactive (ha.div_loss hb) ha.val hb.val (by norm_num) (by linarith)
        (le_min (by linarith) (by linarith))
  · exact min_le_left ..
  · exact min_le_right ..
variable {x y : PadicAlgCl p.val} {X Y : ℤ}
structure Input (p : Nat.Primes) (x : PadicAlgCl p.val) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  jet : JExact x (m/2) (max 0 (m/2 - 1) - w p)
lemma Input.bound (h : Input p x m) : JBound x 0 (-w p) :=
  h.jet.bound.mono (by linarith [h.nonneg]) (by linarith [le_max_left (0:ℝ) (m/2-1)])
lemma Input.two_div (h : Input p x m) (hy : JExact y 0 (-w p)) :
    JBound (2*x/y) (m/2) (max 0 (m/2 - 1)) := by
  have h₂ := ((JBound.natCast (p:=p.val) 2).exact (two p))
  rw [Nat.cast_ofNat] at h₂
  have hm : max (0:ℝ) (m/2 - 1) ≤ m/2 := max_le (by linarith [h.nonneg]) (by linarith)
  apply ((h₂.mul h.jet).div hy).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))
lemma int_exact (p : Nat.Primes) (hx : X.natAbs = A) (ha : 0 < A) :
    JExact (X : PadicAlgCl p.val) (A.factorization p.val) ((A.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)
lemma input (hx : X.natAbs = A) (ha : 0 < A) (ha' : Full a A) (ha4 : (4:ℝ) ≤ a)
    (h : x^2 = X) :
    Input p x (A.factorization p.val) := by
  refine ⟨by positivity, ?_⟩
  have hh := int_exact p hx ha
  rw [← h] at hh
  by_cases hp : p.val ∣ A
  · have : (a:ℝ) ≤ A.factorization p.val := by exact_mod_cast ha' _ p.property hp
    rw [max_eq_right (by linarith)]
    simpa only [Nat.cast_ofNat] using hh.of_pow (two p)
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at hh ⊢
    have hu : JExact (x^2) 0 (0-0) := by
      rw [h] at hh ⊢
      rw [sub_zero]
      exact (JBound.intCast X).exact hh.val
    simpa using hu.of_pow (two p)
lemma unit_factors (h : VExact p.val (x*y) 0)
    (hx : VBound p.val x 0) (hy : VBound p.val y 0) :
    VExact p.val x 0 ∧ VExact p.val y 0 := by
  simp [VExact, VBound] at *
  exact ⟨hx.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hy),
    hy.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) hx)⟩
lemma local_estimate (h : PrimitiveSum A J C) (hi : ShortWeight a i) (hj : LongWeight b j)
    (fa : Full a A) (fj : Full b J) (fc : Full 3 C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    At p (y+x) (y-x) (i * A.factorization p.val + j * J.factorization p.val) := by
  have hs := short hi
  have hl := long hj
  have ha := input hX h.a_pos fa hs.1 hx
  have hb := input hY h.b_pos fj hl.1 hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  have zero {N K : ℕ} (hK : p.val ∣ K) (hp : K.Coprime N) : N.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hn
    exact p.property.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd hK hn)
  by_cases pc : p.val ∣ C
  · rw [zero pc h.ac.symm, Nat.cast_zero] at ha ⊢
    rw [zero pc h.bc.symm, Nat.cast_zero, mul_zero, mul_zero, add_zero]
    apply at_C (by exact_mod_cast fc _ p.property pc) hc
    have hx' : VExact p.val x 0 := by simpa using ha.jet.val
    exact (ha.bound.exact hx').mono (by linarith [w_bounds p])
  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, sq_sub_sq] at hc
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have ht'' := ht'.exact ht
  have near := ha.two_div ht''
  rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
  by_cases pa : p.val ∣ A
  · rw [zero pa h.ab, Nat.cast_zero, mul_zero, add_zero]
    exact active hs (by exact_mod_cast fa _ p.property pa)
      (near.mono le_rfl (le_max_right ..)) hr ht
  by_cases pj : p.val ∣ J
  · rw [zero pj h.ab.symm, Nat.cast_zero, mul_zero, zero_add]
    apply active hl (by exact_mod_cast fj _ p.property pj) _ hr ht
    change JBound ((y+x)/(y-x) - -1) _ _
    rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact (hb.two_div ht'').mono le_rfl (le_max_right ..)
  rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near ⊢
  rw [Nat.factorization_eq_zero_of_not_dvd pj, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  apply inactive _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [sub_zero, sub_zero]
  exact jet.exact (by simpa using hr.div ht)
lemma arch (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y) :
    log (‖y+x‖ ^ ((2:ℝ)/hex.n) + ‖y-x‖ ^ ((2:ℝ)/hex.n)) ≤ log 2 + logHt A J C / 3 := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow, hx, ← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow, hy, ← hY]; simp
  have hprod : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]
    simp
  have hpos : 0 < ‖y+x‖ :=
    pos_of_mul_pos_left (hprod ▸ (by exact_mod_cast h.c_pos : (0:ℝ) < C)) (norm_nonneg _)
  have hs : (1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ 2 = (max A (max J C) : ℕ) := by
    have he : (A:ℝ) + J + C = 2 * (max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A + J + C = 2 * max A (max J C))
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hh := (concaveOn_rpow (p := (2:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y+x))) (Set.mem_Ici.mpr (norm_nonneg (y-x)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (hex.n : ℝ) = 3 by norm_num [n]]
  calc
    _ ≤ log (2 * ((1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ ((2:ℝ)/3))) :=
      log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = _ := by
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity), logHt,
        ← hs, log_pow, Nat.cast_ofNat]
      ring
lemma envelope {x y : Qbar} (ω : Qbar) (hx : x^2 = X) (hy : y^2 = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hd : Y ≠ X) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (y+x)/(y-x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (y+x)/(y-x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hY (by simpa using hy.symm)
    have hr : (y+x)*(y-x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hr
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb ha]
    intro he
    exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u^2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      unfold t
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed hx with ex | ex <;> rcases fixed hy with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show -y+x = -(y-x) by ring, show -y-x = -(y+x) by ring, neg_div_neg_eq]
      · right; rw [sub_neg_eq_add, ← sub_eq_add_neg]
      · left; rw [← neg_add, neg_sub_neg, ← neg_sub y x, neg_div_neg_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this
lemma signed (h : PrimitiveSum A J C) :
    ∃ X Y : ℤ, X.natAbs = A ∧ Y.natAbs = J ∧ Y-X = C := by
  rcases h.eqn with h | h | h
  · exact ⟨-A, -J, by omega⟩
  · exact ⟨A, J, by omega⟩
  · exact ⟨-A, J, by omega⟩
lemma overhead :
    log 2 + hex.delta + max 0 (log 3 + budget 4) + log 3 / 2 ≤ 2.333 := by
  exact OAI.NumberTheory.Beal.Numerics.numericSixCost
end DegreeSix
open DegreeSix
theorem degreeSix_of_global (hg : Global Shape.Local) : DegreeSix where
  bound {A J C a b i j} h hi hj fa fj fc := by
    obtain ⟨X, Y, hX, hY, hd⟩ := signed h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
    obtain ⟨ω, hω⟩ := hex.exists_root Qbar
    obtain ⟨R, card, mem, stable, avoid⟩ :=
      envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
        (by have := h.c_pos; omega)
    let g (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val - hex.vd p.val
    have hs : HasPrimeSum g (i * log A + j * log J - log 3 / 2) :=
      (((HasPrimeSum.factorization A).const_mul i).add
        ((HasPrimeSum.factorization J).const_mul j)).sub (HasPrimeSum.three.div_const 2)
    have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
    let L := max (logHt A J C / 3) 10
    have hb : primeSum g ≤
        log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
      apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ g cap hω stable avoid
        (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
      · intro _ σ
        rw [map_add, map_sub]
        exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
          (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
      · intro p σ
        simp only [map_add, map_sub]
        refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
        exact local_estimate h hi hj fa fj fc hX hY hd
          (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      · have : 10 ≤ L := le_max_right ..
        rw [hc.eq]
        linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
    rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
    change _ ≤ L + _
    linear_combination hb + overhead
end OAI.NumberTheory.Beal.Cyclic
end
end

-- OAI.NumberTheory.Beal.Cyclic.DegreeTwelveLocal
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
open Real Shape
variable {K : Type*} [Field K]
def A (i u v : K) := i * (u + v)
def B (u v : K) := u - v
def rot (i u : K) : Fin 4 → K := ![u, i*u, -u, -(i*u)]
theorem rot_pow (i u : K) (hi : square.Root i) (j : Fin 4) : rot i u j ^ 4 = u ^ 4 := by
  simp [Root, e] at hi
  have h : i^4 = 1 := by linear_combination (i^2 - 1)*hi
  fin_cases j <;> simp [rot, mul_pow, h, (show Even (4:ℕ) from ⟨2, rfl⟩).neg_pow]
def q : ℝ := 31/8
def e₂ (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def e₃ (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0
def rate : ℝ := 0.2001
def fee (p : Nat.Primes) := e₂ p + e₃ p / 2
def cap (p : Nat.Primes) := (2/3) * e₂ p
theorem es (p : Nat.Primes) : 0 ≤ e₂ p ∧ 0 ≤ e₃ p ∧ e₂ p + e₃ p ≤ 1 := by
  unfold e₂ e₃
  split_ifs <;> try norm_num
  omega
theorem vd_hex (p : Nat.Primes) : hex.vd p.val = e₃ p / 2 := rfl
theorem wild_hex (p : Nat.Primes) : hex.wild p.val = e₃ p := rfl
theorem vd_square (p : Nat.Primes) : square.vd p.val = e₂ p := rfl
variable {p : Nat.Primes}
def Good (p : Nat.Primes) (a b : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p q (a / b) (g - hex.padMin a b) ∧ hex.padMin a b ≤ cap p
def Point (p : Nat.Primes) (i u v : PadicAlgCl p.val) := Good p (A i u v) (B u v)
def Packet (p : Nat.Primes) (i u v : PadicAlgCl p.val) (m : ℝ) : Prop :=
  ∃ g₀ g₁ g₂ g₃,
    Point p i u v g₀ ∧ Point p i (i*u) v g₁ ∧ Point p i (-u) v g₂ ∧ Point p i (-(i*u)) v g₃ ∧
    4 * (rate * m - fee p) ≤ g₀ + g₁ + g₂ + g₃
variable {i u v : PadicAlgCl p.val} {m : ℝ}
theorem Packet.to_fin (h : Packet p i u v m) :
    ∃ g : Fin 4 → ℝ, (∀ j, Point p i (rot i u j) v (g j)) ∧
      4 * (rate * m - fee p) ≤ ∑ j, g j := by
  obtain ⟨g₀, g₁, g₂, g₃, h₀, h₁, h₂, h₃, h⟩ := h
  refine ⟨![g₀,g₁,g₂,g₃], fun j ↦ ?_, ?_⟩
  · fin_cases j <;> assumption
  · simpa [Fin.sum_univ_succ, add_assoc] using h
theorem Packet.of_rot (hi : square.Root i) (h : Packet p i (i*u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  have he : i*(i*u) = -u := by
    simp [Root, e] at hi
    linear_combination u*hi
  rw [he] at h₁
  rw [he, neg_neg] at h₃
  exact ⟨_, _, _, _, h₃, h₀, h₁, h₂, by linarith⟩
theorem Packet.of_neg (h : Packet p i (-u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [mul_neg] at h₁ h₃
  rw [neg_neg] at h₂ h₃
  exact ⟨_, _, _, _, h₂, h₃, h₀, h₁, by linarith⟩
theorem Point.scale {g : ℝ} (h : Point p i u 1 g) (hv : VExact p.val v 0) :
    Point p i (u*v) v g := by
  have hnv : ‖v‖ = 1 := by simpa [VExact] using hv
  rw [Point, show A i (u*v) v = A i u 1 * v by unfold A; ring,
    show B (u*v) v = B u 1 * v by unfold B; ring, Good,
    mul_div_mul_right _ _ hv.ne]
  simpa only [Point, Good, padMin, padVal, norm_mul, hnv, mul_one] using h
theorem Packet.scale (h : Packet p i (u/v) 1 m) (hv : VExact p.val v 0) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [← div_mul_cancel₀ u hv.ne]
  refine ⟨_, _, _, _, h₀.scale hv, ?_, ?_, ?_, h⟩
  · rw [← mul_assoc]; exact h₁.scale hv
  · rw [← neg_mul]; exact h₂.scale hv
  · rw [← mul_assoc, ← neg_mul]; exact h₃.scale hv
theorem Good.inactive {a b : PadicAlgCl p.val} {r D c : ℝ}
    (h : JExact (a/b) r (r - D)) (hD : 0 ≤ D) (hD' : D ≤ e₂ p + |r|/3)
    (hc : min (padVal a) (padVal b) = c) (hc' : c ≤ e₂ p) :
    Good p a b (-fee p + 2/3 * c) := by
  rw [Good, padMin, hc, show (hex.n : ℝ) = 3 by norm_num [n], add_sub_cancel_right]
  refine ⟨.inactive h hD ?_, by unfold cap; gcongr⟩
  rw [vd_hex, wild_hex, show (hex.n : ℝ) = 3 by norm_num [n], fee]
  exact le_min (by linarith [(es p).1]) (by linarith)
theorem val_two (p : Nat.Primes) : VExact p.val (2 : PadicAlgCl p.val) (e₂ p) :=
  VExact.two
private theorem near {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j)
    {r : ℝ} (hr : 1 ≤ r) (hu : JExact (u - 1) r (r - 1)) :
    JBound (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) ∧
    min (padVal (A i (j*u) 1)) (padVal (B (j*u) 1)) = e₂ p / 2 := by
  have es := es p
  have hjs := hj
  simp [Root, e] at hjs
  have hv : VExact p.val (1 - j) (e₂ p / 2) := by
    have h := ((val_two p).mul hj.padicUnit).neg
    rw [show -(2*j) = (1-j)^2 by linear_combination -hjs, add_zero] at h
    exact_mod_cast h.of_pow (by decide)
  have hdiv := hu.div_loss (JExact.two_of (val_two p))
  let D := 1 + (1-j) * ((u-1)/2)
  have h₁ : JExact (1 : PadicAlgCl p.val) 0 (0 - 1) := JExact.one.mono (by norm_num)
  have hD : JExact D 0 (0 - 1) := by
    have h := ((h₁.bound.sub hj.loss.bound).exact hv).mul hdiv
    exact (h₁.add_of_lt h.bound (by linarith)).mono
      (le_min le_rfl (le_min (by linarith) (by linarith)))
  have hb : B (j*u) 1 = (j-1) * D := by
    unfold D B
    linear_combination (u-1)/2 * hjs
  have vb : VExact p.val (B (j*u) 1) (e₂ p / 2) := by
    rw [hb]; simpa using hv.neg.mul hD.val
  have eq : A i (j*u) 1 / B (j*u) 1 - ε b = i * (u-1) / D := by
    rw [sub_eq_iff_eq_add, div_eq_iff vb.ne, add_mul]
    have he : i * (u-1) / D * B (j*u) 1 = i * (u-1) * (j-1) := by
      rw [hb, mul_comm _ D, ← mul_assoc, div_mul_cancel₀ _ hD.val.ne]
    rw [he, hij]
    unfold A B
    linear_combination (ε b : PadicAlgCl p.val)*hjs
  have hjt : JExact (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) := by
    rw [eq]
    simpa only [zero_add, sub_zero] using (hi.loss.mul_loss hu).div_loss hD
  have va := (exact_eps p.val b).val.add_of_lt hjt.val.bound (by linarith)
  rw [add_sub_cancel] at va
  have va' := va.mul vb
  rw [div_mul_cancel₀ _ vb.ne, zero_add] at va'
  exact ⟨hjt.bound, by rw [va'.padVal, vb.padVal, min_self]⟩
def truncation (p : Nat.Primes) (m : ℝ) :=
  m - 3 * e₂ p - 9/4 * e₃ p
def coef (b : Bool) := score q (hex.weightLog b) 1 (2/3)
def activeGain (p : Nat.Primes) (m : ℝ) (b : Bool) :=
  2 * hex.vf p.val b + truncation p m * coef b + e₂ p / 3
private theorem trunc_nonneg (p : Nat.Primes) (hm : 3 ≤ m) : 0 ≤ truncation p m := by
  unfold truncation
  linarith [es p]
private theorem active {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1)) :
    Point p i (j*u) 1 (activeGain p m b) := by
  have hes := es p
  obtain ⟨hn, hv⟩ := near b hi hj hij (by linarith) hu
  have hdepth : m - 2*e₂ p - 3/2 * e₃ p ≤ hex.depth p.val b (m - 2*e₂ p) := by
    have h := hex.vf_le p.val b
    rw [vd_hex] at h
    rw [depth, vd_hex, wild_hex]
    linarith
  rw [Point, Good, padMin, hv, show (hex.n : ℝ) = 3 by norm_num [n]]
  constructor
  · refine Local.scaled b (truncation p m) (2/3) (coef b) hn
      (by rw [vd_hex, wild_hex]; linarith)
      (trunc_nonneg p hm) (by norm_num) (by norm_num)
      (by unfold truncation; linarith) (by unfold truncation; linarith)
      le_rfl ?_
    unfold activeGain
    linarith
  · unfold cap
    linarith
def inactiveGain (p : Nat.Primes) := -fee p + 2/3 * e₂ p
private theorem avg (p : Nat.Primes) (hm : 3 ≤ m) :
    4 * (rate * m - fee p) ≤
      inactiveGain p + activeGain p m true + inactiveGain p + activeGain p m false := by
  have hc : 4 * rate ≤ coef true + coef false := by
    exact OAI.NumberTheory.Beal.Numerics.numericCoef
  have hh := mul_le_mul_of_nonneg_left hc (trunc_nonneg p hm)
  unfold activeGain inactiveGain fee
  rw [show hex.vf p.val false = 0 from rfl, show hex.vf p.val true = e₃ p / 2 from rfl]
  unfold truncation rate at hh ⊢
  linarith [es p]
private theorem inactive (hi : square.Root i) {a b : ℝ}
    (ha : JExact (u + 1) a (a - 1)) (hb : JExact (u - 1) b (b - 1))
    (hle : 1 ≤ e₂ p + |a - b| / 3) (he : min a b = e₂ p) :
    Point p i u 1 (inactiveGain p) := by
  have ha' : JExact (A i u 1) a (a - 1) := by
    simpa only [A, zero_add] using hi.loss.mul_loss ha
  exact Good.inactive (ha'.div_loss hb) (by norm_num) hle
    (by rw [ha'.padVal, B, hb.padVal, he]) le_rfl
private theorem packet_near (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1))
    (hv : JExact (u + 1) (e₂ p) (e₂ p - 1)) :
    Packet p i u 1 m := by
  have h : e₂ p ≤ m - 2*e₂ p := by linarith [es p]
  refine ⟨_, _, _, _, ?_, active true hi hi (by simp [ε]) hm hu, ?_, ?_, avg p hm⟩
  · exact inactive hi hv hu (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith)
      (min_eq_left h)
  · refine inactive hi (a := m - 2*e₂ p) (b := e₂ p) ?_ ?_
      (by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) (min_eq_right h)
    · rw [show -u+1 = -(u-1) by ring]; exact hu.neg
    · rw [show -u-1 = -(u+1) by ring]; exact hv.neg
  · rw [← neg_mul]
    exact active false hi (by simpa [Root, e] using hi) (by simp [ε]) hm hu
private theorem packet_sq (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u^2 - 1) (m - e₂ p) (m - e₂ p - 1)) :
    Packet p i u 1 m := by
  have hes := es p
  have h := hu.peel_sq_one (val_two p) (by linarith) (by linarith)
  rw [show m - e₂ p - e₂ p = m - 2*e₂ p by ring] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact packet_near hi hm ha hb
  · refine Packet.of_neg (packet_near hi hm ?_ ?_)
    · rw [show -u-1 = -(u+1) by ring]; exact ha.neg
    · rw [show -u+1 = -(u-1) by ring]; exact hb.neg
theorem packet_marked (hi : square.Root i) (hm : 3 ≤ m)
    (h : JExact (u^4 - v^4) m (m - 1)) (hv : JExact (v^4) 0 (0 - 1)) :
    Packet p i u v m := by
  apply Packet.scale _ (by simpa using hv.val.of_pow (by decide))
  have hu := h.div_loss hv
  rw [sub_zero, sub_div, div_self hv.val.ne, ← div_pow,
    show (u/v)^4 = ((u/v)^2)^2 by ring] at hu
  have hes := es p
  rcases hu.peel_sq_one (val_two p) (by linarith) (by linarith) with h₁|h₁
  · exact packet_sq hi hm h₁.1
  · refine Packet.of_rot hi (packet_sq hi hm ?_)
    rw [mul_pow, show i^2 = -1 by simp [Root,e] at hi; linear_combination hi,
      neg_one_mul, show -(u/v)^2 - 1 = -((u/v)^2+1) by ring]
    exact h₁.1.neg
private theorem unit_factors {a b : PadicAlgCl p.val}
    (h : VExact p.val (a*b) 0) (ha : VBound p.val a 0) (hb : VBound p.val b 0) :
    VExact p.val a 0 ∧ VExact p.val b 0 := by
  simp [VExact, VBound] at *
  exact ⟨ha.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hb),
    hb.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) ha)⟩
private theorem unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Point p i u v (-fee p) := by
  have hes := es p
  rw [show u^4 - v^4 = (u+v)*(u-v)*(u^2+v^2) by ring] at h
  have hplus := (hu.add hv).val
  have hminus := (hu.sub hv).val
  have hprod := (unit_factors h (by simpa only [add_zero] using hplus.mul hminus)
    (by simpa only [mul_zero] using (hu.val.pow 2).add (hv.val.pow 2))).1
  obtain ⟨ha, hb⟩ := unit_factors hprod hplus hminus
  have hj : JExact ((u+v)/(u-v)) 0 (0 - e₂ p) := by
    have hx := hv.div ((hu.sub hv).exact hb)
    simp only [neg_zero, mul_zero, sub_zero, zero_add, min_self] at hx
    have htwo : JBound (2 : PadicAlgCl p.val) (e₂ p) 0 :=
      (show JBound (2 : PadicAlgCl p.val) 0 0 by simpa using JBound.natCast (p:=p.val) 2).tighten
        (val_two p).bound
    have hh := JExact.one.bound.add_min (htwo.mul hx)
    rw [show 1 + 2 * (v/(u-v)) = (u+v)/(u-v) by field_simp [hb.ne]; ring] at hh
    exact (hh.exact (by simpa using ha.div hb : VExact p.val _ 0)).mono
      (le_min (by linarith) (le_min (by linarith) (by linarith)))
  have hi' : JExact i 0 (0 - e₂ p) := by
    simpa only [zero_sub, vd_square] using hi.jet
  rw [Point, A, B, show -fee p = -fee p + 2/3*0 by ring]
  refine Good.inactive (r:=0) (D:=e₂ p) ?_ hes.1 (by simp) ?_ hes.1
  · rw [mul_div_assoc]
    simpa only [add_zero] using hi'.mul_loss hj
  · rw [(hi.padicUnit.mul ha).padVal, hb.padVal, add_zero, min_self]
theorem packet_unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Packet p i u v 0 := by
  have hiu : JBound (i*u) 0 (-2*e₂ p) :=
    (hi.jet.bound.mul hu).mono (by simp)
      (le_min (by linarith) (by rw [vd_square]; linarith [es p]))
  have h' : VExact p.val ((i*u)^4 - v^4) 0 := by
    have eq : (i*u)^4 = u^4 := rot_pow i u hi 1
    rwa [eq]
  have even : Even (4:ℕ) := ⟨2,rfl⟩
  exact ⟨_, _, _, _, unmarked hi h hu hv, unmarked hi h' hiu hv,
    unmarked hi (by rwa [even.neg_pow]) hu.neg hv,
    unmarked hi (by rwa [even.neg_pow]) hiu.neg hv, by linarith⟩
end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.DegreeTwelveBound
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
open Real Shape
variable {T N Q : ℕ} {X Y : ℤ}
private theorem signed (h : PrimitiveSum T N Q) :
    ∃ X Y : ℤ, X.natAbs = N ∧ Y.natAbs = Q ∧ X - Y = T := by
  rcases h.eqn with h|h|h
  · exact ⟨N, -(Q:ℤ), by omega⟩
  · exact ⟨N, Q, by omega⟩
  · exact ⟨-(N:ℤ), -(Q:ℤ), by omega⟩
private theorem int_exact (p : Nat.Primes) (hx : X.natAbs = N) (hn : 0 < N) :
    JExact (X : PadicAlgCl p.val) (N.factorization p.val)
      ((N.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)
private theorem input_bound (p : Nat.Primes) (hx : X.natAbs = N)
    (hn : 0 < N) (fn : Full 4 N)
    {u : PadicAlgCl p.val} (hu : u^4 = X) :
    JBound u 0 (-2 * e₂ p) := by
  have h4 : VExact p.val ((4:ℕ) : PadicAlgCl p.val) (2 * e₂ p) := by
    rw [Nat.cast_ofNat, show (4:PadicAlgCl p.val) = 2*2 by norm_num, two_mul (e₂ p)]
    exact (val_two p).mul (val_two p)
  have he := int_exact p hx hn
  by_cases hd : p.val ∣ N
  · have hm : (4:ℝ) ≤ N.factorization p.val := by exact_mod_cast fn _ p.property hd
    rw [← hu] at he
    exact (he.of_pow h4).bound.mono (by positivity) (by push_cast; linarith)
  · have hm := he.val
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero] at hm
    have hj : JExact (u^4) 0 (0 - 0) := by
      rw [hu, sub_self]
      exact (JBound.intCast X).exact hm
    exact (hj.of_pow h4).bound.mono (by positivity) (by linarith)
private theorem packet (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (hx : X.natAbs = N) (hy : Y.natAbs = Q) (hdiff : X - Y = T)
    (p : Nat.Primes) {i u v : PadicAlgCl p.val}
    (hi : square.Root i) (hu : u^4 = X) (hv : v^4 = Y) :
    Packet p i u v (T.factorization p.val) := by
  have ht : JExact (u^4 - v^4) (T.factorization p.val) ((T.factorization p.val : ℝ)-1) := by
    rw [hu, hv, ← Int.cast_sub]
    exact int_exact p (by omega) h.a_pos
  by_cases hp : p.val ∣ T
  · refine packet_marked hi (by exact_mod_cast fT _ p.property hp) ht ?_
    have hnv : ¬ p.val ∣ Q := by
      intro hd
      have := Nat.dvd_gcd hp hd
      rw [h.ac.gcd_eq_one] at this
      exact p.property.not_dvd_one this
    have he := int_exact p hy h.c_pos
    rwa [← hv, Nat.factorization_eq_zero_of_not_dvd hnv, Nat.cast_zero] at he
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at ht ⊢
    exact packet_unmarked hi ht.val (input_bound p hx h.b_pos fN hu)
      (input_bound p hy h.c_pos fQ hv)
def upper (N Q : ℕ) := log 2 + log (sqrt N + sqrt Q) / 3
private theorem arch (hn : 0 < N)
    (hx : X.natAbs = N) (hy : Y.natAbs = Q) (hne : X ≠ Y)
    {i u v : ℂ} (hi : square.Root i) (hu : u^4 = X) (hv : v^4 = Y) :
    log (‖A i u v‖ ^ ((2:ℝ)/hex.n) + ‖B u v‖ ^ ((2:ℝ)/hex.n)) ≤ upper N Q := by
  have hs {Z : ℤ} {z : ℂ} (hz : z^4 = Z) : ‖z‖^2 = sqrt Z.natAbs := by
    rw [← Real.sqrt_sq (sq_nonneg ‖z‖), ← pow_mul, ← norm_pow,
      show 2*2 = (4:ℕ) by decide, hz]
    simp
  have hh : 1/2 * ‖u+v‖^2 + 1/2 * ‖u-v‖^2 = sqrt N + sqrt Q := by
    rw [← mul_add, parallelogram_law_with_norm ℂ, hs hu, hs hv, hx, hy]
    ring
  have h := (concaveOn_rpow (p := (1:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (sq_nonneg ‖u+v‖)) (Set.mem_Ici.mpr (sq_nonneg ‖u-v‖))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, hh, ← rpow_natCast_mul (norm_nonneg _)] at h
  have hpos : 0 < ‖u-v‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    exact hne (Int.cast_injective (hu.symm.trans hv))
  rw [A, B, norm_mul, hi.norm, one_mul, upper,
    show log (sqrt N + sqrt Q) / 3 = 1/3 * log (sqrt N + sqrt Q) by ring,
    ← log_rpow (by positivity), ← log_mul (by norm_num) (by positivity)]
  apply log_le_log (by positivity)
  rw [show (2:ℝ) / hex.n = ((2:ℕ):ℝ) * (1/3) by norm_num [n]]
  linear_combination 2 * h
private theorem tall (h : PrimitiveSum T N Q) (hHt : 60 ≤ logHt T N Q) :
    9 + 2/3 * log 2 ≤ upper N Q := by
  have hn := h.b_pos
  have ht := h.a_pos
  have hh : logHt T N Q ≤ ((2:ℕ):ℝ) * log (sqrt N + sqrt Q) := by
    rw [logHt, ← log_pow (n := 2)]
    apply log_le_log (by positivity)
    calc
      _ ≤ (N:ℝ) + Q := by
        have hm : max T (max N Q) ≤ N+Q := by have := h.a_le; omega
        exact_mod_cast hm
      _ ≤ _ := by
        rw [add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  push_cast at hh
  unfold upper
  linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
private theorem avoids {i r : Qbar} (hi : i^2 = -1) (hr : r^4 ≠ 1) :
    A i r 1 / B r 1 ≠ 0 ∧ A i r 1 / B r 1 ≠ 1 ∧ A i r 1 / B r 1 ≠ -1 := by
  have hb : r - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hr)
  have ha : i * (r+1) ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hi)
    (by intro h; apply hr; rw [eq_neg_of_add_eq_zero_left h]; norm_num)
  have hs : ((i * (r+1)) / (r-1))^2 ≠ 1 := by
    rw [div_pow]
    intro he
    rw [div_eq_one_iff_eq (pow_ne_zero _ hb), mul_pow, hi] at he
    apply hr
    linear_combination -(r^2 - 1)/2 * he
  unfold A B
  exact ⟨div_ne_zero ha hb, fun h ↦ hs (by rw [h]; simp), fun h ↦ hs (by rw [h]; simp)⟩
private theorem inv_ratio {i : Qbar} (hi : i^2 = -1) (r : Qbar) :
    (A i r 1 / B r 1)⁻¹ = A (-i) (-r) 1 / B (-r) 1 := by
  have he : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by linear_combination -hi)
  unfold A B
  rw [mul_div_assoc, mul_inv, he, inv_div, mul_div_assoc,
    show -r+1 = -(r-1) by ring, show -r-1 = -(r+1) by ring, neg_div_neg_eq]
private theorem envelope (w : Qbar) (hne : X ≠ Y) (hy : Y ≠ 0) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      (∀ (i u v : Qbar), square.Root i → u^4 = X → v^4 = Y → A i u v / B u v ∈ R) := by
  classical
  have hy' : (Y:Qbar) ≠ 0 := by exact_mod_cast hy
  let S := Polynomial.nthRootsFinset 2 (-1:Qbar)
  let U := Polynomial.nthRootsFinset 4 ((X:Qbar) / Y)
  let R := (S ×ˢ U).image (fun x ↦ A x.1 x.2 1 / B x.2 1)
  have mem (t) : t ∈ R ↔ ∃ i r : Qbar, (i^2 = -1 ∧ r^4 = (X:Qbar)/Y) ∧
      A i r 1 / B r 1 = t := by
    simp only [R, S, U, Finset.mem_image, Finset.mem_product, Prod.exists,
      Polynomial.mem_nthRootsFinset (show 0 < 2 by decide),
      Polynomial.mem_nthRootsFinset (show 0 < 4 by decide)]
  refine ⟨R, Finset.card_image_le.trans ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_product]
    have card (n : ℕ) (a : Qbar) : (Polynomial.nthRootsFinset n a).card ≤ n :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
    exact Nat.mul_le_mul (card ..) (card ..)
  · intro t ht σ
    obtain ⟨i, r, ⟨hi,hr⟩, rfl⟩ := (mem t).mp ht
    have hi' : (σ i)^2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    have hr' : (σ r)^4 = (X:Qbar)/Y := by rw [← map_pow, hr]; simp
    rw [show σ (A i r 1 / B r 1) = A (σ i) (σ r) 1 / B (σ r) 1 by simp [A,B], inv_ratio hi']
    constructor
    · exact fun _ ↦ (mem _).mpr ⟨_, _, ⟨hi',hr'⟩, rfl⟩
    · exact fun _ ↦ (mem _).mpr ⟨-(σ i), -(σ r), ⟨by rwa [neg_sq],
        by rwa [(show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow]⟩, rfl⟩
  · intro t ht
    obtain ⟨i, r, ⟨hi,hr⟩, rfl⟩ := (mem t).mp ht
    apply avoids hi
    rwa [hr, Ne, div_eq_one_iff_eq hy', Int.cast_inj]
  · intro i u v hi hu hv
    have hv' : v ≠ 0 := by rintro rfl; exact hy' (by rw [← hv]; norm_num)
    simp [Root, e] at hi
    refine (mem _).mpr ⟨i, u/v, ⟨by linear_combination hi, by rw [div_pow, hu, hv]⟩, ?_⟩
    rw [← mul_div_mul_right _ _ hv', A, B, mul_assoc, add_mul, sub_mul,
      div_mul_cancel₀ _ hv', one_mul]
    rfl
private theorem rot_map {K : Type} [Field K] (σ : Qbar →+* K) (i u : Qbar) (j : Fin 4) :
    σ (rot i u j) = rot (σ i) (σ u) j := by fin_cases j <;> simp [rot]
private theorem cost :
    log 2 + hex.delta + max 0 (log 12 + budget q) + (log 2 + log 3/2) ≤ 4.39 := by
  exact OAI.NumberTheory.Beal.Numerics.numericTwelveCost
theorem via_global (hg : Global Shape.Local)
    (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (hHt : 60 ≤ logHt T N Q) :
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3 := by
  obtain ⟨X,Y,hx,hy,hdiff⟩ := signed h
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  have hne : X ≠ Y := by have := h.a_pos; omega
  obtain ⟨R, card, stable, avoid, mem⟩ := envelope w hne (by have := h.c_pos; omega)
  have gc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let g (p : Nat.Primes) := rate * T.factorization p.val - fee p
  have gs : HasPrimeSum g (rate * log T - (log 2 + log 3/2)) :=
    ((HasPrimeSum.factorization T).const_mul rate).sub
      (HasPrimeSum.two.add (HasPrimeSum.three.div_const 2))
  let a (j : Fin 4) := A i (rot i u j) v
  let b (j : Fin 4) := B (rot i u j) v
  have hpow (j) : rot i u j ^ 4 = X := (rot_pow i u hi j).trans hu
  have hmem (j) : a j / b j ∈ R := mem i _ v hi (hpow j) hv
  have hb : primeSum g ≤ upper N Q + hex.delta + max 0 (log 12 + budget q) := by
    refine (hg hex w R a b q (upper N Q) g cap hw stable avoid hmem (by norm_num [q])
      gs.fin gc.fin ?_ ?_ (by rw [gc.eq]; exact tall h hHt)).trans ?_
    · intro j σ
      simp only [a,b,A,B,map_mul,map_add,map_sub]
      exact arch h.b_pos hx hy hne (hi.map σ)
        (by rw [← map_pow, hpow, map_intCast]) (by rw [← map_pow, hv, map_intCast])
    · intro p σ
      have pkt := packet h fT fN fQ hx hy hdiff p (i:=σ i) (u:=σ u) (v:=σ v)
        (hi.map σ) (by rw [← map_pow, hu, map_intCast]) (by rw [← map_pow, hv, map_intCast])
      obtain ⟨d, hd, hsum⟩ := pkt.to_fin
      refine ⟨fun j ↦ d j - hex.padMin (σ (a j)) (σ (b j)), fun j ↦ ?_, ?_⟩
      · simp only [a,b,A,B,map_mul,map_add,map_sub,rot_map]
        exact hd j
      · simpa only [sub_add_cancel, Fintype.card_fin, Nat.cast_ofNat, g] using hsum
    · have hpos : 0 < R.card := Finset.card_pos.mpr ⟨_, hmem 0⟩
      have hn := hex.n_pos
      gcongr
      have hcard : (R.card : ℝ) ≤ 8 := by exact_mod_cast card
      norm_num [n]
      linarith
  rw [gs.eq, upper, rate] at hb
  linear_combination hb + cost
end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.DegreeTwelveEstimate
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
open Real Shape
private theorem bits (hg : Global Shape.Local) {T N Q k : ℕ}
    (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s)
    (ht : ((max T (max N Q) : ℕ) : ℝ) ≤ r * T)
    (hn : (N : ℝ) ≤ s^2 * ((max T (max N Q) : ℕ) : ℝ))
    (hk : 60 ≤ k * log 2)
    (hc : 4.39 + 0.2001 * log r + log (s + 1) / 3 < (0.2001 - 1/6) * (k * log 2)) :
    max T (max N Q) < 2^k := by
  by_contra! hm
  let M : ℝ := (max T (max N Q) : ℕ)
  have ht' := h.a_pos
  have hn' := h.b_pos
  have hp : 0 < M := by unfold M; positivity
  have ge : k * log 2 ≤ log M := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by unfold M; exact_mod_cast hm)
  have bd := via_global hg h fT fN fQ (hk.trans ge)
  have hi : sqrt N + sqrt Q ≤ (s + 1) * sqrt M := by
    have hh := sqrt_le_sqrt hn
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs] at hh
    rw [add_mul, one_mul]
    exact add_le_add hh (sqrt_le_sqrt (by unfold M; exact_mod_cast show Q ≤ max T (max N Q) by omega))
  have h₁ := log_le_log (by positivity) hi
  have h₂ := log_le_log hp ht
  rw [log_mul (by positivity) (by positivity), log_sqrt hp.le] at h₁
  rw [log_mul hr.ne' (by positivity)] at h₂
  linarith
end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
namespace OAI.NumberTheory.Beal.Cyclic
theorem degreeTwelve_of_global (hg : Global Shape.Local) : DegreeTwelve where
  bound := DegreeTwelve.via_global hg
  lt {T N Q} h fT fN fQ ht := by
    refine DegreeTwelve.bits hg h fT fN fQ 2 1 (by norm_num) (by norm_num) ?_ ?_
      OAI.NumberTheory.Beal.Numerics.numericHK206 OAI.NumberTheory.Beal.Numerics.numericHC206
    · exact_mod_cast show max T (max N Q) ≤ 2*T by omega
    · rw [one_pow, one_mul]
      exact_mod_cast show N ≤ max T (max N Q) by omega
  sharp {T N Q} h fT fN fQ hn := by
    refine DegreeTwelve.bits hg h fT fN fQ (256/255) (1/16) (by norm_num) (by norm_num) ?_ ?_
      OAI.NumberTheory.Beal.Numerics.numericHK191 OAI.NumberTheory.Beal.Numerics.numericHC191
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      have := h.c_le
      exact_mod_cast show max T (max N Q) * 255 ≤ 256*T by omega
    · rw [show ((1:ℝ)/16)^2 = 1/256 by norm_num, one_div, le_inv_mul_iff₀ (by norm_num)]
      exact_mod_cast show 256*N ≤ max T (max N Q) by omega
end OAI.NumberTheory.Beal.Cyclic
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.FiberNumbers
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape
lemma expense_six : six.expense 1 ≤ 3.002 := by
  exact OAI.NumberTheory.Beal.Numerics.numericExpense6
lemma valid_six : six.Valid 3 0.40026 := by
  exact ⟨by norm_num [Fiber.minM], OAI.NumberTheory.Beal.Numerics.numericCap3, OAI.NumberTheory.Beal.Numerics.numericTame3⟩
lemma expense_four : four.expense 1 ≤ 2.020 := by
  exact OAI.NumberTheory.Beal.Numerics.numericExpense4
lemma expense_three : three.expense 1 ≤ 1.586 := by
  exact OAI.NumberTheory.Beal.Numerics.numericExpense3
lemma valid_four : four.Valid 4 0.54638 := by
  exact ⟨by norm_num [Fiber.minM], OAI.NumberTheory.Beal.Numerics.numericCap4, OAI.NumberTheory.Beal.Numerics.numericTame4⟩
lemma valid_three : three.Valid 7 0.70260 := by
  exact ⟨by norm_num [Fiber.minM], OAI.NumberTheory.Beal.Numerics.numericCap7, OAI.NumberTheory.Beal.Numerics.numericTame7⟩
lemma d_three : three.d = 3 := by simp [d, k, s, n]
lemma d_four : four.d = 4 := by simp [d, k, s, n]; norm_num
lemma d_six : six.d = 6 := by simp [d, k, s, n]; norm_num
end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end
