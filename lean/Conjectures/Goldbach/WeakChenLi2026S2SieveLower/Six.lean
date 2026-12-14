import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixRows
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixProjection
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile01
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile02
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile03
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile04
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile05
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile06
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile07
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile08
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile09
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile10
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile11
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile12
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile13
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile14
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile15
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile16
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile17
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixTile18

/-! Loss from sets of six primes. The grid covers the full range allowed by
the minimum and the sum condition. Each block carries an integer cost. -/

namespace Wang2.Tail

set_option maxRecDepth 16384 in
theorem six : Estimate 6 0.0043 := by
  let rows := Six.tile01 ++
    Six.tile02 ++
    Six.tile03 ++
    Six.tile04 ++
    Six.tile05 ++
    Six.tile06 ++
    Six.tile07 ++
    Six.tile08 ++
    Six.tile09 ++
    Six.tile10 ++
    Six.tile11 ++
    Six.tile12 ++
    Six.tile13 ++
    Six.tile14 ++
    Six.tile15 ++
    Six.tile16 ++
    Six.tile17 ++
    Six.tile18
  intro P Fs x w F hm h
  refine Six.six_of_rows Six.bound (fun ha hb ht hi hr => Six.bound_sound ha hb ht hi hr) rows ?_ ?_ hm h
  · unfold rows
    decide +kernel
  · unfold rows
    simp only [List.map_append, List.sum_append,
        Six.tile01_sum,
        Six.tile02_sum,
        Six.tile03_sum,
        Six.tile04_sum,
        Six.tile05_sum,
        Six.tile06_sum,
        Six.tile07_sum,
        Six.tile08_sum,
        Six.tile09_sum,
        Six.tile10_sum,
        Six.tile11_sum,
        Six.tile12_sum,
        Six.tile13_sum,
        Six.tile14_sum,
        Six.tile15_sum,
        Six.tile16_sum,
        Six.tile17_sum,
        Six.tile18_sum]
    norm_num

end Wang2.Tail
