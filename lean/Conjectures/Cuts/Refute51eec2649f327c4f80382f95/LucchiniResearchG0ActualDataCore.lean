import Conjectures.Cuts.Refute51eec2649f327c4f80382f95.LucchiniResearchG0FixedDirection
import Conjectures.Cuts.Refute51eec2649f327c4f80382f95.LucchiniResearchG0RowArithmetic
-- 来源 https://github.com/porarrirr/lucchini-20-49 ，Apache-2.0，许可随交付附带。
namespace Lucchini.ActualG0Data
open CrownG0Packing G0FixedDirection
open G0RowArithmetic (Row label valid mask)
set_option maxRecDepth 10000 in
def cocycle : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,843055104,843055104,0,0,843055104,843055104,0,0,843055104,843055104,0,0,843055104,843055104,0,843055104,0,843055104,0,843055104,0,843055104,0,843055104,0,843055104,0,843055104,0,843055104,0,843055104,843055104,0,0,843055104,843055104,0,0,843055104,843055104,0,0,843055104,843055104,0]
set_option maxRecDepth 10000 in
def B (a b : Nat) : Nat := cocycle[a*8+b]?.getD 0
set_option maxRecDepth 10000 in
theorem table_ok : checkTable B = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem direction_ok : checkDirection B markedDirection = true := by decide +kernel
set_option maxRecDepth 10000 in
abbrev K := Kernel B table_ok

end Lucchini.ActualG0Data
