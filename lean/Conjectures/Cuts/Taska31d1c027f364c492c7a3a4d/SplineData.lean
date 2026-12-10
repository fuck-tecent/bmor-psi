import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline0
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline1
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline2
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline3
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline4
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline5
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline6
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.Spline7

namespace TA31D

def splGrpA : Nat := (Nat.add (Nat.add splA_0 (Nat.add (Nat.shiftLeft splA_1 65536) (Nat.shiftLeft splA_2 131072))) (Nat.add (Nat.add (Nat.shiftLeft splA_3 196608) (Nat.shiftLeft splA_4 262144)) (Nat.add (Nat.shiftLeft splA_5 327680) (Nat.shiftLeft splA_6 393216))))
def splGrpB : Nat := (Nat.add (Nat.add (Nat.add splB_0 (Nat.shiftLeft splB_1 65536)) (Nat.add (Nat.shiftLeft splB_2 131072) (Nat.shiftLeft splB_3 196608))) (Nat.add (Nat.add (Nat.shiftLeft splB_4 262144) (Nat.shiftLeft splB_5 327680)) (Nat.add (Nat.shiftLeft splB_6 393216) (Nat.shiftLeft splB_7 458752))))
def splGrpC : Nat := (Nat.add (Nat.add (Nat.add splC_0 (Nat.shiftLeft splC_1 65536)) (Nat.add (Nat.shiftLeft splC_2 131072) (Nat.shiftLeft splC_3 196608))) (Nat.add (Nat.add (Nat.shiftLeft splC_4 262144) (Nat.shiftLeft splC_5 327680)) (Nat.add (Nat.shiftLeft splC_6 393216) (Nat.shiftLeft splC_7 458752))))
def splGrpD : Nat := (Nat.add (Nat.add (Nat.add splD_0 (Nat.shiftLeft splD_1 65536)) (Nat.add (Nat.shiftLeft splD_2 131072) (Nat.shiftLeft splD_3 196608))) (Nat.add (Nat.add (Nat.shiftLeft splD_4 262144) (Nat.shiftLeft splD_5 327680)) (Nat.add (Nat.shiftLeft splD_6 393216) (Nat.add (Nat.shiftLeft splD_7 458752) (Nat.shiftLeft splD_8 524288)))))
def splGrpE : Nat := (Nat.add (Nat.add (Nat.add splE_0 (Nat.shiftLeft splE_1 65536)) (Nat.add (Nat.shiftLeft splE_2 131072) (Nat.add (Nat.shiftLeft splE_3 196608) (Nat.shiftLeft splE_4 262144)))) (Nat.add (Nat.add (Nat.shiftLeft splE_5 327680) (Nat.add (Nat.shiftLeft splE_6 393216) (Nat.shiftLeft splE_7 458752))) (Nat.add (Nat.shiftLeft splE_8 524288) (Nat.add (Nat.shiftLeft splE_9 589824) (Nat.shiftLeft splE_10 655360)))))
def splGrpF : Nat := (Nat.add (Nat.add (Nat.add splF_0 (Nat.add (Nat.shiftLeft splF_1 65536) (Nat.shiftLeft splF_2 131072))) (Nat.add (Nat.shiftLeft splF_3 196608) (Nat.add (Nat.shiftLeft splF_4 262144) (Nat.shiftLeft splF_5 327680)))) (Nat.add (Nat.add (Nat.shiftLeft splF_6 393216) (Nat.add (Nat.shiftLeft splF_7 458752) (Nat.shiftLeft splF_8 524288))) (Nat.add (Nat.shiftLeft splF_9 589824) (Nat.add (Nat.shiftLeft splF_10 655360) (Nat.shiftLeft splF_11 720896)))))

def grpSpline (g : Nat) : Nat :=
  if g = 0 then splGrpA
  else if g = 1 then splGrpB
  else if g = 2 then splGrpC
  else if g = 3 then splGrpD
  else if g = 4 then splGrpE
  else splGrpF

end TA31D
