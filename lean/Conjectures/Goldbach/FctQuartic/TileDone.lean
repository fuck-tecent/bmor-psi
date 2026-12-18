import Conjectures.Goldbach.FctQuartic.Panel0
import Conjectures.Goldbach.FctQuartic.Panel1
import Conjectures.Goldbach.FctQuartic.Panel2
import Conjectures.Goldbach.FctQuartic.Panel3
import Conjectures.Goldbach.FctQuartic.Panel4
import Conjectures.Goldbach.FctQuartic.Panel5
import Conjectures.Goldbach.FctQuartic.Panel6
import Conjectures.Goldbach.FctQuartic.Panel7
import Conjectures.Goldbach.FctQuartic.Panel8
import Conjectures.Goldbach.FctQuartic.Panel9
import Conjectures.Goldbach.FctQuartic.Panel10
import Conjectures.Goldbach.FctQuartic.Panel11
import Conjectures.Goldbach.FctQuartic.Panel12
import Conjectures.Goldbach.FctQuartic.Panel13
import Conjectures.Goldbach.FctQuartic.Panel14
import Conjectures.Goldbach.FctQuartic.Panel15
import Conjectures.Goldbach.FctQuartic.Panel16
import Conjectures.Goldbach.FctQuartic.Panel17
import Conjectures.Goldbach.FctQuartic.Panel18
import Conjectures.Goldbach.FctQuartic.Panel19
import Conjectures.Goldbach.FctQuartic.Panel20
import Conjectures.Goldbach.FctQuartic.Panel21
import Conjectures.Goldbach.FctQuartic.Panel22
import Conjectures.Goldbach.FctQuartic.Panel23
import Conjectures.Goldbach.FctQuartic.Panel24
import Conjectures.Goldbach.FctQuartic.Panel25
import Conjectures.Goldbach.FctQuartic.Panel26
import Conjectures.Goldbach.FctQuartic.Panel27
import Conjectures.Goldbach.FctQuartic.Panel28
import Conjectures.Goldbach.FctQuartic.Panel29
import Conjectures.Goldbach.FctQuartic.Panel30
import Conjectures.Goldbach.FctQuartic.Panel31
namespace Quartic.Tile
theorem pass0 : l7.all (check 0 0) = true := by
  simp only [l7,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨pass000,pass010,pass020,pass030,pass040,pass050,pass060,pass070,pass080,pass090,pass100,pass110,pass120,pass130,pass140,pass150,pass160,pass170,pass180,pass190,pass200,True.intro⟩
theorem pass1 : l7.all (check 0 1015) = true := by
  simp only [l7,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨pass001,pass011,pass021,pass031,pass041,pass051,pass061,pass071,pass081,pass091,pass101,pass111,pass121,pass131,pass141,pass151,pass161,pass171,pass181,pass191,pass201,True.intro⟩
theorem pass2 : l7.all (check 209 0) = true := by
  simp only [l7,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨pass002,pass012,pass022,pass032,pass042,pass052,pass062,pass072,pass082,pass092,pass102,pass112,pass122,pass132,pass142,pass152,pass162,pass172,pass182,pass192,pass202,True.intro⟩
end Quartic.Tile
