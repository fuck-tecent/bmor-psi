import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried07

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace BaseSieve
open Finset Words Edges Tiles TilesChecked IntegerBin LogShort AtomTuples BinTransfer CoarseShort Center ShiftPack WheelSheets FoldCore EdgeTable

noncomputable def Vx:Kf:=(.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode .dead (.liveNode (.liveNode .liveLeaf .dead) .dead))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) .dead))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) .dead) .dead) .dead)))))
noncomputable def J9:Kf:=(.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) .dead) .dead)) .dead) .dead))
noncomputable def Jp:Kf:=(.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode .dead (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode .dead (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) .dead)))) .dead)))
noncomputable def Um:Kf:=(.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode .dead (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .liveLeaf .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) .dead) .dead))) .dead) .dead))
noncomputable def Ez:{v:ℕ // v = Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 4096)) 1}:=⟨_,rfl⟩
noncomputable def EC:{v:ℕ // v = Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 2048)) 1}:=⟨_,rfl⟩
noncomputable def EB:{v:ℕ // v = Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 1024)) 1}:=⟨_,rfl⟩
noncomputable def zf3 (w1 w2 w3 w4:ℕ):zk × zk × zk × zk :=
  zb w1 fun w1 =>
  zb w2 fun w2 =>
  zb w3 fun w3 =>
  zb w4 fun w4 =>
  zb (Nat.shiftRight w1 16777216) fun w1BC =>
  zb (Nat.shiftRight w2 8388608) fun w2BC =>
  zb (Nat.shiftRight w4 4194304) fun w4BC =>
  (K2 12 9 Vx
     (Vy Ph.val (Nat.land w1 Ez.val))
     (Vy Ph.val (Nat.land w1BC Ez.val))
     (Vy Ph.val (Nat.shiftRight w1BC 16777216)),
   K2 11 9 J9
     (Vy IX.val (Nat.land w2 EC.val))
     (Vy IX.val (Nat.land w2BC EC.val))
     (Vy IX.val (Nat.shiftRight w2BC 8388608)),
   IM 12 9 Jp
     (Vy Ph.val w3),
   K2 10 9 Um
     (Vy IW.val (Nat.land w4 EB.val))
     (Vy IW.val (Nat.land w4BC EB.val))
     (Vy IW.val (Nat.shiftRight w4BC 4194304)))
noncomputable def zcz:ℕ × ℕ × ℕ × ℕ → zk × zk × zk × zk
  | (w1,w2,w3,w4) =>zf3 w1 w2 w3 w4
noncomputable def ZS (k:ℕ):zk × zk × zk × zk :=
  zcz (PC 7 (128*k))
noncomputable def zk8 {w N M:ℕ} (f:ℕ → ℕ) (hf:∀ i < N+M,f i < 2^w) :
    Nat.land (word (2^w) (N+M) f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w N)) 1) = word (2^w) N f ∧
    Nat.shiftRight (word (2^w) (N+M) f) (w*N) = word (2^w) M (fun i =>f (N+i)):=by
  rw [IH,Zh,Qv]
  have hlo:=QD (2^w) N f (Nat.two_pow_pos w) (fun i hi =>hf i (by omega))
  have hW:=Words.split (2^w) N M f
  refine ⟨?_,?_⟩
  · rw [pow_mul,hW,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo]
  · rw [Nat.shiftRight_eq_div_pow,pow_mul,hW,Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
      Nat.div_eq_of_lt hlo,Nat.zero_add]
noncomputable def zt6 {w N:ℕ} (f:ℕ → ℕ) (hf:∀ i < 3*N,f i < 2^w) :
    let W:=word (2^w) (3*N) f
    Nat.land W (Nat.sub (Nat.shiftLeft 1 (Nat.mul w N)) 1) = word (2^w) N f ∧
    Nat.land (Nat.shiftRight W (w*N)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w N)) 1) = word (2^w) N (fun i =>f (N+i)) ∧
    Nat.shiftRight (Nat.shiftRight W (w*N)) (w*N) = word (2^w) N (fun i =>f (2*N+i)):=by
  intro W
  have h1:=zk8 (w:=w) (N:=N) (M:=N+N) f (fun i hi =>hf i (by omega))
  rw [show N+(N+N) = 3*N by omega] at h1
  have h2:=zk8 (w:=w) (N:=N) (M:=N) (fun i =>f (N+i)) (fun i hi =>hf (N+i) (by omega))
  refine ⟨h1.1,by rw [h1.2]; exact h2.1,?_⟩
  rw [h1.2,h2.2]; apply sum_congr rfl; intro i _; dsimp only; rw [show N+(N+i) = 2*N+i by omega]
noncomputable def zqI (N:ℕ) (f:ℕ → ℕ) :
    word (2^8) N f +
      ((word (2^8) N (fun i =>f (N+i))+(word (2^8) N (fun i =>f (2*N+i)) <<< (8*N))) <<< (8*N)) =
    word (2^8) (3*N) f:=by
  rw [show 3*N = N+(N+N) by omega,Words.split (2^8) N (N+N),Words.split (2^8) N N,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^8)^N),Nat.mul_comm _ ((2^8)^N)]
  refine congrArg (word (2^8) N f+(2^8)^N * ·) ?_
  refine congrArg (word (2^8) N (fun i =>f (N+i))+(2^8)^N * ·) ?_
  apply sum_congr rfl; intro i _; dsimp only; rw [show N+(N+i) = 2*N+i by omega]
noncomputable def zeA (a:ℕ) (swaps:List (ℕ × ℕ))
    (hsw:∀ s ∈ swaps,s.1 < s.2 ∧ s.2 < a+9)
    (hrot:∀ p:Fin (a+9),IQ swaps p.val = if p.val < 9 then p.val+a else p.val - 9)
    (b:ℕ) (hb:b < 512) (f:ℕ → ℕ) (t:Kf)
    (hf:∀ r < 3*2^a,f r < 2^4096)
    (hlive:ZO t ((List.range 9).map (fun j =>b.testBit (8 - j))) = true) :
    let W:=word (2^4096) (3*2^a) f
    let sh:=4096*2^a
    let m:=Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 (2^a))) 1
    let p:=swaps.map (fun s =>KG (a+9) s.1 s.2)
    VH ((List.range 9).map (fun j =>b.testBit (8 - j)))
      (K2 a 9 t
        (Vy p (Nat.land W m))
        (Vy p (Nat.land (Nat.shiftRight W sh) m))
        (Vy p (Nat.shiftRight (Nat.shiftRight W sh) sh))) =
      word (2^8) (3*2^a) (fun r =>(f r >>> (8*b)) % 256):=by
  intro W sh m p
  have hsp:=zt6 (w:=4096) (N:=2^a) f hf
  dsimp only at hsp
  have h4096:(4096:ℕ) = 8*2^9:=by decide
  rw [hsp.1,hsp.2.1,hsp.2.2]
  have hf':∀ k,(∀ r < 2^a,f (k+r) < 2^(8*2^9)) →
      Vy p (word (2^4096) (2^a) (fun r =>f (k+r))) =
        word (2^(8*2^a)) (2^9) (fun c =>word (2^8) (2^a) (fun r =>(f (k+r) >>> (8*c)) % 256)):=fun k hk =>by
    rw [h4096]; exact zga a 9 swaps hsw hrot (fun r =>f (k+r)) hk
  have hT0:Vy p (word (2^4096) (2^a) f) =
      word (2^(8*2^a)) (2^9) (fun c =>word (2^8) (2^a) (fun r =>(f r >>> (8*c)) % 256)):=by
    rw [h4096]; exact zga a 9 swaps hsw hrot f (fun r hr =>by rw [← h4096]; exact hf r (by omega))
  have hT1:=hf' (2^a) (fun r hr =>by rw [← h4096]; exact hf (2^a+r) (by omega))
  have hT2:=hf' (2*2^a) (fun r hr =>by rw [← h4096]; exact hf (2*2^a+r) (by omega))
  rw [hT0,hT1,hT2]
  have hgb:∀ (g:ℕ → ℕ),∀ c < 2^9,word (2^8) (2^a) (fun r =>(g r >>> (8*c)) % 256) < 2^(8*2^a):=fun g c _ =>by
    have h1:=QD (2^8) (2^a) (fun r =>(g r >>> (8*c)) % 256) (by decide) (fun r _ =>Nat.mod_lt _ (by decide))
    rwa [← pow_mul] at h1
  have hlive':ZO t ((List.range 9).map (fun j =>b.testBit (9 - 1 - j))) = true:=by
    simpa only [show 9 - 1 = 8 by decide] using hlive
  have hsl:=zt0 a 9 b (by omega)
    (fun c =>word (2^8) (2^a) (fun r =>(f r >>> (8*c)) % 256))
    (fun c =>word (2^8) (2^a) (fun r =>(f (2^a+r) >>> (8*c)) % 256))
    (fun c =>word (2^8) (2^a) (fun r =>(f (2*2^a+r) >>> (8*c)) % 256))
    t (hgb f) (hgb (fun r =>f (2^a+r))) (hgb (fun r =>f (2*2^a+r))) hlive'
  rw [show 9 - 1 = 8 by decide] at hsl
  rw [hsl]
  exact zqI (2^a) (fun r =>(f r >>> (8*b)) % 256)
noncomputable def EZ (k:ℕ) (res:zk × zk × zk × zk):Prop :=
  (∀ b < 512,ZO Vx ((List.range 9).map (fun j =>b.testBit (8 - j))) = true →
    VH ((List.range 9).map (fun j =>b.testBit (8 - j))) res.1 =
      word (2^8) 12288 (fun i =>(Qc (12288*k+i) >>> (8*b)) % 256)) ∧
  (∀ b < 512,ZO J9 ((List.range 9).map (fun j =>b.testBit (8 - j))) = true →
    VH ((List.range 9).map (fun j =>b.testBit (8 - j))) res.2.1 =
      word (2^8) 6144 (fun i =>(QR (6144*k+i) >>> (8*b)) % 256)) ∧
  (∀ b < 512,ZO Jp ((List.range 9).map (fun j =>b.testBit (8 - j))) = true →
    VH ((List.range 9).map (fun j =>b.testBit (8 - j))) res.2.2.1 =
      word (2^8) 4096 (fun i =>(Vp (4096*k+i) >>> (8*b)) % 256)) ∧
  (∀ b < 512,ZO Um ((List.range 9).map (fun j =>b.testBit (8 - j))) = true →
    VH ((List.range 9).map (fun j =>b.testBit (8 - j))) res.2.2.2 =
      word (2^8) 3072 (fun i =>(Vq (3072*k+i) >>> (8*b)) % 256))
noncomputable def zt5 (k w1 w2 w3 w4:ℕ)
    (hw1:w1 = word (2^4096) (3*2^12) (fun i =>Qc (12288*k+i)))
    (hw2:w2 = word (2^4096) (3*2^11) (fun i =>QR (6144*k+i)))
    (hw3:w3 = word (2^4096) (2^12) (fun i =>Vp (4096*k+i)))
    (hw4:w4 = word (2^4096) (3*2^10) (fun i =>Vq (3072*k+i))) :
    EZ k (zcz (w1,w2,w3,w4)):=by
  have hev:zcz (w1,w2,w3,w4) =
      (K2 12 9 Vx
         (Vy Ph.val (Nat.land w1 Ez.val))
         (Vy Ph.val (Nat.land (Nat.shiftRight w1 16777216) Ez.val))
         (Vy Ph.val (Nat.shiftRight (Nat.shiftRight w1 16777216) 16777216)),
       K2 11 9 J9
         (Vy IX.val (Nat.land w2 EC.val))
         (Vy IX.val (Nat.land (Nat.shiftRight w2 8388608) EC.val))
         (Vy IX.val (Nat.shiftRight (Nat.shiftRight w2 8388608) 8388608)),
       IM 12 9 Jp
         (Vy Ph.val w3),
       K2 10 9 Um
         (Vy IW.val (Nat.land w4 EB.val))
         (Vy IW.val (Nat.land (Nat.shiftRight w4 4194304) EB.val))
         (Vy IW.val (Nat.shiftRight (Nat.shiftRight w4 4194304) 4194304))):=by
    have h0:zcz (w1,w2,w3,w4) = zf3 w1 w2 w3 w4:=rfl
    rw [h0]; unfold zf3
    rw [bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq]
  have hp10:Ph.val = EU.map (fun s =>KG (12+9) s.1 s.2):=by
    rw [show (12+9:ℕ) = 21 from rfl]; exact Ph.property
  have hp9:IX.val = zcF.map (fun s =>KG (11+9) s.1 s.2):=by
    rw [show (11+9:ℕ) = 20 from rfl]; exact IX.property
  have hp8:IW.val = zcE.map (fun s =>KG (10+9) s.1 s.2):=by
    rw [show (10+9:ℕ) = 19 from rfl]; exact IW.property
  have hm10:Ez.val = Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 (2^12))) 1:=by
    rw [show (2^12:ℕ) = 4096 by decide]; exact Ez.property
  have hm9:EC.val = Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 (2^11))) 1:=by
    rw [show (2^11:ℕ) = 2048 by decide]; exact EC.property
  have hm8:EB.val = Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 (2^10))) 1:=by
    rw [show (2^10:ℕ) = 1024 by decide]; exact EB.property
  unfold EZ
  rw [hev]
  generalize Ph.val = p10 at hp10 ⊢
  generalize IX.val = p9 at hp9 ⊢
  generalize IW.val = p8 at hp8 ⊢
  generalize Ez.val = m10 at hm10 ⊢
  generalize EC.val = m9 at hm9 ⊢
  generalize EB.val = m8 at hm8 ⊢
  refine ⟨?_,?_,?_,?_⟩
  · intro b hb hlive
    dsimp only
    rw [hw1,hm10,hp10]
    have h:=zeA 12 EU zeb.1 zeb.2 b hb (fun i =>Qc (12288*k+i)) Vx (fun _ _ =>zmt _) hlive
    dsimp only at h
    rw [show 4096*2^12 = 16777216 by decide,show 3*2^12 = 12288 by decide] at h
    rw [show 3*2^12 = 12288 by decide]
    exact h
  · intro b hb hlive
    dsimp only
    rw [hw2,hm9,hp9]
    have h:=zeA 11 zcF zld.1 zld.2 b hb (fun i =>QR (6144*k+i)) J9 (fun _ _ =>zmu _) hlive
    dsimp only at h
    rw [show 4096*2^11 = 8388608 by decide,show 3*2^11 = 6144 by decide] at h
    rw [show 3*2^11 = 6144 by decide]
    exact h
  · intro b hb hlive
    dsimp only
    rw [hw3,hp10]
    have h4096:(4096:ℕ) = 8*2^9:=by decide
    have hT:Vy (EU.map (fun s =>KG (12+9) s.1 s.2)) (word (2^4096) (2^12) (fun i =>Vp (4096*k+i))) =
        word (2^(8*2^12)) (2^9) (fun c =>word (2^8) (2^12) (fun r =>(Vp (4096*k+r) >>> (8*c)) % 256)):=by
      rw [h4096]; exact zga 12 9 EU zeb.1 zeb.2 _ (fun r _ =>by rw [← h4096]; exact zmv _)
    rw [hT]
    have hlive':ZO Jp ((List.range 9).map (fun j =>b.testBit (9 - 1 - j))) = true:=by
      simpa only [show 9 - 1 = 8 by decide] using hlive
    have hsl:=zt1 12 9 b (by omega)
      (fun c =>word (2^8) (2^12) (fun r =>(Vp (4096*k+r) >>> (8*c)) % 256)) Jp
      (fun c _ =>by
        have h1:=QD (2^8) (2^12) (fun r =>(Vp (4096*k+r) >>> (8*c)) % 256) (by decide) (fun r _ =>Nat.mod_lt _ (by decide))
        rwa [← pow_mul] at h1)
      hlive'
    rw [show 9 - 1 = 8 by decide] at hsl
    rw [hsl,show (2^12:ℕ) = 4096 by decide]
  · intro b hb hlive
    dsimp only
    rw [hw4,hm8,hp8]
    have h:=zeA 10 zcE zlc.1 zlc.2 b hb (fun i =>Vq (3072*k+i)) Um (fun _ _ =>zmw _) hlive
    dsimp only at h
    rw [show 4096*2^10 = 4194304 by decide,show 3*2^10 = 3072 by decide] at h
    rw [show 3*2^10 = 3072 by decide]
    exact h
noncomputable def znx (k:ℕ):EZ k (ZS k):=by
  have hpb:=zrr 7 (128*k)
  rw [show 96*2^7 = 12288 by decide,show 48*2^7 = 6144 by decide,
    show 32*2^7 = 4096 by decide,show 24*2^7 = 3072 by decide] at hpb
  have hw1:(PC 7 (128*k)).1 = word (2^4096) (3*2^12) (fun i =>Qc (12288*k+i)):=by
    rw [show 3*2^12 = 12288 by decide]
    exact hpb.1.trans (sum_congr rfl fun i _ =>by dsimp only; rw [show 96*(128*k) = 12288*k by ring])
  have hw2:(PC 7 (128*k)).2.1 = word (2^4096) (3*2^11) (fun i =>QR (6144*k+i)):=by
    rw [show 3*2^11 = 6144 by decide]
    exact hpb.2.1.trans (sum_congr rfl fun i _ =>by dsimp only; rw [show 48*(128*k) = 6144*k by ring])
  have hw3:(PC 7 (128*k)).2.2.1 = word (2^4096) (2^12) (fun i =>Vp (4096*k+i)):=by
    rw [show (2^12:ℕ) = 4096 by decide]
    exact hpb.2.2.1.trans (sum_congr rfl fun i _ =>by dsimp only; rw [show 32*(128*k) = 4096*k by ring])
  have hw4:(PC 7 (128*k)).2.2.2 = word (2^4096) (3*2^10) (fun i =>Vq (3072*k+i)):=by
    rw [show 3*2^10 = 3072 by decide]
    exact hpb.2.2.2.trans (sum_congr rfl fun i _ =>by dsimp only; rw [show 24*(128*k) = 3072*k by ring])
  have hsp:∀ p:ℕ × ℕ × ℕ × ℕ,
      p.1 = word (2^4096) (3*2^12) (fun i =>Qc (12288*k+i)) →
      p.2.1 = word (2^4096) (3*2^11) (fun i =>QR (6144*k+i)) →
      p.2.2.1 = word (2^4096) (2^12) (fun i =>Vp (4096*k+i)) →
      p.2.2.2 = word (2^4096) (3*2^10) (fun i =>Vq (3072*k+i)) →
      EZ k (zcz p) :=
    fun ⟨w1,w2,w3,w4⟩ =>zt5 k w1 w2 w3 w4
  unfold ZS
  exact hsp (PC 7 (128*k)) hw1 hw2 hw3 hw4

end BaseSieve

end B6f45

end
