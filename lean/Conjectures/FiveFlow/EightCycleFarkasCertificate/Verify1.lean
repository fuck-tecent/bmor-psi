import Conjectures.FiveFlow.EightCycleFarkasCertificate.BlockSum

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

lemma rep_6 : blockSum [[0, 1], [2, 3, 4, 6], [5, 7]] = 0 := by decide
lemma rep_11 : blockSum [[0, 1], [2, 3, 6], [4, 5, 7]] = 0 := by decide
lemma rep_12 : blockSum [[0, 1], [2, 3, 6, 7], [4, 5]] = 0 := by decide
lemma rep_19 : blockSum [[0, 1], [2, 4, 7], [3, 5, 6]] = 0 := by decide
lemma rep_21 : blockSum [[0, 1], [2, 5], [3, 7], [4, 6]] = 0 := by decide
lemma rep_29 : blockSum [[0, 1, 2], [3, 5, 6], [4, 7]] = 0 := by decide
lemma rep_33 : blockSum [[0, 1, 2, 3], [4, 6], [5, 7]] = 0 := by decide
lemma rep_34 : blockSum [[0, 1, 2, 3, 4, 5, 6, 7]] = 0 := by decide
lemma rep_46 : blockSum [[0, 1, 3], [2, 4, 6], [5, 7]] = 0 := by decide
lemma rep_49 : blockSum [[0, 1, 3], [2, 5, 7], [4, 6]] = 0 := by decide
lemma rep_51 : blockSum [[0, 1, 3, 4], [2, 6], [5, 7]] = 0 := by decide
lemma rep_58 : blockSum [[0, 1, 3, 6], [2, 5], [4, 7]] = 0 := by decide
lemma rep_61 : blockSum [[0, 1, 4], [2, 5, 6], [3, 7]] = 0 := by decide
lemma rep_67 : blockSum [[0, 2], [1, 3], [4, 6], [5, 7]] = 0 := by decide
lemma rep_73 : blockSum [[0, 2, 4], [1, 5, 7], [3, 6]] = 0 := by decide
lemma rep_75 : blockSum [[0, 2, 4, 6], [1, 5], [3, 7]] = 0 := by decide
lemma rep_78 : blockSum [[0, 3], [1, 5], [2, 6], [4, 7]] = 0 := by decide

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux
