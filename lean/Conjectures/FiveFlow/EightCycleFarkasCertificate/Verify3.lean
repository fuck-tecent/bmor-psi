import Conjectures.FiveFlow.EightCycleFarkasCertificate.BlockSum

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

lemma rep_1 : blockSum [[0, 1], [2, 3], [4, 5, 6, 7]] = 0 := by decide
lemma rep_3 : blockSum [[0, 1], [2, 3], [4, 7], [5, 6]] = 0 := by decide
lemma rep_8 : blockSum [[0, 1], [2, 3, 5], [4, 6, 7]] = 0 := by decide
lemma rep_9 : blockSum [[0, 1], [2, 3, 5, 6], [4, 7]] = 0 := by decide
lemma rep_17 : blockSum [[0, 1], [2, 4, 5, 7], [3, 6]] = 0 := by decide
lemma rep_18 : blockSum [[0, 1], [2, 4, 6], [3, 5, 7]] = 0 := by decide
lemma rep_20 : blockSum [[0, 1], [2, 5], [3, 6], [4, 7]] = 0 := by decide
lemma rep_26 : blockSum [[0, 1], [2, 7], [3, 6], [4, 5]] = 0 := by decide
lemma rep_28 : blockSum [[0, 1, 2], [3, 4, 6], [5, 7]] = 0 := by decide
lemma rep_31 : blockSum [[0, 1, 2], [3, 7], [4, 5, 6]] = 0 := by decide
lemma rep_36 : blockSum [[0, 1, 2, 3, 5], [4, 6, 7]] = 0 := by decide
lemma rep_37 : blockSum [[0, 1, 2, 3, 5, 6], [4, 7]] = 0 := by decide
lemma rep_44 : blockSum [[0, 1, 2, 5], [3, 6], [4, 7]] = 0 := by decide
lemma rep_48 : blockSum [[0, 1, 3], [2, 5, 6], [4, 7]] = 0 := by decide
lemma rep_52 : blockSum [[0, 1, 3, 4, 6], [2, 5, 7]] = 0 := by decide
lemma rep_53 : blockSum [[0, 1, 3, 5], [2, 4, 6, 7]] = 0 := by decide
lemma rep_55 : blockSum [[0, 1, 3, 5], [2, 7], [4, 6]] = 0 := by decide
lemma rep_60 : blockSum [[0, 1, 4], [2, 5], [3, 6, 7]] = 0 := by decide
lemma rep_66 : blockSum [[0, 1, 4, 5], [2, 7], [3, 6]] = 0 := by decide
lemma rep_70 : blockSum [[0, 2], [1, 4, 6], [3, 5, 7]] = 0 := by decide
lemma rep_72 : blockSum [[0, 2], [1, 5], [3, 7], [4, 6]] = 0 := by decide
lemma rep_74 : blockSum [[0, 2, 4, 6], [1, 3, 5, 7]] = 0 := by decide

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux
