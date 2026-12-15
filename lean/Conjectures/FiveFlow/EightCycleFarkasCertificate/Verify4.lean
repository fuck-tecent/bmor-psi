import Conjectures.FiveFlow.EightCycleFarkasCertificate.BlockSum

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

lemma rep_0 : blockSum [[0, 1], [2, 3], [4, 5], [6, 7]] = 0 := by decide
lemma rep_2 : blockSum [[0, 1], [2, 3], [4, 6], [5, 7]] = 0 := by decide
lemma rep_5 : blockSum [[0, 1], [2, 3, 4, 5, 6, 7]] = 0 := by decide
lemma rep_7 : blockSum [[0, 1], [2, 3, 4, 7], [5, 6]] = 0 := by decide
lemma rep_15 : blockSum [[0, 1], [2, 4], [3, 7], [5, 6]] = 0 := by decide
lemma rep_16 : blockSum [[0, 1], [2, 4, 5, 6], [3, 7]] = 0 := by decide
lemma rep_25 : blockSum [[0, 1], [2, 7], [3, 5], [4, 6]] = 0 := by decide
lemma rep_32 : blockSum [[0, 1, 2, 3], [4, 5, 6, 7]] = 0 := by decide
lemma rep_38 : blockSum [[0, 1, 2, 4], [3, 5, 6, 7]] = 0 := by decide
lemma rep_39 : blockSum [[0, 1, 2, 4], [3, 6], [5, 7]] = 0 := by decide
lemma rep_40 : blockSum [[0, 1, 2, 4, 5], [3, 6, 7]] = 0 := by decide
lemma rep_41 : blockSum [[0, 1, 2, 4, 5, 6], [3, 7]] = 0 := by decide
lemma rep_50 : blockSum [[0, 1, 3], [2, 6], [4, 5, 7]] = 0 := by decide
lemma rep_54 : blockSum [[0, 1, 3, 5], [2, 6], [4, 7]] = 0 := by decide
lemma rep_57 : blockSum [[0, 1, 3, 6], [2, 4, 5, 7]] = 0 := by decide
lemma rep_62 : blockSum [[0, 1, 4], [2, 5, 7], [3, 6]] = 0 := by decide
lemma rep_65 : blockSum [[0, 1, 4, 5], [2, 6], [3, 7]] = 0 := by decide
lemma rep_71 : blockSum [[0, 2], [1, 5], [3, 6], [4, 7]] = 0 := by decide
lemma rep_76 : blockSum [[0, 2, 5], [1, 3, 6], [4, 7]] = 0 := by decide
lemma rep_80 : blockSum [[0, 4], [1, 5], [2, 6], [3, 7]] = 0 := by decide

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux
