import Conjectures.FiveFlow.EightCycleFarkasCertificate.BlockSum

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

lemma rep_4 : blockSum [[0, 1], [2, 3, 4], [5, 6, 7]] = 0 := by decide
lemma rep_10 : blockSum [[0, 1], [2, 3, 5, 7], [4, 6]] = 0 := by decide
lemma rep_13 : blockSum [[0, 1], [2, 3, 7], [4, 5, 6]] = 0 := by decide
lemma rep_14 : blockSum [[0, 1], [2, 4], [3, 6], [5, 7]] = 0 := by decide
lemma rep_22 : blockSum [[0, 1], [2, 5, 6], [3, 4, 7]] = 0 := by decide
lemma rep_23 : blockSum [[0, 1], [2, 6], [3, 7], [4, 5]] = 0 := by decide
lemma rep_24 : blockSum [[0, 1], [2, 7], [3, 4, 5, 6]] = 0 := by decide
lemma rep_27 : blockSum [[0, 1, 2], [3, 4, 5, 6, 7]] = 0 := by decide
lemma rep_30 : blockSum [[0, 1, 2], [3, 5, 7], [4, 6]] = 0 := by decide
lemma rep_35 : blockSum [[0, 1, 2, 3, 4, 6], [5, 7]] = 0 := by decide
lemma rep_42 : blockSum [[0, 1, 2, 4, 6], [3, 5, 7]] = 0 := by decide
lemma rep_43 : blockSum [[0, 1, 2, 5], [3, 4, 6, 7]] = 0 := by decide
lemma rep_45 : blockSum [[0, 1, 2, 5], [3, 7], [4, 6]] = 0 := by decide
lemma rep_47 : blockSum [[0, 1, 3], [2, 5], [4, 6, 7]] = 0 := by decide
lemma rep_56 : blockSum [[0, 1, 3, 6], [2, 4], [5, 7]] = 0 := by decide
lemma rep_59 : blockSum [[0, 1, 4], [2, 3, 6], [5, 7]] = 0 := by decide
lemma rep_63 : blockSum [[0, 1, 4], [2, 6], [3, 5, 7]] = 0 := by decide
lemma rep_64 : blockSum [[0, 1, 4, 5], [2, 3, 6, 7]] = 0 := by decide
lemma rep_68 : blockSum [[0, 2], [1, 3, 5, 7], [4, 6]] = 0 := by decide
lemma rep_69 : blockSum [[0, 2], [1, 4], [3, 6], [5, 7]] = 0 := by decide
lemma rep_77 : blockSum [[0, 2, 5], [1, 4, 6], [3, 7]] = 0 := by decide
lemma rep_79 : blockSum [[0, 3], [1, 6], [2, 5], [4, 7]] = 0 := by decide

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux
