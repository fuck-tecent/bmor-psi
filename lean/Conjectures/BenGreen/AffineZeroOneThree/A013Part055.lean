import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct110yyxx : Tree :=
  (.bis 2 4 (.bis 0 3 (single5 0 y2mb y2md y2ly y2ng) (.bis 2 3 (single5 y2ly y2mb y2md y2mc y2ng) (.bis 1 3 (single5 y2ly y2mb y2mc y2ma y2ng) (single5 y2ly y2ma y2mc y2li y2ng)))) (.bis 0 3 (.bis 0 4 (single5 0 y2mb y2ng y2ly y2mi) (.bis 1 4 (single5 y2mi y2mb y2ng y2ly y2ng) (.bis 3 4 (single5 y2mi y2ng y2ng y2ly y2n8) (single5 y2mi y2ng y2ng y2n8 y2mg)))) (.bis 1 4 (.bis 1 3 (single5 y2ly y2mb y2ng y2ma y2ng) (single5 y2ly y2ma y2ng y2li y2ng)) (.bis 0 4 (single5 y2ly y2ng y2ng y2li y2n8) (.bis 3 4 (single5 y2n8 y2ng y2ng y2li y2n6) (single5 y2n8 y2ng y2ng y2n6 y2mg))))))

theorem ct110yyxxProof : Seen true (rootSlice true true false .yyxx) := by
  refine ⟨ct110yyxx, ?_⟩
  decide +kernel

end Affine013.Cert
