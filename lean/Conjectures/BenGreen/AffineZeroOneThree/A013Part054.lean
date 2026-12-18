import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct110xyyxlrlrl : Tree :=
  (.bis 0 1 (.bis 0 2 (.bis 1 3 (single5 y2n8 y2na y2n9 y2nb y2ms) (.bis 3 4 (single5 y2n8 y2nb y2n9 y2li y2n7) (single5 y2n8 y2nb y2n9 y2n7 y2ms))) (.bis 2 4 (.bis 1 3 (single5 y2n9 y2na y2le y2nb y2mt) (single5 y2n9 y2nb y2le y2li y2mt)) (.bis 1 3 (single5 y2n9 y2na y2mt y2nb y2ms) (.bis 3 4 (single5 y2n9 y2nb y2mt y2li y2n7) (single5 y2n9 y2nb y2mt y2n7 y2ms))))) (.bis 2 4 (.bis 0 3 (single5 y2na 0 y2le y2nb y2mt) (single5 y2nb 0 y2le y2li y2mt)) (.bis 0 3 (single5 y2na 0 y2mt y2nb y2ms) (.bis 3 4 (single5 y2nb 0 y2mt y2li y2n7) (single5 y2nb 0 y2mt y2n7 y2ms)))))

theorem ct110xyyxlrlrlProof : Seen true ((((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1).sub 0 4).sub 4 2) := by
  refine ⟨ct110xyyxlrlrl, ?_⟩
  decide +kernel

private def ct110xyyxlrlrr : Tree :=
  (.bis 3 4 (.bis 0 1 (.bis 1 3 (single5 y2n8 y2na y2ms y2nb y2n6) (.bis 2 3 (single5 y2n8 y2nb y2ms y2n7 y2n6) (single5 y2n8 y2nb y2n7 y2li y2n6))) (.bis 0 3 (single5 y2na 0 y2ms y2nb y2n6) (.bis 2 3 (single5 y2nb 0 y2ms y2n7 y2n6) (single5 y2nb 0 y2n7 y2li y2n6)))) (.bis 0 1 (single5 y2n8 y2na y2ms y2n6 y2mg) (single5 y2na 0 y2ms y2n6 y2mg)))

theorem ct110xyyxlrlrrProof : Seen true ((((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1).sub 0 4).sub 2 4) := by
  refine ⟨ct110xyyxlrlrr, ?_⟩
  decide +kernel

private def ct110xyyxlrr : Tree :=
  (.bis 0 4 (.bis 1 4 (.bis 0 1 (single5 y2ly y2lx y2lv y2li y2n9) (single5 y2lx y2le y2lv y2li y2n9)) (single5 y2ly y2n9 y2lv y2li y2n8)) (.bis 2 4 (.bis 0 1 (single5 y2n8 y2n9 y2lv y2li y2mq) (.bis 1 4 (single5 y2n9 y2le y2lv y2li y2mv) (single5 y2n9 y2mv y2lv y2li y2mq))) (.bis 1 4 (.bis 0 1 (.bis 3 4 (single5 y2n8 y2n9 y2mq y2li y2n7) (single5 y2n8 y2n9 y2mq y2n7 y2ms)) (.bis 1 4 (.bis 1 2 (single5 y2n9 y2le y2mv y2li y2mt) (single5 y2n9 y2mv y2mq y2li y2mt)) (.bis 3 4 (single5 y2n9 y2mt y2mq y2li y2n7) (single5 y2n9 y2mt y2mq y2n7 y2ms)))) (.bis 3 4 (.bis 1 3 (single5 y2n8 y2ms y2mq y2n7 y2n6) (single5 y2n8 y2n7 y2mq y2li y2n6)) (single5 y2n8 y2ms y2mq y2n6 y2mg)))))

theorem ct110xyyxlrrProof : Seen true ((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 1 2) := by
  refine ⟨ct110xyyxlrr, ?_⟩
  decide +kernel

private def ct110xyyxrl : Tree :=
  (.bis 0 1 (.bis 1 4 (single5 y2lv y2le y2lh y2li y2mu) (single5 y2lv y2mu y2lh y2li y2mo)) (.bis 1 2 (.bis 0 4 (single5 y2le 0 y2lg y2li y2mu) (single5 y2mu 0 y2lg y2li y2mo)) (.bis 0 4 (single5 y2le y2lg y2lh y2li y2mu) (single5 y2mu y2lg y2lh y2li y2mo))))

theorem ct110xyyxrlProof : Seen true (((rootSlice true true false .xyyx).sub 0 2).sub 4 2) := by
  refine ⟨ct110xyyxrl, ?_⟩
  decide +kernel

private def ct110xyyxrrl : Tree :=
  (.bis 0 4 (.bis 1 4 (.bis 1 2 (single5 y2lv y2le y2mu y2li y2mv) (single5 y2lv y2mu y2mo y2li y2mv)) (single5 y2lv y2mv y2mo y2li y2mq)) (.bis 1 4 (.bis 1 4 (.bis 0 1 (single5 y2mq y2mv y2mo y2li y2mt) (.bis 1 2 (single5 y2mv y2le y2mu y2li y2mt) (single5 y2mv y2mu y2mo y2li y2mt))) (.bis 3 4 (single5 y2mq y2mt y2mo y2li y2n7) (single5 y2mq y2mt y2mo y2n7 y2ms))) (.bis 3 4 (.bis 1 3 (single5 y2mq y2ms y2mo y2n7 y2n6) (single5 y2mq y2n7 y2mo y2li y2n6)) (single5 y2mq y2ms y2mo y2n6 y2mg))))

theorem ct110xyyxrrlProof : Seen true ((((rootSlice true true false .xyyx).sub 0 2).sub 2 4).sub 1 0) := by
  refine ⟨ct110xyyxrrl, ?_⟩
  decide +kernel

private def ct110xyyxrrr : Tree :=
  (.bis 0 4 (.bis 0 4 (.bis 0 2 (single5 y2le 0 y2mu y2li y2mt) (single5 y2mu 0 y2mo y2li y2mt)) (.bis 3 4 (single5 y2mt 0 y2mo y2li y2n7) (single5 y2mt 0 y2mo y2n7 y2ms))) (.bis 3 4 (.bis 0 3 (single5 y2ms 0 y2mo y2n7 y2n6) (single5 y2n7 0 y2mo y2li y2n6)) (single5 y2ms 0 y2mo y2n6 y2mg)))

theorem ct110xyyxrrrProof : Seen true ((((rootSlice true true false .xyyx).sub 0 2).sub 2 4).sub 0 1) := by
  refine ⟨ct110xyyxrrr, ?_⟩
  decide +kernel

private def ct110yxyxl : Tree :=
  (.bis 0 3 (.bis 0 4 (single5 0 y2mb y2lv y2ly y2mi) (.bis 1 4 (single5 y2mi y2mb y2lv y2ly y2ng) (.bis 3 4 (single5 y2mi y2ng y2lv y2ly y2n8) (.bis 2 4 (single5 y2mi y2ng y2lv y2n8 y2mq) (single5 y2mi y2ng y2mq y2n8 y2mg))))) (.bis 1 4 (.bis 1 3 (single5 y2ly y2mb y2lv y2ma y2ng) (single5 y2ly y2ma y2lv y2li y2ng)) (.bis 0 4 (single5 y2ly y2ng y2lv y2li y2n8) (.bis 2 4 (single5 y2n8 y2ng y2lv y2li y2mq) (.bis 3 4 (single5 y2n8 y2ng y2mq y2li y2n6) (single5 y2n8 y2ng y2mq y2n6 y2mg))))))

theorem ct110yxyxlProof : Seen true ((rootSlice true true false .yxyx).sub 2 0) := by
  refine ⟨ct110yxyxl, ?_⟩
  decide +kernel

private def ct110yxyxr : Tree :=
  (.bis 2 4 (.bis 1 3 (single5 y2lv y2mb y2lh y2ma y2mo) (single5 y2lv y2ma y2lh y2li y2mo)) (.bis 1 4 (.bis 1 3 (single5 y2lv y2mb y2mo y2ma y2ng) (single5 y2lv y2ma y2mo y2li y2ng)) (.bis 0 4 (single5 y2lv y2ng y2mo y2li y2mq) (.bis 3 4 (single5 y2mq y2ng y2mo y2li y2n6) (single5 y2mq y2ng y2mo y2n6 y2mg)))))

theorem ct110yxyxrProof : Seen true ((rootSlice true true false .yxyx).sub 0 2) := by
  refine ⟨ct110yxyxr, ?_⟩
  decide +kernel

end Affine013.Cert
