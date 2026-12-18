import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct011xxyyrr : Tree :=
  (.bis 1 3 (.bis 0 4 (.bis 0 2 (leaf5 .parAll y9 y196 y1o y1dq yzy yls y1mu yma y1n1 y10j) (.bis 2 3 (leaf5 .half y1u y18d y1s y1nd y107 y1mx y1mw ynn y1nk y2hc) (leaf5 .parAll y1o y196 y1n2 y1dq yzy yma y1mu y1nl y1n1 y10j))) (.bis 2 3 (.bis 1 2 (leaf5 .parAll yzy y196 y2gz y1n2 yzz y10j y1mu y2hd y1nl y111) (leaf5 .parAll yzy y2gz y5y y1n2 yzz y10j y2hd ymd y1nl y111)) (leaf5 .parAll yzy y196 y1n2 y1dq yzz y10j y1mu y1nl y1n1 y111))) (.bis 3 4 (.bis 2 3 (.bis 0 2 (leaf5 .parAll y9 y1dq y1o y5q y10b yls y1n1 yma ync y114) (.bis 1 2 (leaf5 .parAll y1o y1dq y1n2 y5q y10b yma y1n1 y1nl ync y114) (leaf5 .parAll y1o y1n2 y5y y5q y10b yma y1nl ymd ync y114))) (leaf5 .parAll y9 y1dq y5q ynd y10b yls y1n1 ync yne y114)) (.bis 0 4 (.bis 0 2 (leaf5 .parAll y9 y1dq y1o y10b yzy yls y1n1 yma y114 y10j) (.bis 1 2 (leaf5 .parAll y1o y1dq y1n2 y10b yzy yma y1n1 y1nl y114 y10j) (leaf5 .parAll y1o y1n2 y5y y10b yzy yma y1nl ymd y114 y10j))) (.bis 1 2 (leaf5 .parAll yzy y1dq y1n2 y10b yzz y10j y1n1 y1nl y114 y111) (leaf5 .parAll yzy y1n2 y5y y10b yzz y10j y1nl ymd y114 y111)))))

theorem ct011xxyyrrProof : Seen false (((rootSlice false true true .xxyy).upper).sub 0 3) := by
  refine ⟨ct011xxyyrr, ?_⟩
  decide +kernel

private def ct011xyxyll : Tree :=
  (.bis 1 3 (leaf5 .rawAll y54 y2he y1sp y1dr y2hf y58 y2hg y1sq y2hh y2hi) (.bis 0 3 (leaf5 .rawAll y54 y1dr y1sp y57 y2hf y58 y2hh y1sq y5c y2hi) (.bis 0 3 (leaf5 .parAll y4 y1do y1sr yry y2hj y9 y1dq y1ss ya4 y2hk) (leaf5 .lin y9y y1e8 y1sw yae y2hl yaf y1ed y1sy yai y2hm))))

theorem ct011xyxyllProof : Seen false (((rootSlice false true true .xyxy).lower).sub 4 2) := by
  refine ⟨ct011xyxyll, ?_⟩
  decide +kernel

private def ct011xyxylrl : Tree :=
  (.bis 1 3 (.bis 0 4 (.bis 0 1 (leaf5 .rawAll y54 y54 y2hf y1dr y11c y58 y58 y2hi y2hh y11d) (leaf5 .parAll y1oh y193 y2hj y1do y11e y189 y196 y2hk y1dq y11g)) (leaf5 .parAll y11e y193 y2hj y1do y10a y11g y196 y2hk y1dq y10b)) (.bis 0 3 (.bis 0 4 (leaf5 .rawAll y54 y1dr y2hf y57 y11c y58 y2hh y2hi y5c y11d) (leaf5 .parAll y11e y1do y2hj y4 y10a y11g y1dq y2hk y9 y10b)) (.bis 0 3 (leaf5 .parAll y4 y1do y2hj yry y10a y9 y1dq y2hk ya4 y10b) (leaf5 .lin y9y y1e8 y2hl yae y9w yaf y1ed y2hm yai yag))))

theorem ct011xyxylrlProof : Seen false ((((rootSlice false true true .xyxy).lower).sub 2 4).sub 4 3) := by
  refine ⟨ct011xyxylrl, ?_⟩
  decide +kernel

private def ct011xyxylrr : Tree :=
  (.bis 0 3 (.bis 3 4 (.bis 0 1 (leaf5 .parAll y0 y1oh y2hj y11e y11i y5 y189 y2hk y11g y11j) (leaf5 .parAll y1oh y193 y2hj y11e y11i y189 y196 y2hk y11g y11j)) (.bis 2 4 (.bis 0 1 (.half (leaf5 .split y11k y2hn y2ho y11m y2hp y126 y2hq y2hr y129 y2hs) (.bis 0 4 (leaf5 .parAll y2ht y188 y2hu y124 y2hv y5 y189 y2hk y11j y2hw) (leaf5 .parAll y2hv y188 y2hu y124 y2hx y2hw y189 y2hk y11j y2hy))) (leaf5 .parAll y1oh y193 y2hj y11i y2hz y189 y196 y2hk y11j y2hy)) (.bis 0 4 (.half (.bis 0 1 (leaf5 .rawAll y54 y54 y2i0 y11v y11w y11x y11x y2i1 y120 y121) (leaf5 .parAll y1oh y193 y2hz y11i yzs y188 y194 y2hx y124 y125)) (.bis 0 2 (.bis 1 4 (.bis 0 1 (leaf5 .parAll y2ht y188 y2hv y124 y2i2 y5 y189 y2hw y11j y2gt) (leaf5 .parAll y188 y194 y2hv y124 y2i2 y189 y196 y2hw y11j y2gt)) (leaf5 .parAll y2ht y2i2 y2hv y124 y125 y5 y2gt y2hw y11j yzw)) (leaf5 .parAll y2hv y194 y2hx y124 y125 y2hw y196 y2hy y11j yzw))) (.half (leaf5 .parAll yzs y193 y2hz y11i yzv y125 y194 y2hx y124 y12b) (leaf5 .parAll y125 y194 y2hx y124 y12b yzw y196 y2hy y11j yzz))))) (.bis 0 4 (leaf5 .parAll y11e y193 y2hj y10a y11i y11g y196 y2hk y10b y11j) (leaf5 .parAll y11i y193 y2hj y10a yzv y11j y196 y2hk y10b yzz)))

theorem ct011xyxylrrProof : Seen false ((((rootSlice false true true .xyxy).lower).sub 2 4).sub 3 4) := by
  refine ⟨ct011xyxylrr, ?_⟩
  decide +kernel

private def ct011xyxyrl : Tree :=
  (.bis 0 3 (.bis 1 3 (.bis 0 4 (leaf5 .split y11o y2i3 y2i4 y2i5 y2i6 y12d y2i7 y2i8 y2i9 y2ia) (leaf5 .parAll y2ib y196 y1ss y2ic y2hk y2id y1mu y1t0 y2ie y2if)) (.bis 0 4 (leaf5 .rawAll y58 y2ig y1sq y5c y2ih ylj y2ii y1sz yln y2ij) (leaf5 .rawAll y2ih y2ig y1sq y5c y2hi y2ij y2ii y1sz yln y2ik))) (.bis 1 3 (leaf5 .parAll y9 y196 y1ss y1dq y2hk yls y1mu y1t0 y1n1 y2if) (leaf5 .parAll y9 y1dq y1ss ynd y2hk yls y1n1 y1t0 yne y2if)))

theorem ct011xyxyrlProof : Seen false (((rootSlice false true true .xyxy).upper).sub 4 2) := by
  refine ⟨ct011xyxyrl, ?_⟩
  decide +kernel

private def ct011xyxyrr : Tree :=
  (.bis 0 3 (.bis 0 4 (.bis 1 3 (.bis 0 2 (leaf5 .split y11o y2i3 y2i6 y2i5 yzp y12d y2i7 y2ia y2i9 y12j) (leaf5 .parAll y2ib y196 y2hk y2ic yzw y2id y1mu y2if y2ie y10g)) (.bis 0 2 (leaf5 .rawAll y58 y2ig y2ih y5c y10e ylj y2ii y2ij yln y10f) (leaf5 .parAll y2ib y2ic y2hk y9 yzw y2id y2ie y2if yls y10g))) (.bis 3 4 (leaf5 .parAll yzw y196 y2hk y9 yzy y10g y1mu y2if yls y10j) (.bis 0 4 (leaf5 .parAll yzw y196 y2hk yzy y12k y10g y1mu y2if y10j y10z) (leaf5 .parAll y12k y196 y2hk yzy yzz y10z y1mu y2if y10j y111)))) (.bis 1 3 (.bis 0 4 (leaf5 .parAll y9 y196 y2hk y1dq yzy yls y1mu y2if y1n1 y10j) (leaf5 .parAll yzy y196 y2hk y1dq yzz y10j y1mu y2if y1n1 y111)) (.bis 3 4 (leaf5 .parAll y9 y1dq y2hk ynd y10b yls y1n1 y2if yne y114) (.bis 0 4 (leaf5 .parAll y9 y1dq y2hk y10b yzy yls y1n1 y2if y114 y10j) (leaf5 .parAll yzy y1dq y2hk y10b yzz y10j y1n1 y2if y114 y111)))))

theorem ct011xyxyrrProof : Seen false (((rootSlice false true true .xyxy).upper).sub 2 4) := by
  refine ⟨ct011xyxyrr, ?_⟩
  decide +kernel

private def ct011xyyxl : Tree :=
  (.bis 2 4 (leaf5 .rawAll y54 y2he y1sp y2il y2hf y58 y2hg y1sq y2im y2hi) (.bis 2 4 (.bis 0 4 (.bis 0 3 (.bis 0 1 (leaf5 .rawAll y54 y54 y2hf y2in y2io y58 y58 y2hi y2ip y2iq) (leaf5 .parAll y1oh y193 y2hj y2ir y2is y189 y196 y2hk y2it y2hw)) (leaf5 .parAll y2ir y193 y2hj y2iu y2is y2it y196 y2hk y2iv y2hw)) (leaf5 .parAll y2is y193 y2hj y2iu y2hz y2hw y196 y2hk y2iv y2hy)) (.bis 0 4 (.bis 0 3 (.bis 0 1 (.bis 0 2 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (leaf5 .parAll y2is y1oh y2hz y2ir yzs y2hw y189 y2hy y2it yzw)) (.bis 1 4 (leaf5 .parAll y1oh y193 y2hz y2ir y2gs y189 y196 y2hy y2it y2gt) (leaf5 .parAll y1oh y2gs y2hz y2ir yzs y189 y2gt y2hy y2it yzw))) (.bis 3 4 (leaf5 .rawAll y2in y2he y2i0 y2il y2iw y2ip y2hg y2ix y2im y2iy) (.bis 1 4 (leaf5 .rawAll y2in y2he y2i0 y2iw y2gu y2ip y2hg y2ix y2iy y2gv) (leaf5 .parAll y2ir y2gs y2hz y2iz yzs y2it y2gt y2hy y2j0 yzw)))) (.bis 0 3 (.bis 0 1 (leaf5 .parAll yzs y2gs y2hz y2iz yzv yzw y2gt y2hy y2j0 yzz) (leaf5 .parAll y2gs y193 y2hz y2iz yzv y2gt y196 y2hy y2j0 yzz)) (leaf5 .parAll y2iz y193 y2hz y2iu yzv y2j0 y196 y2hy y2iv yzz)))))

theorem ct011xyyxlProof : Seen false ((rootSlice false true true .xyyx).lower) := by
  refine ⟨ct011xyyxl, ?_⟩
  decide +kernel

private def ct011xyyxr : Tree :=
  (.bis 2 4 (.bis 0 4 (.bis 0 3 (leaf5 .split y11o y2i3 y2i4 y2j1 y2i6 y12d y2i7 y2i8 y2j2 y2ia) (leaf5 .parAll y2it y196 y1ss y2iv y2ib y2j3 y1mu y1t0 y2j4 y2id)) (leaf5 .parAll y2ib y196 y1ss y2iv y2hk y2id y1mu y1t0 y2j4 y2if)) (.bis 0 4 (.bis 0 3 (.bis 0 2 (leaf5 .split y11o y2i3 y2i6 y2j1 yzp y12d y2i7 y2ia y2j2 y12j) (leaf5 .parAll y2ib y196 y2hk y2it yzw y2id y1mu y2if y2j3 y10g)) (.bis 3 4 (leaf5 .rawAll y2ip y2hg y2hi y2im y2iy y2j5 y2j6 y2ik y2j7 y2j8) (leaf5 .parAll y2it y196 y2hk y2j0 yzw y2j3 y1mu y2if y2j9 y10g))) (.bis 0 4 (.bis 2 4 (.bis 0 3 (leaf5 .parAll yzw y196 y2hk y2j0 y2ja y10g y1mu y2if y2j9 y2jb) (leaf5 .parAll y2j0 y196 y2hk y2iv y2ja y2j9 y1mu y2if y2j4 y2jb)) (.bis 0 3 (leaf5 .parAll yzw y196 y2ja y2j0 y12k y10g y1mu y2jb y2j9 y10z) (leaf5 .parAll y2j0 y196 y2ja y2iv y12k y2j9 y1mu y2jb y2j4 y10z))) (leaf5 .parAll y12k y196 y2hk y2iv yzz y10z y1mu y2if y2j4 y111))))

theorem ct011xyyxrProof : Seen false ((rootSlice false true true .xyyx).upper) := by
  refine ⟨ct011xyyxr, ?_⟩
  decide +kernel

end Affine013.Cert
