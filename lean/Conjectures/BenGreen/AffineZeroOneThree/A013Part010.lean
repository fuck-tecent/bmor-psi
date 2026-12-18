import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000xyxyrlrl : Tree :=
  (.bis 0 2 (.bis 1 3 (leaf5 .parAll y9 y2y ysf y8 y8n yls ylp ysi ylr yn7) (leaf5 .parAll y9 y8 ysf yhi y8n yls ylr ysi ylt yn7)) (.bis 1 3 (leaf5 .parAll ysf y2y yse y8 y8n ysi ylp ysh ylr yn7) (leaf5 .parAll ysf y8 yse yhi y8n ysi ylr ysh ylt yn7)))

theorem ct000xyxyrlrlProof : Seen false (((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 4 1) := by
  refine ⟨ct000xyxyrlrl, ?_⟩
  decide +kernel

private def ct000xyxyrlrrl : Tree :=
  (.bis 0 4 (.bis 0 2 (leaf5 .parAll y9 y9t ysf yhi ya4 yls ysk ysi ylt ysl) (.half (leaf5 .recOnly ysm y92 ysn y8z yad yso ypi ysp yr3 yow) (.bis 2 3 (.bis 1 2 (leaf5 .parAll ysq ysr yss yst ysu ysi ysk ysv ysw ysl) (leaf5 .recOnly yso ysx ysp yso yow ysy ysz yt0 ysy ypo)) (leaf5 .parAll ysq ysr yst yt1 ysu ysi ysk ysw ylt ysl)))) (.bis 3 4 (.half (leaf5 .recOnly yad y92 ysn y8z yad yow ypi ysp yr3 yow) (.bis 2 3 (.bis 1 2 (leaf5 .parAll ysu ysr yss yst yoa ysl ysk ysv ysw yn5) (leaf5 .recOnly yow ysx ysp yso yow ypo ysz yt0 ysy ypo)) (leaf5 .parAll ysu ysr yst yt1 yoa ysl ysk ysw ylt yn5))) (.half (leaf5 .recOnly yad y92 ysn yad yov yow ypi ysp yow yoz) (.bis 2 4 (.bis 1 2 (leaf5 .parAll ysu ysr yss yoa yt2 ysl ysk ysv yn5 yt3) (leaf5 .recOnly yow ysx ysp yow yt4 ypo ysz yt0 ypo yt5)) (leaf5 .parAll ysu ysr yt2 yoa yoe ysl ysk yt3 yn5 yne)))))

theorem ct000xyxyrlrrlProof : Seen false ((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 1 0) := by
  refine ⟨ct000xyxyrlrrl, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrlll : Tree :=
  (.bis 0 4 (.bis 0 2 (leaf5 .lin yt6 yt7 yt8 y8v yt9 yta ytb ytc ytd yte) (leaf5 .lin yt8 yt7 yrj y8v yt9 ytc ytb ytf ytd yte)) (.bis 3 4 (leaf5 .lin yt9 yt7 yrj y8v ytg yte ytb ytf ytd yth) (.bis 2 4 (leaf5 .lin yt9 yt7 yrj ytg yrk yte ytb ytf yth yti) (leaf5 .parAll ytj ytk yr7 ytl ynd ytm ytn yt2 yto yoe))))

theorem ct000xyxyrlrrrlllProof : Seen false (((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 1 0).lower) := by
  refine ⟨ct000xyxyrlrrrlll, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrllr : Tree :=
  (.bis 0 1 (.bis 2 4 (leaf5 .parAll ysr ytp ytq ytr yt2 ysk yts ysh ytt yt3) (leaf5 .parAll ysr ytp yt2 ytr yoe ysk yts yt3 ytt yne)) (.bis 1 3 (.bis 0 1 (.bis 2 4 (leaf5 .parAll ytp ytu ytq ytv yt2 yts ytw ysh ytx yt3) (leaf5 .parAll ytp ytu yt2 ytv yoe yts ytw yt3 ytx yne)) (.bis 1 3 (.bis 2 4 (leaf5 .parAll ytu ytn ytq yty yt2 ytw ytz ysh yu0 yt3) (leaf5 .parAll ytu ytn yt2 yty yoe ytw ytz yt3 yu0 yne)) (.bis 3 4 (.bis 2 4 (leaf5 .parAll ytu yty ytq ytv yu1 ytw yu0 ysh ytx yu2) (leaf5 .rawAll yu3 yu4 yu5 yu6 yu7 yu8 yu9 yua yub yuc)) (.bis 2 4 (.half (.bis 2 3 (leaf5 .parAll ytu yty ytq yu1 yt2 yud yue yuf yug yuh) (leaf5 .rawAll yu3 yu4 yu5 yu7 yui yuj yuk yul yum yun)) (leaf5 .parAll yud yue yuf yuo yuh ytw yu0 ysh yup yt3)) (leaf5 .parAll ytu yty yt2 yuq yoe ytw yu0 yt3 yup yne))))) (.bis 3 4 (leaf5 .parAll ytp ytv ytq ytr yto yts ytx ysh ytt yur) (.bis 2 4 (leaf5 .parAll ytp ytv ytq yto yt2 yts ytx ysh yur yt3) (leaf5 .parAll ytp ytv yt2 yto yoe yts ytx yt3 yur yne)))))

theorem ct000xyxyrlrrrllrProof : Seen false (((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 1 0).upper) := by
  refine ⟨ct000xyxyrlrrrllr, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrlrl : Tree :=
  (.bis 1 3 (.bis 0 1 (.bis 0 1 (.bis 2 4 (leaf5 .lin yt7 yus yrj yut yrk ytb yuu ytf yuv yti) (leaf5 .parAll ytk yuw yr7 yux ynd ytn yuy yt2 yuz yoe)) (.bis 1 3 (leaf5 .lin yus yv0 yrj yv1 yai yuu yv2 ytf yv3 yo9) (.bis 3 4 (leaf5 .lin yus yv1 yrj yut yv4 yuu yv3 ytf yuv yv5) (leaf5 .lin yus yv1 yrj yv4 yai yuu yv3 ytf yv5 yo9)))) (.bis 1 3 (leaf5 .lin yv0 y9k yrj yv6 yai yv2 yo4 ytf yv7 yo9) (.bis 0 3 (leaf5 .lin yv0 yv6 yrj yv1 yai yv2 yv7 ytf yv3 yo9) (.bis 1 3 (leaf5 .lin yv1 yv6 yrj yv8 yai yv3 yv7 ytf yv9 yo9) (.bis 3 4 (leaf5 .lin yv1 yv8 yrj yut yv4 yv3 yv9 ytf yuv yv5) (leaf5 .lin yv1 yv8 yrj yv4 yai yv3 yv9 ytf yv5 yo9)))))) (.bis 3 4 (leaf5 .lin yt7 yut yrj y8v ytg ytb yuv ytf ytd yth) (.bis 2 4 (leaf5 .lin yt7 yut yrj ytg yrk ytb yuv ytf yth yti) (leaf5 .parAll ytk yux yr7 ytl ynd ytn yuz yt2 yto yoe))))

theorem ct000xyxyrlrrrlrlProof : Seen false (((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).lower) := by
  refine ⟨ct000xyxyrlrrrlrl, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrlrrl : Tree :=
  (.bis 2 4 (leaf5 .parAll ytn yna ytq yuz yt2 ytz yn7 ysh yva yt3) (leaf5 .parAll ytn yna yt2 yuz yoe ytz yn7 yt3 yva yne))

theorem ct000xyxyrlrrrlrrlProof : Seen false ((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 3 1) := by
  refine ⟨ct000xyxyrlrrrlrrl, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrlrrrl : Tree :=
  (.bis 0 3 (.bis 2 4 (leaf5 .parAll ytn yuz ytq yty yt2 ytz yva ysh yu0 yt3) (leaf5 .parAll ytn yuz yt2 yty yoe ytz yva yt3 yu0 yne)) (.bis 1 3 (.bis 2 4 (leaf5 .parAll yty yuz ytq yvb yt2 yu0 yva ysh yvc yt3) (leaf5 .parAll yty yuz yt2 yvb yoe yu0 yva yt3 yvc yne)) (.bis 3 4 (.bis 2 4 (leaf5 .parAll yty yvb ytq ytv yu1 yu0 yvc ysh ytx yu2) (leaf5 .rawAll yu4 yvd yu5 yu6 yu7 yu9 yve yua yub yuc)) (.bis 2 4 (.half (.bis 2 3 (leaf5 .parAll yty yvb ytq yu1 yt2 yue yvf yuf yug yuh) (leaf5 .rawAll yu4 yvd yu5 yu7 yui yuk yvg yul yum yun)) (leaf5 .parAll yue yvf yuf yuo yuh yu0 yvc ysh yup yt3)) (leaf5 .parAll yty yvb yt2 yuq yoe yu0 yvc yt3 yup yne)))))

theorem ct000xyxyrlrrrlrrrlProof : Seen false (((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 3 0) := by
  refine ⟨ct000xyxyrlrrrlrrrl, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrlrrrrll : Tree :=
  (.bis 0 4 (.bis 2 4 (leaf5 .parAll ytv yvb ytq yvh yu1 ytx yvc ysh yvi yu2) (leaf5 .rawAll yu6 yvd yu5 yvj yu7 yub yve yua yvk yuc)) (.bis 3 4 (.half (.bis 1 2 (leaf5 .parAll yuq yvb yvl yvh yvm yuo yvf yvn yvo yvp) (.bis 2 3 (leaf5 .recOnly yqa yvq ysp yvr yqa yvs yvt yvu yvv yvs) (leaf5 .parAll yuq yvl yvw yvh yvm yuo yvn yvx yvo yvp))) (leaf5 .parAll yuo yvf yuf yvo yvp yup yvc ysh yvi yvy)) (.half (.bis 2 4 (.bis 1 2 (leaf5 .parAll yuq yvb yvl yvm yt2 yuo yvf yvn yvp yuh) (leaf5 .recOnly yqa yvq ysp yqa yt4 yvs yvt yvu yvs yvz)) (leaf5 .parAll yuq yvb yt2 yvm yoe yuo yvf yuh yvp yw0)) (.bis 2 4 (leaf5 .parAll yuo yvf yuf yvp yuh yup yvc ysh yvy yt3) (leaf5 .parAll yuo yvf yuh yvp yw0 yup yvc yt3 yvy yne)))))

theorem ct000xyxyrlrrrlrrrrllProof : Seen false (((((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 0 3).sub 3 1).sub 1 0) := by
  refine ⟨ct000xyxyrlrrrlrrrrll, ?_⟩
  decide +kernel

end Affine013.Cert
