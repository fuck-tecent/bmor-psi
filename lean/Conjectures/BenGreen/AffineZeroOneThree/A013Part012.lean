import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000xyyxl : Tree :=
  (.bis 2 4 (.bis 1 2 (.bis 0 1 (.bis 0 2 (leaf5 .parAll y0 y1 yr4 ywg yr5 y5 y6 yr6 ywh yr7) (leaf5 .parAll yr4 y1 yr8 ywg yr5 yr6 y6 yr9 ywh yr7)) (leaf5 .parAll y1 y5l yr8 ywg yr5 y6 y2y yr9 ywh yr7)) (.bis 0 2 (.bis 0 1 (leaf5 .parAll y0 yr4 yrb ywg yr5 y5 yr6 yrc ywh yr7) (leaf5 .rawAll ywi ywj ywk ywl ywm ywn ywo ysa ywp ywq)) (leaf5 .lin yrd yre yrf ywr yrg yrh yri yrj yws yrk))) (.bis 1 4 (.bis 0 1 (leaf5 .parAll y0 y1 yr5 ywg y8m y5 y6 yr7 ywh y8n) (leaf5 .parAll y1 y5l yr5 ywg y8m y6 y2y yr7 ywh y8n)) (.bis 0 4 (.bis 2 4 (leaf5 .parAll y0 y8m yr5 ywg yrm y5 y8n yr7 ywh yrn) (leaf5 .rawAll y54 ywt ywu ywl y57 y58 ywv yww ywp y5c)) (.bis 2 4 (.bis 0 2 (leaf5 .parAll y4 y8m yrm ywg yro y9 y8n yrn ywh yrx) (leaf5 .lin yrr y9f yrg ywr yrs ywx y9k yrk yws ywy)) (.bis 0 4 (leaf5 .parAll y4 y8m yro ywg yry y9 y8n yrx ywh ya4) (leaf5 .lin y9y y9f yrs ywr yae yaf y9k ywy yws yai))))))

theorem ct000xyyxlProof : Seen false ((rootSlice false false false .xyyx).lower) := by
  refine ⟨ct000xyyxl, ?_⟩
  decide +kernel

private def ct000xyyxrl : Tree :=
  (.bis 0 1 (.bis 2 4 (.bis 0 2 (leaf5 .rawAll y58 ylh ysa ywp ysb ylj ylk ysc ywz ysd) (leaf5 .parAll yrc y6 yse ywh ysf ysg ylo ysh yx0 ysi)) (leaf5 .rawAll y58 ylh ysb ywp y5c ylj ylk ysd ywz yln)) (.bis 2 4 (leaf5 .parAll y6 y2y yse ywh ysf ylo ylp ysh yx0 ysi) (leaf5 .parAll y6 y2y ysf ywh y9 ylo ylp ysi yx0 yls)))

theorem ct000xyyxrlProof : Seen false (((rootSlice false false false .xyyx).upper).sub 4 0) := by
  refine ⟨ct000xyyxrl, ?_⟩
  decide +kernel

private def ct000xyyxrrl : Tree :=
  (.bis 0 2 (leaf5 .parAll y9 y2y ysf ywh y8n yls ylp ysi yx0 yn7) (leaf5 .parAll ysf y2y yse ywh y8n ysi ylp ysh yx0 yn7))

theorem ct000xyyxrrlProof : Seen false ((((rootSlice false false false .xyyx).upper).sub 0 4).sub 4 1) := by
  refine ⟨ct000xyyxrrl, ?_⟩
  decide +kernel

private def ct000xyyxrrrl : Tree :=
  (.bis 0 4 (.bis 0 2 (leaf5 .parAll y9 y9t ysf ywh ya4 yls ysk ysi yx0 ysl) (.bis 1 2 (leaf5 .parAll ysf y9t yx1 ywh ya4 ysi ysk ysv yx0 ysl) (leaf5 .recOnly ysm yx2 ysn ysn yad ysy ysz yt0 yt0 ypo))) (.bis 1 4 (.bis 1 2 (leaf5 .parAll ya4 y9t yx1 ywh ytj ysl ysk ysv yx0 yx3) (leaf5 .recOnly yad yx2 ysn ysn ypv ypo ysz yt0 yt0 ypp)) (leaf5 .recOnly yad ypv ysn ysn yov ypo ypp yt0 yt0 ypr)))

theorem ct000xyyxrrrlProof : Seen false (((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 1 0) := by
  refine ⟨ct000xyyxrrrl, ?_⟩
  decide +kernel

private def ct000xyyxrrrrll : Tree :=
  (.bis 0 4 (.half (.bis 0 2 (leaf5 .lin yt6 yx4 yt8 yws yt9 yta yx5 ytc yx6 yte) (leaf5 .lin yt8 yx4 yrj yws yt9 ytc yx5 ytf yx6 yte)) (.bis 0 2 (leaf5 .parAll ysr ytp yss yx7 ytm ysk yts ysv yx0 yx3) (.bis 1 2 (leaf5 .parAll yss ytp yx8 yx7 ytm ysv yts yx9 yx0 yx3) (leaf5 .recOnly ysx yvr ysp ysp ypn ysz yxa yt0 yt0 ypp)))) (.half (.bis 2 4 (leaf5 .lin yt9 yx4 yrj yws yrk yte yx5 ytf yx6 yti) (leaf5 .parAll ytj yxb yr7 ywh ynd ytm ytp yt2 yx7 yoe)) (.bis 2 4 (.bis 1 2 (leaf5 .parAll ytm ytp yx8 yx7 yt2 yx3 yts yx9 yx0 yt3) (leaf5 .recOnly ypn yvr ysp ysp yt4 ypp yxa yt0 yt0 yt5)) (leaf5 .parAll ytm ytp yt2 yx7 yoe yx3 yts yt3 yx0 yne))))

theorem ct000xyyxrrrrllProof : Seen false (((((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 0 1).sub 1 0).sub 1 0) := by
  refine ⟨ct000xyyxrrrrll, ?_⟩
  decide +kernel

private def ct000xyyxrrrrlr : Tree :=
  (.bis 0 1 (.half (.bis 2 4 (leaf5 .lin yx4 yxc yrj yws yrk yx5 yxd ytf yx6 yti) (leaf5 .parAll yxb yxe yr7 ywh ynd ytp ytu yt2 yx7 yoe)) (.bis 2 4 (leaf5 .parAll ytp ytu ytq yx7 yt2 yts ytw ysh yx0 yt3) (leaf5 .parAll ytp ytu yt2 yx7 yoe yts ytw yt3 yx0 yne))) (.half (.bis 2 4 (leaf5 .lin yxc yt7 yrj yws yrk yxd ytb ytf yx6 yti) (leaf5 .parAll yxe ytk yr7 ywh ynd ytu ytn yt2 yx7 yoe)) (.bis 2 4 (leaf5 .parAll ytu ytn ytq yx7 yt2 ytw ytz ysh yx0 yt3) (leaf5 .parAll ytu ytn yt2 yx7 yoe ytw ytz yt3 yx0 yne))))

theorem ct000xyyxrrrrlrProof : Seen false (((((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 0 1).sub 1 0).sub 0 1) := by
  refine ⟨ct000xyyxrrrrlr, ?_⟩
  decide +kernel

private def ct000xyyxrrrrr : Tree :=
  (.bis 2 4 (leaf5 .parAll ytk y8n yse ywh yr7 ytz yn7 ysh yx0 yt3) (leaf5 .parAll ytk y8n yr7 ywh ynd ytz yn7 yt3 yx0 yne))

theorem ct000xyyxrrrrrProof : Seen false ((((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 0 1).sub 0 1) := by
  refine ⟨ct000xyyxrrrrr, ?_⟩
  decide +kernel

private def ct000yxxylll : Tree :=
  (.bis 0 2 (leaf5 .rawAll y54 yxf ywk y56 yxg y58 yxh ysa y5b yxi) (leaf5 .lin yrd yxj yrf y5d yxk yrh yxl yrj y5h yxm))

theorem ct000yxxylllProof : Seen false ((((rootSlice false false false .yxxy).lower).sub 3 0).sub 4 1) := by
  refine ⟨ct000yxxylll, ?_⟩
  decide +kernel

end Affine013.Cert
