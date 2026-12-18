import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000yxxyllr : Tree :=
  (.bis 0 4 (.bis 0 2 (leaf5 .rawAll y54 yxg ywk y56 y57 y58 yxi ysa y5b y5c) (.bis 1 3 (.bis 1 4 (leaf5 .lin yrd yxk yrf yxn yxo yrh yxm yrj yxp yxq) (.half (.bis 2 4 (leaf5 .lin yrd yxo yrf yxn yxr yxs yxt yxu yxv yxw) (leaf5 .lin yrd yxo yxr yxn y42 yxs yxt yxw yxv y43)) (.bis 2 4 (leaf5 .lin yxs yxt yxu yxv yxw yrh yxq yrj yxp yxx) (leaf5 .lin yxs yxt yxw yxv y43 yrh yxq yxx yxp y5i)))) (.bis 2 4 (leaf5 .lin yrd yxn yrf y5d yxr yrh yxp yrj y5h yxx) (leaf5 .lin yrd yxn yxr y5d y42 yrh yxp yxx y5h y5i)))) (.bis 0 4 (.bis 0 1 (.bis 0 4 (.half (.bis 0 2 (leaf5 .lin y42 yxo yxr y5d y9v y43 yxt yxw y8u y9z) (leaf5 .lin yxr yxo yrf y5d y9v yxw yxt yxu y8u y9z)) (leaf5 .recOnly y8w yxy yxz y8w y9p y8z yy0 ysn y8z y9q)) (leaf5 .lin y9v yxo yrf y5d y9y yy1 yxq yrj y5h yaf)) (leaf5 .lin yxo yxk yrf y5d y9y yxq yxm yrj y5h yaf)) (.bis 3 4 (leaf5 .lin y9y yxk yrf y5d ya7 yaf yxm yrj y5h yah) (leaf5 .lin y9y yxk yrf ya7 yae yaf yxm yrj yah yai))))

theorem ct000yxxyllrProof : Seen false ((((rootSlice false false false .yxxy).lower).sub 3 0).sub 1 4) := by
  refine ⟨ct000yxxyllr, ?_⟩
  decide +kernel

private def ct000yxxylr : Tree :=
  (.bis 0 3 (.bis 0 4 (leaf5 .lin y5d yxj yrf yle ya7 y5h yxl yrj ylf yah) (.bis 1 4 (leaf5 .lin ya7 yxj yrf yle yxk yah yxl yrj ylf yxm) (leaf5 .lin ya7 yxk yrf yle yae yah yxm yrj ylf yai))) (.bis 1 3 (.bis 1 4 (leaf5 .lin yle yxj yrf yy2 yxk ylf yxl yrj yy2 yxm) (leaf5 .lin yle yxk yrf yy2 yae ylf yxm yrj yy2 yai)) (leaf5 .lin yle yy2 yrf ylg yae ylf yy2 yrj ylg yai)))

theorem ct000yxxylrProof : Seen false (((rootSlice false false false .yxxy).lower).sub 0 3) := by
  refine ⟨ct000yxxylr, ?_⟩
  decide +kernel

private def ct000yxxyrl : Tree :=
  (.bis 0 4 (.bis 2 4 (.bis 0 2 (leaf5 .rawAll y58 yxh ysa y5b ysb ylj yy3 ysc ylm ysd) (leaf5 .rawAll ysa yxh yy4 y5b ysb ysc yy3 yy5 ylm ysd)) (leaf5 .rawAll y58 yxh ysb y5b y5c ylj yy3 ysd ylm yln)) (.bis 1 2 (.bis 0 4 (.bis 2 4 (leaf5 .rawAll y5c yxh yy6 y5b yy7 yln yy3 yy8 ylm yy9) (leaf5 .parAll y9 yya yyb yhi ya4 yls yyc yyd ylt ysl)) (.bis 3 4 (.bis 0 2 (leaf5 .parAll ya4 yya yyb yhi yac ysl yyc yyd ylt yn5) (leaf5 .parAll yyb yya yye yhi yac yyd yyc yyf ylt yn5)) (.bis 1 4 (.half (leaf5 .lin yaf yxl yyg yah yxm yyh yyi yyj yo3 yyk) (leaf5 .parAll ysu yyl yym yoa yyn ysl yyc yyf yn5 yyo)) (leaf5 .recOnly yad yyp yyq yad yov ypo yyr yys ypo ypr)))) (.bis 0 4 (.bis 0 2 (leaf5 .recOnly y8z yyq ysm y8z yad yyt yys ysy yyt ypo) (.bis 2 3 (leaf5 .recOnly ysm yyq ysn ysm yad ysy yys yt0 ysy ypo) (leaf5 .recOnly ysm yyq ysm y8z yad ysy yys ysy yyt ypo))) (.bis 3 4 (.bis 2 3 (leaf5 .recOnly yad yyq ysn ysm yad ypo yys yt0 ysy ypo) (leaf5 .recOnly yad yyq ysm y8z yad ypo yys ysy yyt ypo)) (leaf5 .recOnly yad yyq ysn yad yov ypo yys yt0 ypo ypr)))))

theorem ct000yxxyrlProof : Seen false (((rootSlice false false false .yxxy).upper).sub 3 0) := by
  refine ⟨ct000yxxyrl, ?_⟩
  decide +kernel

private def ct000yxxyrr : Tree :=
  (.bis 1 2 (.bis 0 3 (.bis 0 4 (leaf5 .parAll yhi yya yye ypf yac ylt yyc yyf yph yn5) (.bis 1 4 (leaf5 .parAll yac yya yye ypf yyu yn5 yyc yyf yph yyo) (leaf5 .recOnly yad yyp yyq yad yov ypo yyr yys ypo ypr))) (.bis 1 3 (.bis 1 4 (leaf5 .rawAll yyv yxh yy6 yyw yxi yyx yy3 yy8 yyy yyz) (leaf5 .recOnly yad yyp yyq yyp yov ypo yyr yys yyr ypr)) (leaf5 .recOnly yad yyp yyq yov yov ypo yyr yys ypr ypr))) (.bis 0 3 (.bis 0 4 (leaf5 .parAll yhi yye yse ypf yac ylt yyf ysh yph yn5) (leaf5 .recOnly yad yyq ysn yad yov ypo yys yt0 ypo ypr)) (leaf5 .recOnly yad yyq ysn yov yov ypo yys yt0 ypr ypr)))

theorem ct000yxxyrrProof : Seen false (((rootSlice false false false .yxxy).upper).sub 0 3) := by
  refine ⟨ct000yxxyrr, ?_⟩
  decide +kernel

private def ct001xxyyll : Tree :=
  (.bis 0 2 (.bis 0 4 (.bis 0 1 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (leaf5 .split ya yb yc ye yzo yf yg yh yj yzp)) (.bis 3 4 (leaf5 .split yzo yb yc ye yzq yzp yg yh yj yzr) (.bis 1 2 (.bis 0 1 (leaf5 .parAll yzs yzt yk yzu yzv yzw yzx y1l yzy yzz) (leaf5 .parAll yzt y5l yk yzu yzv yzx y2y y1l yzy yzz)) (leaf5 .parAll yzs yk y2 yzu yzv yzw y1l y7 yzy yzz)))) (.bis 3 4 (.bis 2 3 (.bis 0 2 (.bis 1 2 (leaf5 .split yc yb y100 y101 yzq yh yg y102 y103 yzr) (leaf5 .parAll y2 y104 yl y47 yzu y7 y105 y1m y1o yzy)) (leaf5 .half yv y15 y5r y13 y106 y1q y1v y1s y1u y107)) (leaf5 .split yc yb y101 ye yzq yh yg y103 yj yzr)) (.bis 0 2 (.bis 0 1 (leaf5 .parAll y2 yk yl yzu yzv y7 y1l y1m yzy yzz) (leaf5 .parAll yk y5l yl yzu yzv y1l y2y y1m yzy yzz)) (leaf5 .half yv y15 y5r y106 y108 y1q y1v y1s y107 y109))))

theorem ct001xxyyllProof : Seen false (((rootSlice false false true .xxyy).lower).sub 3 0) := by
  refine ⟨ct001xxyyll, ?_⟩
  decide +kernel

private def ct001xxyylr : Tree :=
  (.bis 3 4 (.bis 2 3 (.bis 0 2 (leaf5 .parAll y4 y5l y47 y5n y10a y9 y2y y1o y5q y10b) (.bis 1 2 (leaf5 .parAll y47 y5l y10c y5n y10a y1o y2y y10d y5q y10b) (leaf5 .parAll y47 y10c y6z y5n y10a y1o y10d y5y y5q y10b))) (.bis 1 3 (leaf5 .parAll y4 y5l y5n y8m y10a y9 y2y y5q y8n y10b) (.bis 0 3 (leaf5 .parAll y4 y8m y5n yry y10a y9 y8n y5q ya4 y10b) (leaf5 .lin y9y y9f y9w yae y9w yaf y9k yag yai yag)))) (.bis 0 4 (.bis 0 2 (leaf5 .parAll y4 y5l y47 y10a yzu y9 y2y y1o y10b yzy) (.bis 1 2 (leaf5 .parAll y47 y5l y10c y10a yzu y1o y2y y10d y10b yzy) (leaf5 .parAll y47 y10c y6z y10a yzu y1o y10d y5y y10b yzy))) (.bis 1 2 (leaf5 .parAll yzu y5l y10c y10a yzv yzy y2y y10d y10b yzz) (leaf5 .parAll yzu y10c y6z y10a yzv yzy y10d y5y y10b yzz))))

theorem ct001xxyylrProof : Seen false (((rootSlice false false true .xxyy).lower).sub 0 3) := by
  refine ⟨ct001xxyylr, ?_⟩
  decide +kernel

private def ct001xxyyrll : Tree :=
  (.bis 0 4 (.bis 0 1 (leaf5 .rawAll y58 ylh yli y5c y10e ylj ylk yll yln y10f) (leaf5 .parAll y6 y2y y7 y9 yzw ylo ylp ylq yls y10g)) (.bis 2 4 (leaf5 .parAll yzw y2y y7 y9 y10h y10g ylp ylq yls y10i) (.bis 3 4 (leaf5 .parAll yzw y2y y10h y9 yzy y10g ylp y10i yls y10j) (.bis 1 4 (leaf5 .parAll yzw y2y y10h yzy y10k y10g ylp y10i y10j y10l) (.half (leaf5 .split yzp y10m y10n yzr y10o y10p y10q y10r y10s y10t) (.bis 0 4 (leaf5 .parAll y10u y10v y10w y10x y10y y10g y10l y10i y10j y10z) (leaf5 .parAll y10y y10v y10w y10x y110 y10z y10l y10i y10j y111)))))))

theorem ct001xxyyrllProof : Seen false ((((rootSlice false false true .xxyy).upper).sub 3 0).sub 2 0) := by
  refine ⟨ct001xxyyrll, ?_⟩
  decide +kernel

private def ct001xxyyrlrllll : Tree :=
  (.half (.bis 1 2 (leaf5 .parAll y7 ylu ylv y1o y10h ylw ylx yly ym0 y10w) (.bis 0 2 (leaf5 .parAll y7 ylv y1m y1o y10h ylw yly ym1 ym0 y10w) (leaf5 .parAll y1m ylv y5y y1o y10h ym1 yly ym2 ym0 y10w))) (.bis 0 1 (.bis 0 1 (.bis 0 2 (leaf5 .parAll ylw ym7 ym1 ym0 y10w ylq ym8 ym9 yma y10i) (.bis 1 2 (leaf5 .parAll ym1 ym7 ymb ym0 y10w ym9 ym8 ymc yma y10i) (leaf5 .parAll ym1 ymb ym2 ym0 y10w ym9 ymc ymd yma y10i))) (.bis 0 2 (leaf5 .parAll ym7 ymf ymb ym0 y10w ym8 ymg ymc yma y10i) (.bis 1 2 (leaf5 .parAll ymb ymf ymh ym0 y10w ymc ymg ymi yma y10i) (leaf5 .parAll ymb ymh ym2 ym0 y10w ymc ymi ymd yma y10i)))) (.bis 0 2 (leaf5 .parAll ymf ylx ymh ym0 y10w ymg ymj ymi yma y10i) (.bis 1 2 (leaf5 .parAll ymh ylx yly ym0 y10w ymi ymj ymk yma y10i) (leaf5 .parAll ymh yly ym2 ym0 y10w ymi ymk ymd yma y10i)))))

theorem ct001xxyyrlrllllProof : Seen false ((((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 1 0).sub 3 2).sub 1 0) := by
  refine ⟨ct001xxyyrlrllll, ?_⟩
  decide +kernel

end Affine013.Cert
