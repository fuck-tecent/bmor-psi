import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct010yyxxrrlrrrlr : Tree :=
  (.bis 1 4 (leaf5 .rawAll y14x y275 y2f1 y2gp y277 yln y276 y2e8 y2gq y278) (leaf5 .parAll yn2 y274 y2eg y2fp yoe yls y279 y2eh y2gr yne))

theorem ct010yyxxrrlrrrlrProof : Seen false (((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).upper) := by
  refine ⟨ct010yyxxrrlrrrlr, ?_⟩
  decide +kernel

private def ct010yyxxrrlrrrr : Tree :=
  (.half (.bis 1 4 (leaf5 .lin y5i y255 y2f2 y25h y26y y1ux y26x y2f3 y28h y273) (.bis 2 4 (leaf5 .lin y5i y26y y2f2 y25h y2f4 y1ux y273 y2f3 y28h y2f5) (.bis 3 4 (leaf5 .lin y5i y26y y2f4 y25h y28i y1ux y273 y2f5 y28h y28j) (leaf5 .parAll y9 y271 y2f6 y28k ynd yn2 y274 y2f7 y28l yoe)))) (.bis 1 4 (leaf5 .rawAll y14x y275 y2gp y293 y277 yln y276 y2gq y294 y278) (leaf5 .parAll yn2 y274 y2fp y295 yoe yls y279 y2gr y296 yne)))

theorem ct010yyxxrrlrrrrProof : Seen false ((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 2 3) := by
  refine ⟨ct010yyxxrrlrrrr, ?_⟩
  decide +kernel

private def ct010yyxxrrr : Tree :=
  (.bis 2 4 (leaf5 .rawAll y5c y2da yzi y1sq yzj yln y294 yzk y1sz yzl) (.bis 1 4 (leaf5 .rawAll y5c y2da yzj y1sq y2dd yln y294 yzl y1sz y2de) (leaf5 .parAll y9 y28k y15i y1ss ynd yls y2dh y15j y1t0 yne)))

theorem ct010yyxxrrrProof : Seen false ((((rootSlice false true false .yyxx).upper).sub 0 4).sub 1 3) := by
  refine ⟨ct010yyxxrrr, ?_⟩
  decide +kernel

private def ct011xxyylll : Tree :=
  (.bis 0 4 (.bis 0 1 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (.bis 1 2 (.bis 1 4 (leaf5 .parAll y1oh y193 y18i y4 y2gs y189 y196 y192 y9 y2gt) (leaf5 .rawAll y54 y2gu y54 y57 y11w y58 y2gv y2gw y5c y10e)) (leaf5 .rawAll y54 y54 y2i y57 y11w y58 y2gw yli y5c y10e))) (.bis 3 4 (.bis 1 2 (.bis 0 1 (leaf5 .rawAll y11w y2gu y54 y57 y137 y10e y2gv y2gw y5c y139) (leaf5 .parAll y2gs y193 y18i y4 yzu y2gt y196 y192 y9 yzy)) (leaf5 .rawAll y11w y54 y2i y57 y137 y10e y2gw yli y5c y139)) (.bis 1 2 (.bis 0 1 (leaf5 .parAll yzs y2gs y18i yzu yzv yzw y2gt y192 yzy yzz) (leaf5 .parAll y2gs y193 y18i yzu yzv y2gt y196 y192 yzy yzz)) (leaf5 .parAll yzs y18i y2 yzu yzv yzw y192 y7 yzy yzz))))

theorem ct011xxyylllProof : Seen false ((((rootSlice false true true .xxyy).lower).sub 3 0).sub 2 0) := by
  refine ⟨ct011xxyylll, ?_⟩
  decide +kernel

private def ct011xxyyllr : Tree :=
  (.bis 2 3 (.bis 0 2 (.bis 0 1 (leaf5 .parAll y2 y18i yl y47 yzv y7 y192 y1m y1o yzz) (leaf5 .parAll y18i y193 yl y47 yzv y192 y196 y1m y1o yzz)) (leaf5 .half yv y18a y5r y13 y108 y1q y18d y1s y1u y109)) (.bis 3 4 (.bis 0 1 (leaf5 .rawAll y2i y54 y2k y57 y137 yli y2gw y2gx y5c y139) (leaf5 .parAll y18i y193 y47 y4 yzu y192 y196 y1o y9 yzy)) (.bis 0 1 (leaf5 .parAll y2 y18i y47 yzu yzv y7 y192 y1o yzy yzz) (leaf5 .parAll y18i y193 y47 yzu yzv y192 y196 y1o yzy yzz))))

theorem ct011xxyyllrProof : Seen false ((((rootSlice false true true .xxyy).lower).sub 3 0).sub 0 2) := by
  refine ⟨ct011xxyyllr, ?_⟩
  decide +kernel

private def ct011xxyylr : Tree :=
  (.bis 3 4 (.bis 2 3 (.bis 0 2 (leaf5 .parAll y4 y193 y47 y5n y10a y9 y196 y1o y5q y10b) (.bis 1 2 (leaf5 .parAll y47 y193 y2gy y5n y10a y1o y196 y2gz y5q y10b) (leaf5 .parAll y47 y2gy y6z y5n y10a y1o y2gz y5y y5q y10b))) (.bis 1 3 (leaf5 .parAll y4 y193 y5n y1do y10a y9 y196 y5q y1dq y10b) (.bis 0 3 (leaf5 .parAll y4 y1do y5n yry y10a y9 y1dq y5q ya4 y10b) (leaf5 .lin y9y y1e8 y9w yae y9w yaf y1ed yag yai yag)))) (.bis 1 3 (.bis 0 4 (.bis 0 2 (leaf5 .parAll y4 y193 y47 y2h0 yzu y9 y196 y1o y2h1 yzy) (.half (leaf5 .half y13 y18a y5r y2h2 y106 y14 y195 y1p y2h3 y2h4) (leaf5 .parAll y1k y194 y5x y2h5 y13j y1o y196 y5y y2h1 yzy))) (leaf5 .half y106 y18a y5r y2h2 y108 y107 y18d y1s y2h6 y109)) (.bis 0 4 (.bis 0 2 (leaf5 .parAll y4 y2h0 y47 y10a yzu y9 y2h1 y1o y10b yzy) (leaf5 .parAll y47 y2h0 y6z y10a yzu y1o y2h1 y5y y10b yzy)) (leaf5 .parAll yzu y2h0 y6z y10a yzv yzy y2h1 y5y y10b yzz))))

theorem ct011xxyylrProof : Seen false (((rootSlice false true true .xxyy).lower).sub 0 3) := by
  refine ⟨ct011xxyylr, ?_⟩
  decide +kernel

private def ct011xxyyrll : Tree :=
  (.bis 0 4 (.bis 0 1 (leaf5 .rawAll y58 y58 yli y5c y10e ylj y1ms yll yln y10f) (leaf5 .parAll y189 y196 y7 y9 yzw y1mt y1mu ylq yls y10g)) (.bis 2 4 (leaf5 .parAll yzw y196 y7 y9 y10h y10g y1mu ylq yls y10i) (.bis 3 4 (leaf5 .parAll yzw y196 y10h y9 yzy y10g y1mu y10i yls y10j) (.bis 1 4 (.half (leaf5 .parAll yzw y196 y10h yzy y2h7 y10u y1n3 y10w y10x y2h8) (leaf5 .parAll y10u y1n3 y10w y10x y2h8 y10g y1mu y10i y10j y2h9)) (.half (.bis 0 4 (leaf5 .parAll yzw y2h7 y10h yzy y12k y10u y2h8 y10w y10x y10y) (leaf5 .parAll y12k y2h7 y10h yzy yzz y10y y2h8 y10w y10x y110)) (.bis 0 4 (leaf5 .parAll y10u y2h8 y10w y10x y10y y10g y2h9 y10i y10j y10z) (leaf5 .parAll y10y y2h8 y10w y10x y110 y10z y2h9 y10i y10j y111)))))))

theorem ct011xxyyrllProof : Seen false ((((rootSlice false true true .xxyy).upper).sub 3 0).sub 2 0) := by
  refine ⟨ct011xxyyrll, ?_⟩
  decide +kernel

private def ct011xxyyrlr : Tree :=
  (.bis 0 4 (.bis 2 3 (.bis 0 2 (leaf5 .parAll y7 y196 y1m y1o y10h ylq y1mu ym9 yma y10i) (leaf5 .half y1q y18d y1s y1u y2ha y1mv y1mw ynn y1mx y2hb)) (leaf5 .parAll y7 y196 y1o y9 y10h ylq y1mu yma yls y10i)) (.bis 3 4 (.bis 2 3 (leaf5 .half y2ha y18d y1s y1u y107 y2hb y1mw ynn y1mx y2hc) (leaf5 .parAll y10h y196 y1o y9 yzy y10i y1mu yma yls y10j)) (.bis 1 2 (leaf5 .parAll y10h y196 y2gz yzy yzz y10i y1mu y2hd y10j y111) (leaf5 .parAll y10h y2gz y5y yzy yzz y10i y2hd ymd y10j y111))))

theorem ct011xxyyrlrProof : Seen false ((((rootSlice false true true .xxyy).upper).sub 3 0).sub 0 2) := by
  refine ⟨ct011xxyyrlr, ?_⟩
  decide +kernel

end Affine013.Cert
