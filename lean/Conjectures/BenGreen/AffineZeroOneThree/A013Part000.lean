import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000yyxx : Tree :=
  (.half (.bis 1 4 (leaf5 .parAll y0 yz0 yz9 ywg yz1 y5 yya yza ywh yyu) (.bis 0 4 (leaf5 .parAll y0 yz1 yz9 ywg y4 y5 yyu yza ywh y9) (.bis 2 4 (leaf5 .lin y42 yxk yzb ywr yzc y5i yxm yzd yws yze) (.bis 1 4 (leaf5 .lin y42 yxk yzc ywr yzf y5i yxm yze yws yzg) (.bis 0 4 (leaf5 .lin y42 yzf yzc ywr y9y y5i yzg yze yws yaf) (leaf5 .lin y9y yzf yzc ywr yae yaf yzg yze yws yai)))))) (.bis 0 4 (leaf5 .parAll y5 yya yza ywh y9 yz2 yyc yzh yx0 yls) (.bis 1 3 (.bis 0 4 (leaf5 .parAll y9 yya yza yz5 ya4 yls yyc yzh yz6 ysl) (.bis 1 4 (leaf5 .parAll ya4 yya yza yz5 yyu ysl yyc yzh yz6 yyo) (.bis 2 4 (leaf5 .rawAll yz7 yxi yzi yz3 yzj yz8 yyz yzk yz4 yzl) (leaf5 .recOnly yad yyp yyp yyq yov ypo yyr yyr yys ypr)))) (.bis 2 3 (.bis 0 4 (leaf5 .rawAll y5c yz3 yzi yzm yz7 yln yz4 yzk yzn yz8) (.bis 2 4 (leaf5 .rawAll yz7 yz3 yzi yzm yzj yz8 yz4 yzk yzn yzl) (leaf5 .recOnly yad yyq yyp yyq yov ypo yys yyr yys ypr))) (.bis 0 4 (leaf5 .rawAll y5c yz3 yzm ywp yz7 yln yz4 yzn ywz yz8) (leaf5 .recOnly yad yyq yyq ysn yov ypo yys yys yt0 ypr))))))

theorem ct000yyxxProof : Seen false (rootSlice false false false .yyxx) := by
  refine ⟨ct000yyxx, ?_⟩
  decide +kernel

private def ct110yxxy : Tree :=
  (.bis 0 3 (.bis 0 2 (.bis 0 4 (single5 0 y2mb y2lv y2mh y2mi) (.bis 1 4 (single5 y2mi y2mb y2lv y2mh y2ng) (.bis 2 4 (single5 y2mi y2ng y2lv y2mh y2mq) (single5 y2mi y2ng y2mq y2mh y2mg)))) (.bis 2 4 (.bis 2 3 (single5 y2lv y2mb y2lh y2mp y2mo) (single5 y2lv y2mb y2mp y2mh y2mo)) (.bis 1 4 (single5 y2lv y2mb y2mo y2mh y2ng) (.bis 0 4 (single5 y2lv y2ng y2mo y2mh y2mq) (single5 y2mq y2ng y2mo y2mh y2mg))))) (.bis 2 4 (.bis 1 3 (.bis 0 2 (single5 y2mh y2mb y2mp y2nf y2mo) (single5 y2mp y2mb y2lh y2nf y2mo)) (.bis 0 2 (single5 y2mh y2nf y2mp y2mf y2mo) (single5 y2mp y2nf y2lh y2mf y2mo))) (.bis 1 3 (.bis 1 4 (single5 y2mh y2mb y2mo y2nf y2ng) (single5 y2mh y2ng y2mo y2nf y2mg)) (single5 y2mh y2nf y2mo y2mf y2mg))))

theorem ct110yxxyProof : Seen true (rootSlice true true false .yxxy) := by
  refine ⟨ct110yxxy, ?_⟩
  decide +kernel

private def ct000yxyxl : Tree :=
  (.bis 1 4 (.bis 0 2 (leaf5 .parAll y0 yz0 yrb ywg yz1 y5 yya yrc ywh yyu) (leaf5 .lin yrd yxj yrf ywr yxk yrh yxl yrj yws yxm)) (.bis 0 4 (.bis 0 2 (leaf5 .parAll y0 yz1 yrb ywg y4 y5 yyu yrc ywh y9) (.bis 1 4 (leaf5 .lin yrd yxk yrf ywr yxo yrh yxm yrj yws yxq) (.bis 2 4 (leaf5 .lin yrd yxo yrf ywr yxr yrh yxq yrj yws yxx) (leaf5 .lin yrd yxo yxr ywr y42 yrh yxq yxx yws y5i)))) (.bis 0 4 (.bis 0 1 (.bis 0 4 (.bis 0 2 (leaf5 .lin y42 yxo yxr ywr y9v y5i yxq yxx yws yy1) (leaf5 .lin yxr yxo yrf ywr y9v yxx yxq yrj yws yy1)) (leaf5 .lin y9v yxo yrf ywr y9y yy1 yxq yrj yws yaf)) (leaf5 .lin yxo yxk yrf ywr y9y yxq yxm yrj yws yaf)) (leaf5 .lin y9y yxk yrf ywr yae yaf yxm yrj yws yai))))

theorem ct000yxyxlProof : Seen false ((rootSlice false false false .yxyx).lower) := by
  refine ⟨ct000yxyxl, ?_⟩
  decide +kernel

private def ct000yxyxr : Tree :=
  (.bis 0 4 (.bis 2 4 (.bis 0 2 (leaf5 .parAll y5 yya yrc ywh ysf yz2 yyc ysg yx0 ysi) (leaf5 .parAll yrc yya yse ywh ysf ysg yyc ysh yx0 ysi)) (leaf5 .parAll y5 yya ysf ywh y9 yz2 yyc ysi yx0 yls)) (.bis 1 2 (.bis 1 3 (.bis 0 4 (.bis 2 4 (leaf5 .rawAll y5c yxh yy6 yz3 yy7 yln yy3 yy8 yz4 yy9) (leaf5 .parAll y9 yya yyb yz5 ya4 yls yyc yyd yz6 ysl)) (.bis 1 4 (.bis 0 2 (leaf5 .parAll ya4 yya yyb yz5 yyu ysl yyc yyd yz6 yyo) (leaf5 .rawAll yy7 yxh yy6 yz3 yxi yy9 yy3 yy8 yz4 yyz)) (leaf5 .recOnly yad yyp yyq yyq yov ypo yyr yys yys ypr))) (.bis 0 4 (.bis 2 4 (leaf5 .parAll y9 yz5 yye ywh yyb yls yz6 yyf yx0 yyd) (leaf5 .rawAll y5c yz3 yy7 ywp yz7 yln yz4 yy9 ywz yz8)) (leaf5 .recOnly yad yyq yyq ysn yov ypo yys yys yt0 ypr))) (.bis 0 4 (.bis 0 2 (.bis 1 4 (leaf5 .parAll y9 yye ysf ywh yyb yls yyf ysi yx0 yyd) (leaf5 .parAll y9 yyb ysf ywh ya4 yls yyd ysi yx0 ysl)) (leaf5 .recOnly ysm yyq ysn ysn yad ysy yys yt0 yt0 ypo)) (leaf5 .recOnly yad yyq ysn ysn yov ypo yys yt0 yt0 ypr))))

theorem ct000yxyxrProof : Seen false ((rootSlice false false false .yxyx).upper) := by
  refine ⟨ct000yxyxr, ?_⟩
  decide +kernel

private def ct110xxyyl : Tree :=
  (.bis 0 4 (.bis 1 3 (.bis 1 4 (.bis 0 3 (.bis 1 3 (single5 0 0 0 y2mn y2mj) (single5 0 y2mn 0 y2ml y2mj)) (.bis 0 1 (.bis 0 3 (single5 y2ml y2mn 0 y2mk y2mj) (.bis 1 3 (single5 y2mk y2mn 0 y2mm y2mj) (single5 y2mk y2mm 0 y2me y2mj))) (.bis 0 3 (single5 y2mn 0 0 y2mm y2mj) (single5 y2mm 0 0 y2me y2mj)))) (.bis 0 3 (single5 0 y2mj 0 y2ml y2mi) (.bis 0 3 (single5 y2ml y2mj 0 y2mk y2mi) (single5 y2mk y2mj 0 y2me y2mi)))) (.bis 0 1 (single5 0 y2ml 0 y2mh y2mi) (.bis 0 1 (single5 y2ml y2mk 0 y2mh y2mi) (single5 y2mk y2me 0 y2mh y2mi)))) (.bis 1 3 (.bis 0 1 (single5 y2mi y2mj 0 y2me y2mg) (single5 y2mj 0 0 y2me y2mg)) (single5 y2mi y2me 0 y2mh y2mg)))

theorem ct110xxyylProof : Seen true ((rootSlice true true false .xxyy).sub 3 0) := by
  refine ⟨ct110xxyyl, ?_⟩
  decide +kernel

private def ct110xxyyr : Tree :=
  (.bis 0 1 (single5 y2mh y2me 0 y2mf y2mg) (single5 y2me 0 0 y2mf y2mg))

theorem ct110xxyyrProof : Seen true ((rootSlice true true false .xxyy).sub 0 3) := by
  refine ⟨ct110xxyyr, ?_⟩
  decide +kernel

private def ct000xxyylllll : Tree :=
  (.bis 0 1 (leaf5 .parAll y0 y1 y2 y3 y4 y5 y6 y7 y8 y9) (leaf5 .split ya yb yc yd ye yf yg yh yi yj))

theorem ct000xxyylllllProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 2 0) := by
  refine ⟨ct000xxyylllll, ?_⟩
  decide +kernel

private def ct000xxyyllllrll : Tree :=
  (.half (.bis 0 2 (.bis 0 1 (.bis 0 4 (.bis 0 3 (leaf5 .parAll y2 yk yl ym yn yo yp yq yr ys) (leaf5 .half yt yu yv yw yx yy yz y10 y11 y12)) (leaf5 .half yx yu yv yw y13 y12 yz y10 y11 y14)) (leaf5 .half yu y15 yv yw y13 yz y16 y10 y11 y14)) (.bis 1 4 (leaf5 .quarter y17 y18 y19 y1a y1b y1c y1d y1e y1f y1g) (leaf5 .quarter y17 y1b y19 y1a y1h y1c y1g y1e y1f y1i))) (.bis 0 1 (.bis 0 2 (leaf5 .parAll yo yp yq y1j y1k y7 y1l y1m y1n y1o) (leaf5 .half y10 yz y1p y11 y14 y1q y1r y1s y1t y1u)) (leaf5 .half yz y16 y1p y11 y14 y1r y1v y1s y1t y1u)))

theorem ct000xxyyllllrllProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 0 2).sub 3 2).sub 4 2) := by
  refine ⟨ct000xxyyllllrll, ?_⟩
  decide +kernel

end Affine013.Cert
