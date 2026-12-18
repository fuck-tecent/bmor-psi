import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct001xyxyr : Tree :=
  (.bis 2 4 (.bis 0 3 (.bis 0 1 (leaf5 .split y11o yf y12c yj y11p y12d y12e y12f y12g y12h) (leaf5 .parAll y6 y2y ywh y9 y11h ylo ylp yx0 yls y12i)) (.bis 1 3 (leaf5 .parAll y9 y2y ywh y8n y11h yls ylp yx0 yn7 y12i) (leaf5 .parAll y9 y8n ywh ynd y11h yls yn7 yx0 yne y12i))) (.bis 0 3 (.bis 0 4 (.bis 0 1 (leaf5 .split y11o yf y11p yj yzp y12d y12e y12h y12g y12j) (leaf5 .parAll y6 y2y y11h y9 yzw ylo ylp y12i yls y10g)) (.bis 3 4 (leaf5 .parAll yzw y2y y11h y9 yzy y10g ylp y12i yls y10j) (.bis 0 4 (leaf5 .parAll yzw y2y y11h yzy y12k y10g ylp y12i y10j y10z) (leaf5 .parAll y12k y2y y11h yzy yzz y10z ylp y12i y10j y111)))) (.bis 1 3 (.bis 0 4 (leaf5 .parAll y9 y2y y11h y8n yzy yls ylp y12i yn7 y10j) (leaf5 .parAll yzy y2y y11h y8n yzz y10j ylp y12i yn7 y111)) (.bis 3 4 (leaf5 .parAll y9 y8n y11h ynd y10b yls yn7 y12i yne y114) (.bis 0 4 (leaf5 .parAll y9 y8n y11h y10b yzy yls yn7 y12i y114 y10j) (leaf5 .parAll yzy y8n y11h y10b yzz y10j yn7 y12i y114 y111))))))

theorem ct001xyxyrProof : Seen false ((rootSlice false false true .xyxy).upper) := by
  refine ⟨ct001xyxyr, ?_⟩
  decide +kernel

private def ct001xyyxl : Tree :=
  (.bis 2 4 (.bis 0 1 (.bis 0 3 (leaf5 .rawAll y54 y115 ywl y12l y116 y58 ylh ywp y12m y117) (leaf5 .rawAll y12l y115 ywl y12n y116 y12m ylh ywp y12o y117)) (leaf5 .rawAll y115 y118 ywl y12n y116 ylh y119 ywp y12o y117)) (.bis 2 4 (.bis 0 1 (.bis 0 3 (leaf5 .split y11k ya y11l y12p y11n y11o yf y11p y12q y11r) (leaf5 .parAll y12r y1 y11f y12s y11s y12t y6 y11h y12u y11t)) (leaf5 .parAll y1 y5l y11f y12s y11s y6 y2y y11h y12u y11t)) (.bis 0 4 (.bis 0 1 (.bis 0 3 (leaf5 .split y11k ya y11n y12p yzo y11o yf y11r y12q yzp) (leaf5 .parAll y12r y1 y11s y12s yzs y12t y6 y11t y12u yzw)) (leaf5 .split ya yb y11n y12v yzo yf yg y11r y12w yzp)) (.bis 0 1 (leaf5 .parAll yzs yzt y11s y12s yzv yzw yzx y11t y12u yzz) (leaf5 .parAll yzt y5l y11s y12s yzv yzx y2y y11t y12u yzz)))))

theorem ct001xyyxlProof : Seen false ((rootSlice false false true .xyyx).lower) := by
  refine ⟨ct001xyyxl, ?_⟩
  decide +kernel

private def ct001xyyxr : Tree :=
  (.bis 2 4 (.bis 0 1 (.bis 0 3 (leaf5 .split y11o yf y12c y12q y11p y12d y12e y12f y12x y12h) (leaf5 .rawAll y12m ylh ywp y12o y117 y12y ylk ywz y12z y130)) (leaf5 .parAll y6 y2y ywh y12u y11h ylo ylp yx0 y131 y12i)) (.bis 0 4 (.bis 0 1 (.bis 0 3 (leaf5 .split y11o yf y11p y12q yzp y12d y12e y12h y12x y12j) (leaf5 .parAll y12t y6 y11h y12u yzw y132 ylo y12i y131 y10g)) (leaf5 .parAll y6 y2y y11h y12u yzw ylo ylp y12i y131 y10g)) (.bis 0 4 (leaf5 .parAll yzw y2y y11h y12u y12k y10g ylp y12i y131 y10z) (leaf5 .parAll y12k y2y y11h y12u yzz y10z ylp y12i y131 y111))))

theorem ct001xyyxrProof : Seen false ((rootSlice false false true .xyyx).upper) := by
  refine ⟨ct001xyyxr, ?_⟩
  decide +kernel

private def ct001yxxylll : Tree :=
  (leaf5 .rawAll y54 y133 ywl y57 y134 y58 yzi ywp y5c y135)

theorem ct001yxxylllProof : Seen false ((((rootSlice false false true .yxxy).lower).sub 3 0).sub 4 1) := by
  refine ⟨ct001yxxylll, ?_⟩
  decide +kernel

private def ct001yxxyllrl : Tree :=
  (leaf5 .rawAll y54 y134 ywl y57 y116 y58 y135 ywp y5c y117)

theorem ct001yxxyllrlProof : Seen false (((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 4 2) := by
  refine ⟨ct001yxxyllrl, ?_⟩
  decide +kernel

private def ct001yxxyllrrl : Tree :=
  (leaf5 .rawAll y54 y134 y116 y57 y11w y58 y135 y117 y5c y10e)

theorem ct001yxxyllrrlProof : Seen false ((((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 2 4).sub 4 0) := by
  refine ⟨ct001yxxyllrrl, ?_⟩
  decide +kernel

private def ct001yxxyllrrrl : Tree :=
  (.bis 3 4 (leaf5 .rawAll y11w y134 y136 y57 y137 y10e y135 y138 y5c y139) (.half (.bis 1 4 (leaf5 .rawAll y11w y134 y136 y137 y13a y121 y13b y13c y13d y13e) (leaf5 .parAll yzs y13f y13g yzu yzv y125 y13h y13i y13j y12b)) (.bis 1 4 (leaf5 .rawAll y121 y13b y13c y13d y13e y10e y135 y138 y139 y13k) (leaf5 .parAll y125 y13h y13i y13j y12b yzw y13l y13m yzy yzz))))

theorem ct001yxxyllrrrlProof : Seen false (((((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 2 4).sub 0 4).sub 2 0) := by
  refine ⟨ct001yxxyllrrrl, ?_⟩
  decide +kernel

private def ct001yxxyllrrrr : Tree :=
  (.bis 2 3 (.half (.bis 1 4 (leaf5 .lin y13n y13o y11a y13p y13q y13r y13s y13t y13u y13v) (.bis 3 4 (leaf5 .rawAll y136 y13a y116 y13w y13x y13c y13e y13y y13z y140) (leaf5 .parAll y13g y13f y11f y141 yzv y13i y13h y142 y143 y12b))) (.bis 1 4 (leaf5 .lin y13r y13s y13t y13u y13v y144 y145 y11b y146 y147) (.bis 3 4 (leaf5 .rawAll y13c y13e y13y y13z y140 y138 y13k y117 y148 y149) (leaf5 .parAll y13i y13h y142 y143 y12b y13m y13l y11h y14a yzz)))) (.half (.bis 3 4 (leaf5 .lin y13n y13o y13p y42 y14b y13r y13s y13u y43 y14c) (.bis 1 4 (leaf5 .lin y13n y13o y13p y14b y13q y13r y13s y13u y14c y13v) (.bis 2 4 (leaf5 .rawAll y136 y13a y13w y137 y13x y13c y13e y13z y13d y140) (leaf5 .parAll y13g y13f y141 yzu yzv y13i y13h y143 y13j y12b)))) (.bis 3 4 (leaf5 .rawAll y13c y13b y13z y14d y13d y138 y135 y148 y5c y139) (.bis 1 4 (leaf5 .lin y13r y13s y13u y14c y13v y144 y145 y146 y14e y147) (.bis 2 4 (leaf5 .rawAll y13c y13e y13z y13d y140 y138 y13k y148 y139 y149) (leaf5 .parAll y13i y13h y143 y13j y12b y13m y13l y14a yzy yzz))))))

theorem ct001yxxyllrrrrProof : Seen false (((((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 2 4).sub 0 4).sub 0 2) := by
  refine ⟨ct001yxxyllrrrr, ?_⟩
  decide +kernel

end Affine013.Cert
