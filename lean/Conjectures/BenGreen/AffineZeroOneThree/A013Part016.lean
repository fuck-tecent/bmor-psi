import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct001yxxylrl : Tree :=
  (.bis 1 3 (leaf5 .lin y42 yzb ywr yzc y13o y5i yzd yws yze y145) (.bis 0 3 (leaf5 .lin y42 yzc ywr y9y y13o y5i yze yws yaf y145) (.bis 3 4 (leaf5 .lin y9y yzc ywr yae y14f yaf yze yws yai y14g) (leaf5 .lin y9y yzc ywr y14f y13o yaf yze yws y14g y145))))

theorem ct001yxxylrlProof : Seen false ((((rootSlice false false true .yxxy).lower).sub 0 3).sub 4 1) := by
  refine ⟨ct001yxxylrl, ?_⟩
  decide +kernel

private def ct001yxxylrrl : Tree :=
  (.bis 0 3 (leaf5 .lin y42 y13o ywr y9y y11a y5i y145 yws yaf y11b) (.bis 1 3 (leaf5 .lin y9y y13o ywr y14f y11a yaf y145 yws y14g y11b) (leaf5 .lin y9y y14f ywr yae y11a yaf y14g yws yai y11b)))

theorem ct001yxxylrrlProof : Seen false (((((rootSlice false false true .yxxy).lower).sub 0 3).sub 1 4).sub 4 2) := by
  refine ⟨ct001yxxylrrl, ?_⟩
  decide +kernel

private def ct001yxxylrrr : Tree :=
  (.bis 3 4 (.bis 0 3 (leaf5 .parAll y4 y14h y11f yry y10a y9 y14i y11h ya4 y10b) (.bis 1 3 (leaf5 .parAll yry y14h y11f y14j y10a ya4 y14i y11h y14k y10b) (leaf5 .lin y9y y14f y11a yae y9w yaf y14g y11b yai yag))) (.bis 0 2 (.bis 0 4 (leaf5 .parAll y4 y14h y14l y10a yzu y9 y14i y14m y10b yzy) (.half (.bis 1 4 (leaf5 .parAll yzu y14h y14l y10a y13f y13j y14n y14o y14p y13h) (.bis 2 4 (leaf5 .parAll yzu y13f y14l y10a y141 y13j y13h y14o y14p y143) (leaf5 .parAll yzu y13f y141 y10a yzv y13j y13h y143 y14p y12b))) (.bis 1 4 (leaf5 .parAll y13j y14n y14o y14p y13h yzy y14i y14m y10b y13l) (.bis 2 4 (leaf5 .parAll y13j y13h y14o y14p y143 yzy y13l y14m y10b y14a) (leaf5 .parAll y13j y13h y143 y14p y12b yzy y13l y14a y10b yzz))))) (.bis 1 4 (leaf5 .parAll y14l y14h y11f y10a y13f y14m y14i y11h y10b y13l) (.half (.bis 0 4 (leaf5 .parAll y14l y13f y11f y10a y141 y14o y13h y142 y14p y143) (leaf5 .parAll y141 y13f y11f y10a yzv y143 y13h y142 y14p y12b)) (.bis 0 4 (leaf5 .parAll y14o y13h y142 y14p y143 y14m y13l y11h y10b y14a) (leaf5 .parAll y143 y13h y142 y14p y12b y14a y13l y11h y10b yzz))))))

theorem ct001yxxylrrrProof : Seen false (((((rootSlice false false true .yxxy).lower).sub 0 3).sub 1 4).sub 2 4) := by
  refine ⟨ct001yxxylrrr, ?_⟩
  decide +kernel

private def ct001yxxyrll : Tree :=
  (.bis 1 4 (leaf5 .rawAll y58 yzi yzm y5c y135 ylj yzk yzn yln y14q) (.bis 0 4 (leaf5 .rawAll y58 y135 yzm y5c y10e ylj y14q yzn yln y10f) (.bis 2 4 (leaf5 .rawAll y10e y135 yzm y5c y14r y10f y14q yzn yln y14s) (.bis 1 4 (leaf5 .rawAll y10e y135 y14r y5c y13k y10f y14q y14s yln y14t) (.half (.bis 3 4 (leaf5 .rawAll y10e y13k y14r y5c y139 y14u y14v y14w y14x y14y) (.bis 2 4 (leaf5 .parAll yzw y13l y14z yzy y150 y10u y151 y152 y10x y153) (leaf5 .split yzp y154 y155 yzr y10o y10p y156 y157 y10s y10t))) (.bis 3 4 (leaf5 .rawAll y14u y14v y14w y14x y14y y10f y14t y14s yln y158) (.bis 0 4 (leaf5 .parAll y10u y151 y152 y10x y10y y10g y159 y15a y10j y10z) (leaf5 .parAll y10y y151 y152 y10x y110 y10z y159 y15a y10j y111))))))))

theorem ct001yxxyrllProof : Seen false ((((rootSlice false false true .yxxy).upper).sub 3 0).sub 2 1) := by
  refine ⟨ct001yxxyrll, ?_⟩
  decide +kernel

private def ct001yxxyrlr : Tree :=
  (.bis 2 4 (leaf5 .split y11o y15b y12c yj y11p y12d y15c y12f y12g y12h) (.bis 0 4 (leaf5 .split y11o y15b y11p yj yzp y12d y15c y12h y12g y12j) (.bis 1 4 (leaf5 .parAll yzw y15d y11h y9 y14z y10g y15e y12i yls y15a) (.bis 3 4 (leaf5 .parAll yzw y14z y11h y9 yzy y10g y15a y12i yls y10j) (.half (.bis 1 4 (leaf5 .parAll yzw y14z y11h yzy y150 y10u y152 y15f y10x y153) (.bis 0 4 (leaf5 .parAll yzw y150 y11h yzy y12k y10u y153 y15f y10x y10y) (leaf5 .parAll y12k y150 y11h yzy yzz y10y y153 y15f y10x y110))) (.bis 0 4 (leaf5 .parAll y10u y152 y15f y10x y10y y10g y15a y12i y10j y10z) (leaf5 .parAll y10y y152 y15f y10x y110 y10z y15a y12i y10j y111)))))))

theorem ct001yxxyrlrProof : Seen false ((((rootSlice false false true .yxxy).upper).sub 3 0).sub 1 2) := by
  refine ⟨ct001yxxyrlr, ?_⟩
  decide +kernel

private def ct001yxxyrrl : Tree :=
  (.bis 1 4 (.bis 0 3 (leaf5 .rawAll y5c yzi yzm yz7 y135 yln yzk yzn yz8 y14q) (.bis 3 4 (.bis 1 3 (leaf5 .rawAll yz7 yzi yzm yzj y15g yz8 yzk yzn yzl y15h) (leaf5 .parAll ya4 y15i y15d ynd y14k ysl y15j y15e yne y15k)) (leaf5 .rawAll yz7 yzi yzm y15g y135 yz8 yzk yzn y15h y14q))) (.bis 2 4 (leaf5 .parAll y9 y14i y15d ynd y14z yls y15l y15e yne y15a) (.bis 3 4 (leaf5 .parAll y9 y14i y14z ynd y10b yls y15l y15a yne y114) (.bis 1 4 (leaf5 .parAll y9 y14i y14z y10b y13l yls y15l y15a y114 y159) (.half (.bis 0 4 (leaf5 .parAll y9 y13l y14z y10b yzy yn2 y151 y152 y15m y10x) (.bis 2 4 (leaf5 .parAll yzy y13l y14z y10b y150 y10x y151 y152 y15m y153) (leaf5 .parAll yzy y13l y150 y10b yzz y10x y151 y153 y15m y110))) (.bis 0 4 (leaf5 .parAll yn2 y151 y152 y15m y10x yls y159 y15a y114 y10j) (leaf5 .parAll y10x y151 y152 y15m y110 y10j y159 y15a y114 y111)))))))

theorem ct001yxxyrrlProof : Seen false ((((rootSlice false false true .yxxy).upper).sub 0 3).sub 2 1) := by
  refine ⟨ct001yxxyrrl, ?_⟩
  decide +kernel

private def ct001yxxyrrr : Tree :=
  (.bis 2 4 (leaf5 .parAll y9 y15d ywh ynd y11h yls y15e yx0 yne y12i) (.bis 1 4 (leaf5 .parAll y9 y15d y11h ynd y14z yls y15e y12i yne y15a) (.bis 3 4 (leaf5 .parAll y9 y14z y11h ynd y10b yls y15a y12i yne y114) (.bis 0 4 (leaf5 .parAll y9 y14z y11h y10b yzy yls y15a y12i y114 y10j) (.half (.bis 1 4 (leaf5 .parAll yzy y14z y11h y10b y150 y10x y152 y15f y15m y153) (leaf5 .parAll yzy y150 y11h y10b yzz y10x y153 y15f y15m y110)) (leaf5 .parAll y10x y152 y15f y15m y110 y10j y15a y12i y114 y111))))))

theorem ct001yxxyrrrProof : Seen false ((((rootSlice false false true .yxxy).upper).sub 0 3).sub 1 2) := by
  refine ⟨ct001yxxyrrr, ?_⟩
  decide +kernel

private def ct001yxyxl : Tree :=
  (.bis 1 4 (.bis 1 3 (leaf5 .rawAll y54 y133 ywl y15n y134 y58 yzi ywp y15o y135) (.bis 0 3 (leaf5 .rawAll y54 y15n ywl y12l y134 y58 y15o ywp y12m y135) (leaf5 .rawAll y12l y15n ywl y12n y134 y12m y15o ywp y12o y135))) (.bis 2 4 (.bis 0 3 (leaf5 .rawAll y54 y134 ywl y12l y116 y58 y135 ywp y12m y117) (leaf5 .rawAll y12l y134 ywl y12n y116 y12m y135 ywp y12o y117)) (.bis 0 4 (.bis 0 3 (leaf5 .rawAll y54 y134 y116 y12l y11w y58 y135 y117 y12m y10e) (leaf5 .rawAll y12l y134 y116 y12n y11w y12m y135 y117 y12o y10e)) (.bis 1 4 (leaf5 .rawAll y11w y134 y116 y12n y13a y10e y135 y117 y12o y13k) (leaf5 .parAll yzs y13f y11f y12s yzv yzw y13l y11h y12u yzz)))))

theorem ct001yxyxlProof : Seen false ((rootSlice false false true .yxyx).lower) := by
  refine ⟨ct001yxyxl, ?_⟩
  decide +kernel

end Affine013.Cert
