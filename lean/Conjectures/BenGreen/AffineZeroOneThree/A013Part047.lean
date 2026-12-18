import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct011yxyxrrrr : Tree :=
  (.bis 0 2 (.bis 1 4 (.bis 0 3 (leaf5 .parAll yzw y14i y2jj y2j0 y13l y10g y15l y2k5 y2j9 y159) (leaf5 .parAll y2j0 y14i y2jj y2iv y13l y2j9 y15l y2k5 y2j4 y159)) (.bis 2 4 (.half (.bis 0 3 (leaf5 .parAll yzw y13l y2jj y2j0 y2k6 y10u y151 y2k7 y2k8 y2k9) (leaf5 .parAll y2j0 y13l y2jj y2iv y2k6 y2k8 y151 y2k7 y2ka y2k9)) (leaf5 .split y10p y156 y2kb y2kc y2kd y12j y2jp y2ke y2kf y2kg)) (.half (.bis 0 3 (leaf5 .split yzp y154 y2kh y2ki y10o y10p y156 y2kd y2kj y10t) (leaf5 .parAll y2j0 y13l y2k6 y2iv yzz y2k8 y151 y2k9 y2ka y110)) (.bis 0 4 (leaf5 .split y10p y156 y2kd y2kc y2jt y12j y2jp y2kg y2kf y2ju) (leaf5 .parAll y10y y151 y2k9 y2ka y110 y10z y159 y2kk y2j4 y111))))) (.bis 1 4 (leaf5 .parAll y2jj y14i y2hk y2iv y13l y2k5 y15l y2if y2j4 y159) (leaf5 .parAll y2jj y13l y2hk y2iv yzz y2k5 y159 y2if y2j4 y111)))

theorem ct011yxyxrrrrProof : Seen false (((((rootSlice false true true .yxyx).upper).sub 1 4).sub 2 4).sub 0 4) := by
  refine ⟨ct011yxyxrrrr, ?_⟩
  decide +kernel

private def ct011yyxxll : Tree :=
  (.bis 0 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (.bis 2 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (leaf5 .parAll y2ir yz9 y2kl y2iu y14h y2it yza y2km y2iv y14i)))

theorem ct011yyxxllProof : Seen false (((rootSlice false true true .yyxx).lower).sub 4 1) := by
  refine ⟨ct011yyxxll, ?_⟩
  decide +kernel

private def ct011yyxxlr : Tree :=
  (.bis 0 4 (.bis 0 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (.bis 2 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (.bis 3 4 (leaf5 .parAll y2ir y14h y2kl y2iu y2iz y2it y14i y2km y2iv y2j0) (leaf5 .rawAll y2in y134 y161 y2iw y11w y2ip y135 y162 y2iy y10e)))) (.bis 2 4 (.bis 2 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (.bis 3 4 (.bis 0 3 (leaf5 .rawAll y11w y134 y161 y2iw y2il y10e y135 y162 y2iy y2kn) (leaf5 .parAll y2iz y14h y2kl y2iu y2ko y2j0 y14i y2km y2iv y2kp)) (leaf5 .rawAll y11w y134 y161 y2il y12n y10e y135 y162 y2kn y12o))) (.bis 1 4 (.bis 2 3 (leaf5 .rawAll y11w y134 y12n y2il y13a y10e y135 y12o y2kn y13k) (.bis 0 3 (leaf5 .rawAll y11w y134 y2il y2iw y13a y10e y135 y2kn y2iy y13k) (leaf5 .parAll y2iz y14h y2ko y2iu y13f y2j0 y14i y2kp y2iv y13l))) (.bis 2 3 (leaf5 .parAll yzs y13f y163 y2ko yzv yzw y13l y164 y2kp yzz) (.bis 0 3 (leaf5 .parAll yzs y13f y2ko y2iz yzv yzw y13l y2kp y2j0 yzz) (leaf5 .parAll y2iz y13f y2ko y2iu yzv y2j0 y13l y2kp y2iv yzz))))))

theorem ct011yyxxlrProof : Seen false (((rootSlice false true true .yyxx).lower).sub 1 4) := by
  refine ⟨ct011yyxxlr, ?_⟩
  decide +kernel

private def ct011yyxxrl : Tree :=
  (.bis 3 4 (.bis 1 3 (leaf5 .rawAll y58 yzi y162 y2jz y2k0 ylj yzk y165 y2k1 y2k2) (leaf5 .rawAll y58 y2jz y162 y2im y2k0 ylj y2k1 y165 y2j7 y2k2)) (leaf5 .rawAll y58 yzi y162 y2k0 y135 ylj yzk y165 y2k2 y14q))

theorem ct011yyxxrlProof : Seen false (((rootSlice false true true .yyxx).upper).sub 4 1) := by
  refine ⟨ct011yyxxrl, ?_⟩
  decide +kernel

private def ct011yyxxrrl : Tree :=
  (.bis 1 3 (leaf5 .rawAll y58 y135 y162 y2k0 y10e ylj y14q y165 y2k2 y10f) (.bis 0 3 (leaf5 .rawAll y58 y2k0 y162 y2ip y10e ylj y2k2 y165 y2j5 y10f) (.bis 2 3 (leaf5 .rawAll y2ip y2k0 y162 y162 y10e y2j5 y2k2 y165 y2kq y10f) (.bis 3 4 (leaf5 .rawAll y2ip y2k0 y162 y2im y2iy y2j5 y2k2 y2kq y2j7 y2j8) (leaf5 .parAll y2it y2k3 y2km y2j0 yzw y2j3 y2k4 y2kr y2j9 y10g)))))

theorem ct011yyxxrrlProof : Seen false ((((rootSlice false true true .yyxx).upper).sub 1 4).sub 4 0) := by
  refine ⟨ct011yyxxrrl, ?_⟩
  decide +kernel

private def ct011yyxxrrrl : Tree :=
  (.bis 1 3 (leaf5 .rawAll y10e y135 y162 y2k0 y12o y10f y14q y165 y2k2 y166) (.bis 2 3 (leaf5 .rawAll y10e y2k0 y162 y162 y12o y10f y2k2 y165 y2kq y166) (.bis 3 4 (.half (.bis 0 3 (leaf5 .parAll yzw y2k3 y2km y2j0 y2kp y10u y2ks y2kt y2k8 y2ku) (leaf5 .lin y2kv y2kw y2kx y2ky y2kz y2l0 y2l1 y2l2 y2l3 y2l4)) (leaf5 .split y10p y2l5 y2l6 y2kc y2l7 y12j y2l8 y2l9 y2kf y2la)) (leaf5 .parAll yzw y2k3 y2km y2kp y164 y10g y2k4 y2kr y2lb y167))))

theorem ct011yyxxrrrlProof : Seen false (((((rootSlice false true true .yyxx).upper).sub 1 4).sub 0 4).sub 4 2) := by
  refine ⟨ct011yyxxrrrl, ?_⟩
  decide +kernel

private def ct011yyxxrrrr : Tree :=
  (.bis 1 4 (.bis 2 3 (leaf5 .parAll yzw y14i y164 y2kp y13l y10g y15l y167 y2lb y159) (.bis 0 3 (leaf5 .parAll yzw y14i y2kp y2j0 y13l y10g y15l y2lb y2j9 y159) (leaf5 .parAll y2j0 y14i y2kp y2iv y13l y2j9 y15l y2lb y2j4 y159))) (.bis 0 4 (.bis 2 3 (leaf5 .parAll yzw y13l y164 y2kp y12k y10g y159 y167 y2lb y10z) (.half (.bis 0 3 (leaf5 .parAll yzw y13l y2kp y2j0 y12k y10u y151 y2ku y2k8 y10y) (leaf5 .parAll y2j0 y13l y2kp y2iv y12k y2k8 y151 y2ku y2ka y10y)) (leaf5 .split y10p y156 y2l7 y2kc y2jt y12j y2jp y2la y2kf y2ju))) (.bis 2 3 (.half (leaf5 .parAll y12k y13l y164 y2kp yzz y10y y151 y169 y2ku y110) (.bis 3 4 (leaf5 .parAll y10y y151 y169 y2ku y2lc y10z y159 y167 y2lb y2ld) (.bis 2 4 (leaf5 .parAll y10y y151 y169 y2lc y16a y10z y159 y167 y2ld y16b) (leaf5 .parAll y10y y151 y16a y2lc y110 y10z y159 y16b y2ld y111)))) (leaf5 .parAll y12k y13l y2kp y2iv yzz y10z y159 y2lb y2j4 y111))))

theorem ct011yyxxrrrrProof : Seen false (((((rootSlice false true true .yyxx).upper).sub 1 4).sub 0 4).sub 2 4) := by
  refine ⟨ct011yyxxrrrr, ?_⟩
  decide +kernel

private def ct100xxyylll : Tree :=
  (.bis 2 4 (.bis 0 3 (.bis 2 3 (single5 0 0 0 y2m6 y2m0) (single5 0 0 y2m6 y2m4 y2m0)) (.bis 0 2 (.bis 0 3 (single5 y2m4 0 y2m6 y2m3 y2m0) (.bis 2 3 (single5 y2m3 0 y2m6 y2m5 y2m0) (single5 y2m3 0 y2m5 y2le y2m0))) (.bis 0 3 (single5 y2m6 0 0 y2m5 y2m0) (single5 y2m5 0 0 y2le y2m0)))) (.bis 0 3 (.bis 2 4 (single5 0 0 y2m0 y2m4 y2m2) (single5 0 0 y2m2 y2m4 y2ly)) (.bis 0 3 (.bis 2 4 (single5 y2m4 0 y2m0 y2m3 y2m2) (single5 y2m4 0 y2m2 y2m3 y2ly)) (.bis 2 4 (single5 y2m3 0 y2m0 y2le y2m2) (.bis 3 4 (single5 y2m3 0 y2m2 y2le y2lx) (single5 y2m3 0 y2m2 y2lx y2ly))))))

theorem ct100xxyylllProof : Seen true ((((rootSlice true false false .xxyy).sub 3 0).sub 4 0).sub 3 2) := by
  refine ⟨ct100xxyylll, ?_⟩
  decide +kernel

end Affine013.Cert
