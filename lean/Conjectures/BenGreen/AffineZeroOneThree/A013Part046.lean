import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct011yxxyll : Tree :=
  (.bis 0 2 (.bis 1 4 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (.bis 2 4 (leaf5 .rawAll y54 y134 y2jc y57 y2jd y58 y135 y2je y5c y2jf) (.bis 0 4 (leaf5 .rawAll y54 y134 y2jd y57 y11w y58 y135 y2jf y5c y10e) (.bis 3 4 (leaf5 .rawAll y11w y134 y2jd y57 y137 y10e y135 y2jf y5c y139) (.half (.bis 1 4 (leaf5 .rawAll y11w y134 y2jd y137 y13a y121 y13b y2jg y13d y13e) (leaf5 .parAll yzs y13f y2jh yzu yzv y125 y13h y2ji y13j y12b)) (.bis 1 4 (leaf5 .rawAll y121 y13b y2jg y13d y13e y10e y135 y2jf y139 y13k) (leaf5 .parAll y125 y13h y2ji y13j y12b yzw y13l y2jj yzy yzz))))))) (.bis 1 4 (leaf5 .rawAll y2jc y133 y1sp y57 y134 y2je yzi y1sq y5c y135) (.bis 2 4 (leaf5 .rawAll y2jc y134 y1sp y57 y2hf y2je y135 y1sq y5c y2hi) (.bis 0 4 (leaf5 .rawAll y2jc y134 y2hf y57 y2jd y2je y135 y2hi y5c y2jf) (.bis 3 4 (leaf5 .parAll y2jh y14h y2hj y4 yzu y2jj y14i y2hk y9 yzy) (.half (.bis 1 4 (leaf5 .parAll y2jh y14h y2hj yzu y13f y2ji y14n y2hu y13j y13h) (leaf5 .parAll y2jh y13f y2hj yzu yzv y2ji y13h y2hu y13j y12b)) (.bis 1 4 (leaf5 .parAll y2ji y14n y2hu y13j y13h y2jj y14i y2hk yzy y13l) (leaf5 .parAll y2ji y13h y2hu y13j y12b y2jj y13l y2hk yzy yzz))))))))

theorem ct011yxxyllProof : Seen false (((rootSlice false true true .yxxy).lower).sub 3 0) := by
  refine ⟨ct011yxxyll, ?_⟩
  decide +kernel

private def ct011yxxylr : Tree :=
  (.bis 1 4 (.bis 1 3 (leaf5 .rawAll y57 y133 y1sp y2jk y134 y5c yzi y1sq yzj y135) (.bis 0 3 (leaf5 .rawAll y57 y2jk y1sp y1on y134 y5c yzj y1sq yz7 y135) (.bis 3 4 (leaf5 .lin y9y yzc y1sw yae y14f yaf yze y1sy yai y14g) (leaf5 .rawAll y1on y2jk y1sp y2jl y134 yz7 yzj y1sq y15g y135)))) (.bis 2 4 (.bis 0 3 (leaf5 .rawAll y57 y134 y1sp y1on y2hf y5c y135 y1sq yz7 y2hi) (.bis 1 3 (leaf5 .rawAll y1on y134 y1sp y2jl y2hf yz7 y135 y1sq y15g y2hi) (leaf5 .lin y9y y14f y1sw yae y2hl yaf y14g y1sy yai y2hm))) (.bis 3 4 (.bis 0 3 (leaf5 .parAll y4 y14h y2hj yry y10a y9 y14i y2hk ya4 y10b) (.bis 1 3 (leaf5 .parAll yry y14h y2hj y14j y10a ya4 y14i y2hk y14k y10b) (leaf5 .lin y9y y14f y2hl yae y9w yaf y14g y2hm yai yag))) (.bis 0 4 (leaf5 .parAll y4 y14h y2hj y10a yzu y9 y14i y2hk y10b yzy) (.bis 1 4 (leaf5 .parAll yzu y14h y2hj y10a y13f yzy y14i y2hk y10b y13l) (leaf5 .parAll yzu y13f y2hj y10a yzv yzy y13l y2hk y10b yzz))))))

theorem ct011yxxylrProof : Seen false (((rootSlice false true true .yxxy).lower).sub 0 3) := by
  refine ⟨ct011yxxylr, ?_⟩
  decide +kernel

private def ct011yxxyrl : Tree :=
  (.bis 1 4 (leaf5 .rawAll y58 yzi y1sq y5c y135 ylj yzk y1sz yln y14q) (.bis 2 4 (.bis 0 4 (leaf5 .rawAll y58 y135 y1sq y5c y2ih ylj y14q y1sz yln y2ij) (leaf5 .rawAll y2ih y135 y1sq y5c y2hi y2ij y14q y1sz yln y2ik)) (.bis 0 4 (.bis 0 2 (leaf5 .rawAll y58 y135 y2ih y5c y10e ylj y14q y2ij yln y10f) (leaf5 .parAll y2ib y14i y2hk y9 yzw y2id y15l y2if yls y10g)) (.bis 1 4 (leaf5 .parAll yzw y14i y2hk y9 y13l y10g y15l y2if yls y159) (.bis 3 4 (leaf5 .parAll yzw y13l y2hk y9 yzy y10g y159 y2if yls y10j) (.half (.bis 0 4 (leaf5 .parAll yzw y13l y2hk yzy y12k y10u y151 y2jm y10x y10y) (leaf5 .parAll y12k y13l y2hk yzy yzz y10y y151 y2jm y10x y110)) (.bis 2 4 (leaf5 .split y10p y156 y2jn y10s y2jo y12j y2jp y2jq y2jr y2js) (.bis 0 4 (leaf5 .split y10p y156 y2jo y10s y2jt y12j y2jp y2js y2jr y2ju) (leaf5 .parAll y10y y151 y2jv y10x y110 y10z y159 y2jw y10j y111)))))))))

theorem ct011yxxyrlProof : Seen false (((rootSlice false true true .yxxy).upper).sub 3 0) := by
  refine ⟨ct011yxxyrl, ?_⟩
  decide +kernel

private def ct011yxxyrr : Tree :=
  (.bis 1 4 (.bis 1 3 (leaf5 .rawAll y5c yzi y1sq yzj y135 yln yzk y1sz yzl y14q) (leaf5 .parAll y9 y15i y1ss ynd y14i yls y15j y1t0 yne y15l)) (.bis 2 4 (leaf5 .parAll y9 y14i y1ss ynd y2hk yls y15l y1t0 yne y2if) (.bis 3 4 (leaf5 .parAll y9 y14i y2hk ynd y10b yls y15l y2if yne y114) (.bis 1 4 (leaf5 .parAll y9 y14i y2hk y10b y13l yls y15l y2if y114 y159) (.bis 0 4 (leaf5 .parAll y9 y13l y2hk y10b yzy yls y159 y2if y114 y10j) (leaf5 .parAll yzy y13l y2hk y10b yzz y10j y159 y2if y114 y111))))))

theorem ct011yxxyrrProof : Seen false (((rootSlice false true true .yxxy).upper).sub 0 3) := by
  refine ⟨ct011yxxyrr, ?_⟩
  decide +kernel

private def ct011yxyxl : Tree :=
  (.bis 0 2 (.bis 1 4 (.bis 0 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (leaf5 .parAll y2ir yz9 y2jx y2iu y14h y2it yza y2jy y2iv y14i)) (.bis 2 4 (.bis 0 3 (leaf5 .rawAll y54 y134 y2jc y2in y2jd y58 y135 y2je y2ip y2jf) (leaf5 .parAll y2ir y14h y2jx y2iu y2jh y2it y14i y2jy y2iv y2jj)) (.bis 0 4 (.bis 0 3 (leaf5 .rawAll y54 y134 y2jd y2in y11w y58 y135 y2jf y2ip y10e) (.bis 3 4 (leaf5 .parAll y2ir y14h y2jh y2iu y2iz y2it y14i y2jj y2iv y2j0) (leaf5 .rawAll y2in y134 y2jd y2iw y11w y2ip y135 y2jf y2iy y10e))) (.bis 1 4 (.bis 0 3 (leaf5 .rawAll y11w y134 y2jd y2iw y13a y10e y135 y2jf y2iy y13k) (leaf5 .parAll y2iz y14h y2jh y2iu y13f y2j0 y14i y2jj y2iv y13l)) (.bis 0 3 (leaf5 .parAll yzs y13f y2jh y2iz yzv yzw y13l y2jj y2j0 yzz) (leaf5 .parAll y2iz y13f y2jh y2iu yzv y2j0 y13l y2jj y2iv yzz)))))) (.bis 1 4 (leaf5 .parAll y2jx yz9 y1sr y2iu y14h y2jy yza y1ss y2iv y14i) (.bis 2 4 (leaf5 .parAll y2jx y14h y1sr y2iu y2hj y2jy y14i y1ss y2iv y2hk) (.bis 0 4 (leaf5 .parAll y2jx y14h y2hj y2iu y2jh y2jy y14i y2hk y2iv y2jj) (.bis 1 4 (leaf5 .parAll y2jh y14h y2hj y2iu y13f y2jj y14i y2hk y2iv y13l) (leaf5 .parAll y2jh y13f y2hj y2iu yzv y2jj y13l y2hk y2iv yzz))))))

theorem ct011yxyxlProof : Seen false ((rootSlice false true true .yxyx).lower) := by
  refine ⟨ct011yxyxl, ?_⟩
  decide +kernel

private def ct011yxyxrl : Tree :=
  (.bis 3 4 (.bis 1 3 (leaf5 .rawAll y58 yzi y1sq y2jz y2k0 ylj yzk y1sz y2k1 y2k2) (leaf5 .rawAll y58 y2jz y1sq y2im y2k0 ylj y2k1 y1sz y2j7 y2k2)) (leaf5 .rawAll y58 yzi y1sq y2k0 y135 ylj yzk y1sz y2k2 y14q))

theorem ct011yxyxrlProof : Seen false (((rootSlice false true true .yxyx).upper).sub 4 1) := by
  refine ⟨ct011yxyxrl, ?_⟩
  decide +kernel

private def ct011yxyxrrl : Tree :=
  (.bis 1 3 (.bis 0 4 (leaf5 .rawAll y58 y135 y1sq y2k0 y2ih ylj y14q y1sz y2k2 y2ij) (leaf5 .rawAll y2ih y135 y1sq y2k0 y2hi y2ij y14q y1sz y2k2 y2ik)) (.bis 0 4 (.bis 0 3 (leaf5 .rawAll y58 y2k0 y1sq y2ip y2ih ylj y2k2 y1sz y2j5 y2ij) (leaf5 .parAll y2it y2k3 y1ss y2iv y2ib y2j3 y2k4 y1t0 y2j4 y2id)) (leaf5 .parAll y2ib y2k3 y1ss y2iv y2hk y2id y2k4 y1t0 y2j4 y2if)))

theorem ct011yxyxrrlProof : Seen false ((((rootSlice false true true .yxyx).upper).sub 1 4).sub 4 2) := by
  refine ⟨ct011yxyxrrl, ?_⟩
  decide +kernel

private def ct011yxyxrrrl : Tree :=
  (.bis 1 3 (.bis 0 2 (leaf5 .rawAll y58 y135 y2ih y2k0 y10e ylj y14q y2ij y2k2 y10f) (leaf5 .parAll y2ib y14i y2hk y2k3 yzw y2id y15l y2if y2k4 y10g)) (.bis 0 3 (.bis 0 2 (leaf5 .rawAll y58 y2k0 y2ih y2ip y10e ylj y2k2 y2ij y2j5 y10f) (leaf5 .parAll y2ib y2k3 y2hk y2it yzw y2id y2k4 y2if y2j3 y10g)) (.bis 3 4 (leaf5 .rawAll y2ip y2k0 y2hi y2im y2iy y2j5 y2k2 y2ik y2j7 y2j8) (leaf5 .parAll y2it y2k3 y2hk y2j0 yzw y2j3 y2k4 y2if y2j9 y10g))))

theorem ct011yxyxrrrlProof : Seen false (((((rootSlice false true true .yxyx).upper).sub 1 4).sub 2 4).sub 4 0) := by
  refine ⟨ct011yxyxrrrl, ?_⟩
  decide +kernel

end Affine013.Cert
