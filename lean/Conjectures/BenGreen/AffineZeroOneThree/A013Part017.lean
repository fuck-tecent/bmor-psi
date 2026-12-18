import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct001yxyxrll : Tree :=
  (.bis 1 4 (leaf5 .rawAll y58 yzi yzm y15o y135 ylj yzk yzn y15p y14q) (.bis 0 4 (leaf5 .rawAll y58 y135 yzm y15o y10e ylj y14q yzn y15p y10f) (.bis 2 4 (leaf5 .rawAll y10e y135 yzm y15o y14r y10f y14q yzn y15p y14s) (.bis 3 4 (leaf5 .rawAll y10e y135 y14r y15o y15q y10f y14q y14s y15p y15r) (.half (.bis 1 4 (leaf5 .rawAll y10e y135 y14r y15q y13k y14u y15s y14w y15t y14v) (.bis 2 4 (leaf5 .parAll yzw y13l y14z y15u y150 y10u y151 y152 y15v y153) (.bis 0 4 (leaf5 .parAll yzw y13l y150 y15u y12k y10u y151 y153 y15v y10y) (leaf5 .parAll y12k y13l y150 y15u yzz y10y y151 y153 y15v y110)))) (.bis 1 4 (leaf5 .rawAll y14u y15s y14w y15t y14v y10f y14q y14s y15r y14t) (.bis 0 4 (leaf5 .parAll y10u y151 y152 y15v y10y y10g y159 y15a y15w y10z) (leaf5 .parAll y10y y151 y152 y15v y110 y10z y159 y15a y15w y111))))))))

theorem ct001yxyxrllProof : Seen false ((((rootSlice false false true .yxyx).upper).sub 3 1).sub 2 1) := by
  refine ⟨ct001yxyxrll, ?_⟩
  decide +kernel

private def ct001yxyxrlr : Tree :=
  (.bis 2 4 (leaf5 .split y11o y15b y12c y15x y11p y12d y15c y12f y15y y12h) (.bis 0 4 (leaf5 .split y11o y15b y11p y15x yzp y12d y15c y12h y15y y12j) (.bis 1 4 (leaf5 .parAll yzw y15d y11h y15z y14z y10g y15e y12i y160 y15a) (.bis 3 4 (leaf5 .parAll yzw y14z y11h y15z y15u y10g y15a y12i y160 y15w) (.half (.bis 1 4 (leaf5 .parAll yzw y14z y11h y15u y150 y10u y152 y15f y15v y153) (.bis 0 4 (leaf5 .parAll yzw y150 y11h y15u y12k y10u y153 y15f y15v y10y) (leaf5 .parAll y12k y150 y11h y15u yzz y10y y153 y15f y15v y110))) (.bis 0 4 (leaf5 .parAll y10u y152 y15f y15v y10y y10g y15a y12i y15w y10z) (leaf5 .parAll y10y y152 y15f y15v y110 y10z y15a y12i y15w y111)))))))

theorem ct001yxyxrlrProof : Seen false ((((rootSlice false false true .yxyx).upper).sub 3 1).sub 1 2) := by
  refine ⟨ct001yxyxrlr, ?_⟩
  decide +kernel

private def ct001yxyxrr : Tree :=
  (.bis 2 4 (.bis 0 3 (leaf5 .split y11o y15x y12c y12q y11p y12d y15y y12f y12x y12h) (leaf5 .rawAll y12m y15o ywp y12o y117 y12y y15p ywz y12z y130)) (.bis 0 4 (.bis 0 3 (leaf5 .split y11o y15x y11p y12q yzp y12d y15y y12h y12x y12j) (leaf5 .parAll y12t y15z y11h y12u yzw y132 y160 y12i y131 y10g)) (.bis 1 4 (leaf5 .parAll yzw y15z y11h y12u y15u y10g y160 y12i y131 y15w) (.bis 0 4 (leaf5 .parAll yzw y15u y11h y12u y12k y10g y15w y12i y131 y10z) (leaf5 .parAll y12k y15u y11h y12u yzz y10z y15w y12i y131 y111)))))

theorem ct001yxyxrrProof : Seen false (((rootSlice false false true .yxyx).upper).sub 1 3) := by
  refine ⟨ct001yxyxrr, ?_⟩
  decide +kernel

private def ct001yyxxl : Tree :=
  (.bis 1 4 (.bis 1 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (.bis 0 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (leaf5 .rawAll y12l y15n y161 y12n y134 y12m y15o y162 y12o y135))) (.bis 0 4 (.bis 0 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (leaf5 .rawAll y12l y134 y161 y12n y11w y12m y135 y162 y12o y10e)) (.bis 2 4 (leaf5 .rawAll y11w y134 y161 y12n y12n y10e y135 y162 y12o y12o) (.bis 1 4 (leaf5 .rawAll y11w y134 y12n y12n y13a y10e y135 y12o y12o y13k) (leaf5 .parAll yzs y13f y163 y12s yzv yzw y13l y164 y12u yzz)))))

theorem ct001yyxxlProof : Seen false ((rootSlice false false true .yyxx).lower) := by
  refine ⟨ct001yyxxl, ?_⟩
  decide +kernel

private def ct001yyxxrl : Tree :=
  (.bis 1 4 (leaf5 .rawAll y58 yzi y162 y15o y135 ylj yzk y165 y15p y14q) (.bis 0 4 (leaf5 .rawAll y58 y135 y162 y15o y10e ylj y14q y165 y15p y10f) (.bis 3 4 (leaf5 .rawAll y10e y135 y162 y15o y15q y10f y14q y165 y15p y15r) (.bis 2 4 (leaf5 .rawAll y10e y135 y162 y15q y12o y10f y14q y165 y15r y166) (.bis 0 4 (leaf5 .parAll yzw y14i y164 y15u y12k y10g y15l y167 y15w y10z) (.half (.bis 1 4 (leaf5 .parAll y12k y14i y164 y15u y13l y10y y168 y169 y15v y151) (leaf5 .parAll y12k y13l y164 y15u yzz y10y y151 y169 y15v y110)) (.bis 1 4 (leaf5 .parAll y10y y168 y169 y15v y151 y10z y15l y167 y15w y159) (.bis 2 4 (leaf5 .parAll y10y y151 y169 y15v y16a y10z y159 y167 y15w y16b) (leaf5 .parAll y10y y151 y16a y15v y110 y10z y159 y16b y15w y111)))))))))

theorem ct001yyxxrlProof : Seen false (((rootSlice false false true .yyxx).upper).sub 3 1) := by
  refine ⟨ct001yyxxrl, ?_⟩
  decide +kernel

private def ct001yyxxrr : Tree :=
  (.bis 0 4 (.bis 0 3 (leaf5 .raw 0 0 0 0 0 0 0 0 0 0) (leaf5 .rawAll y12m y15o y162 y12o y10e y12y y15p y165 y12z y10f)) (.bis 1 4 (leaf5 .rawAll y10e y15o y162 y12o y15q y10f y15p y165 y12z y15r) (.bis 2 4 (leaf5 .rawAll y10e y15q y162 y12o y12o y10f y15r y165 y12z y166) (.bis 1 4 (leaf5 .parAll yzw y15u y164 y12u y16c y10g y15w y167 y131 y16d) (.bis 0 4 (leaf5 .parAll yzw y16c y164 y12u y12k y10g y16d y167 y131 y10z) (.half (leaf5 .parAll y12k y16c y164 y12u yzz y10y y16e y169 y16f y110) (.bis 2 4 (leaf5 .parAll y10y y16e y169 y16f y16a y10z y16d y167 y131 y16b) (leaf5 .parAll y10y y16e y16a y16f y110 y10z y16d y16b y131 y111))))))))

theorem ct001yyxxrrProof : Seen false (((rootSlice false false true .yyxx).upper).sub 1 3) := by
  refine ⟨ct001yyxxrr, ?_⟩
  decide +kernel

private def ct010xxyylllllll : Tree :=
  (leaf5 .raw 0 0 0 0 0 0 0 0 0 0)

theorem ct010xxyylllllllProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 3 0) := by
  refine ⟨ct010xxyylllllll, ?_⟩
  decide +kernel

private def ct010xxyyllllllrll : Tree :=
  (leaf5 .half y16g y16h y16i y4b y2t y16j y16k y16l y4e y2v)

theorem ct010xxyyllllllrllProof : Seen false ((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3).lower).sub 2 1) := by
  refine ⟨ct010xxyyllllllrll, ?_⟩
  decide +kernel

end Affine013.Cert
