import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct010yyxxrl : Tree :=
  (leaf5 .parAll y5 yya yza y1ss y9 yz2 yyc yzh y1t0 yls)

theorem ct010yyxxrlProof : Seen false (((rootSlice false true false .yyxx).upper).sub 4 0) := by
  refine ⟨ct010yyxxrl, ?_⟩
  decide +kernel

private def ct010yyxxrrll : Tree :=
  (.bis 1 4 (leaf5 .rawAll y5c yxh yzi y25j yxi yln yy3 yzk y25k yyz) (.bis 2 4 (leaf5 .rawAll y5c yxi yzi y25j yzj yln yyz yzk y25k yzl) (.bis 3 4 (leaf5 .rawAll y5c yxi yzj y25j y25o yln yyz yzl y25k y25y) (.half (.bis 1 4 (leaf5 .rawAll y5c yxi yzj y25o y25p y14x y25q y2e5 y25r y25s) (leaf5 .parAll y9 y21n y15i y25t ynd yn2 y25u y2e6 y25v yoe)) (leaf5 .parAll yn2 yyn y2e6 y25v yoe yls yyo y15j y260 yne)))))

theorem ct010yyxxrrllProof : Seen false (((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 3 1) := by
  refine ⟨ct010yyxxrrll, ?_⟩
  decide +kernel

private def ct010yyxxrrlrl : Tree :=
  (.bis 2 4 (leaf5 .rawAll y5c y25j yzi y2e7 yzj yln y25k yzk y2e8 yzl) (.bis 1 4 (leaf5 .rawAll y5c y25j yzj y2e7 y25o yln y25k yzl y2e8 y25y) (.half (.bis 3 4 (leaf5 .lin y5i y242 yze y2e9 y2ea y1ux y25n y2eb y2ec y2ed) (leaf5 .parAll y9 y25t y15i y2ee ynd yn2 y25v y2e6 y2ef yoe)) (leaf5 .parAll yn2 y25v y2e6 y2eg yoe yls y260 y15j y2eh yne))))

theorem ct010yyxxrrlrlProof : Seen false ((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 3 2) := by
  refine ⟨ct010yyxxrrlrl, ?_⟩
  decide +kernel

private def ct010yyxxrrlrrl : Tree :=
  (.bis 1 4 (leaf5 .rawAll y5c y25j y2e7 y2ei y25o yln y25k y2e8 y276 y25y) (.half (.bis 2 3 (.bis 3 4 (leaf5 .lin y5i y242 y2e9 y2ej y2ek y1ux y25n y2ec y2el y2em) (.bis 2 4 (leaf5 .lin y5i y242 y2e9 y2ek y2ea y1ux y25n y2ec y2em y2ed) (leaf5 .parAll y9 y25t y2ee y2en ynd yn2 y25v y2ef y2eo yoe))) (.bis 2 3 (.bis 3 4 (leaf5 .lin y5i y242 y2ej y2ep y2eq y1ux y25n y2el y2er y2es) (.bis 2 4 (leaf5 .lin y5i y242 y2ej y2eq y2ek y1ux y25n y2el y2es y2em) (leaf5 .parAll y9 y25t y2en y2et ynd yn2 y25v y2eo y2eu yoe))) (.bis 2 3 (.bis 3 4 (leaf5 .lin y5i y242 y2ep y2ev y2ew y1ux y25n y2er y2ex y2ey) (.bis 2 4 (leaf5 .lin y5i y242 y2ep y2ew y2eq y1ux y25n y2er y2ey y2es) (leaf5 .parAll y9 y25t y2et y2ez ynd yn2 y25v y2eu y2f0 yoe))) (.bis 2 4 (leaf5 .lin y5i y242 y2ev y255 y2ew y1ux y25n y2ex y26x y2ey) (.bis 3 4 (leaf5 .lin y5i y242 y2ew y255 y26y y1ux y25n y2ey y26x y273) (leaf5 .parAll y9 y25t y2ez y271 ynd yn2 y25v y2f0 y274 yoe)))))) (.bis 3 4 (leaf5 .rawAll y14x y25r y2f1 y275 y277 yln y25y y2e8 y276 y278) (leaf5 .parAll yn2 y25v y2eg y274 yoe yls y260 y2eh y279 yne))))

theorem ct010yyxxrrlrrlProof : Seen false (((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 3 1) := by
  refine ⟨ct010yyxxrrlrrl, ?_⟩
  decide +kernel

private def ct010yyxxrrlrrrllll : Tree :=
  (.bis 1 2 (.bis 2 4 (leaf5 .lin y5i y255 y2ev y2f2 y2ew y1ux y26x y2ex y2f3 y2ey) (.bis 1 4 (leaf5 .lin y5i y255 y2ew y2f2 y26y y1ux y26x y2ey y2f3 y273) (.bis 3 4 (leaf5 .lin y5i y26y y2ew y2f2 y2f4 y1ux y273 y2ey y2f3 y2f5) (leaf5 .parAll y9 y271 y2ez y2f6 ynd yn2 y274 y2f0 y2f7 yoe)))) (.bis 2 3 (.bis 1 4 (leaf5 .lin y5i y2ev y2ep y2f8 y2ew y1ux y2ex y2er y2f9 y2ey) (.bis 2 4 (leaf5 .lin y5i y2ew y2ep y2f8 y2eq y1ux y2ey y2er y2f9 y2es) (.half (.bis 3 4 (leaf5 .lin y5i y2ew y2eq y2f8 y2fa y26l y2fb y2fc y2fd y2fe) (leaf5 .parAll y9 y2ez y2et y2ff ynd y26r y2fg y2fh y2fi y26v)) (.bis 3 4 (leaf5 .lin y26l y2fb y2fc y2fd y2fe y1ux y2ey y2es y2f9 y2fj) (leaf5 .parAll y26r y2fg y2fh y2fi y26v yn2 y2f0 y2eu y2fk yoe))))) (.bis 1 4 (leaf5 .lin y5i y2ev y2f8 y2f2 y2ew y1ux y2ex y2f9 y2f3 y2ey) (.bis 2 4 (leaf5 .lin y5i y2ew y2f8 y2f2 y2fa y1ux y2ey y2f9 y2f3 y2fj) (.half (.bis 3 4 (leaf5 .lin y5i y2ew y2fa y2f2 y2f4 y26l y2fb y2fe y2fl y2fm) (leaf5 .parAll y9 y2ez y2ff y2f6 ynd y26r y2fg y2fi y2fn y26v)) (leaf5 .parAll y26r y2fg y2fi y2fo y26v yn2 y2f0 y2fk y2fp yoe))))))

theorem ct010yyxxrrlrrrllllProof : Seen false (((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 2 1).sub 2 1) := by
  refine ⟨ct010yyxxrrlrrrllll, ?_⟩
  decide +kernel

private def ct010yyxxrrlrrrlllr : Tree :=
  (.bis 2 3 (.bis 1 4 (leaf5 .lin y5i y2ep y2ej y2fq y2eq y1ux y2er y2el y2fr y2es) (.bis 2 4 (leaf5 .lin y5i y2eq y2ej y2fq y2ek y1ux y2es y2el y2fr y2em) (.bis 3 4 (leaf5 .lin y5i y2eq y2ek y2fq y2fs y1ux y2es y2em y2fr y2ft) (leaf5 .parAll y9 y2et y2en y2fu ynd yn2 y2eu y2eo y2fv yoe)))) (.bis 1 3 (.bis 1 4 (leaf5 .lin y5i y2ep y2fq y2f8 y2eq y1ux y2er y2fr y2f9 y2es) (.bis 2 4 (leaf5 .lin y5i y2eq y2fq y2f8 y2fs y1ux y2es y2fr y2f9 y2ft) (.half (.bis 3 4 (leaf5 .lin y5i y2eq y2fs y2f8 y2fa y26l y2fc y2fw y2fd y2fe) (leaf5 .parAll y9 y2et y2fu y2ff ynd y26r y2fh y2fx y2fi y26v)) (.bis 3 4 (leaf5 .lin y26l y2fc y2fw y2fd y2fe y1ux y2es y2ft y2f9 y2fj) (leaf5 .parAll y26r y2fh y2fx y2fi y26v yn2 y2eu y2fv y2fk yoe))))) (.bis 2 4 (leaf5 .lin y5i y2f8 y2fq y2f2 y2fs y1ux y2f9 y2fr y2f3 y2ft) (.bis 1 4 (leaf5 .lin y5i y2f8 y2fs y2f2 y2fa y1ux y2f9 y2ft y2f3 y2fj) (.half (.bis 3 4 (leaf5 .lin y5i y2fa y2fs y2f2 y2f4 y26l y2fe y2fw y2fl y2fm) (leaf5 .parAll y9 y2ff y2fu y2f6 ynd y26r y2fi y2fx y2fn y26v)) (leaf5 .parAll y26r y2fi y2fx y2fo y26v yn2 y2fk y2fv y2fp yoe))))))

theorem ct010yyxxrrlrrrlllrProof : Seen false (((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 2 1).sub 1 2) := by
  refine ⟨ct010yyxxrrlrrrlllr, ?_⟩
  decide +kernel

private def ct010yyxxrrlrrrllrl : Tree :=
  (.bis 1 4 (leaf5 .lin y5i y2ej y2e9 y2fy y2ek y1ux y2el y2ec y2fz y2em) (.bis 2 4 (leaf5 .lin y5i y2ek y2e9 y2fy y2ea y1ux y2em y2ec y2fz y2ed) (.bis 3 4 (leaf5 .lin y5i y2ek y2ea y2fy y2g0 y1ux y2em y2ed y2fz y2g1) (leaf5 .parAll y9 y2en y2ee y2g2 ynd yn2 y2eo y2ef y2g3 yoe))))

theorem ct010yyxxrrlrrrllrlProof : Seen false (((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 1 2).sub 3 2) := by
  refine ⟨ct010yyxxrrlrrrllrl, ?_⟩
  decide +kernel

private def ct010yyxxrrlrrrllrr : Tree :=
  (.bis 1 3 (.bis 1 4 (leaf5 .lin y5i y2ej y2fy y2fq y2ek y1ux y2el y2fz y2fr y2em) (.bis 3 4 (leaf5 .lin y5i y2ek y2fy y2fq y2fs y1ux y2em y2fz y2fr y2ft) (.bis 2 4 (leaf5 .lin y5i y2ek y2fy y2fs y2g0 y1ux y2em y2fz y2ft y2g1) (leaf5 .parAll y9 y2en y2g2 y2fu ynd yn2 y2eo y2g3 y2fv yoe)))) (.bis 2 3 (.bis 1 4 (leaf5 .lin y5i y2fq y2fy y2g4 y2fs y1ux y2fr y2fz y2g5 y2ft) (.bis 2 4 (leaf5 .lin y5i y2fs y2fy y2g4 y2g0 y1ux y2ft y2fz y2g5 y2g1) (.half (.bis 3 4 (leaf5 .lin y5i y2fs y2g0 y2g4 y2g6 y26l y2fw y2g7 y2g8 y2g9) (leaf5 .parAll y9 y2fu y2g2 y2ga ynd y26r y2fx y2gb y2gc y26v)) (leaf5 .half y2gd y2ge y2gf y2gg y2gh y2gi y2gj y2gk y2gl y2gm)))) (.bis 1 4 (leaf5 .lin y5i y2fq y2g4 y2f2 y2fs y1ux y2fr y2g5 y2f3 y2ft) (.bis 2 4 (leaf5 .lin y5i y2fs y2g4 y2f2 y2g6 y1ux y2ft y2g5 y2f3 y2gn) (.half (.bis 3 4 (leaf5 .lin y5i y2fs y2g6 y2f2 y2f4 y26l y2fw y2g9 y2fl y2fm) (leaf5 .parAll y9 y2fu y2ga y2f6 ynd y26r y2fx y2gc y2fn y26v)) (leaf5 .parAll y26r y2fx y2gc y2fo y26v yn2 y2fv y2go y2fp yoe))))))

theorem ct010yyxxrrlrrrllrrProof : Seen false (((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 1 2).sub 2 3) := by
  refine ⟨ct010yyxxrrlrrrllrr, ?_⟩
  decide +kernel

end Affine013.Cert
