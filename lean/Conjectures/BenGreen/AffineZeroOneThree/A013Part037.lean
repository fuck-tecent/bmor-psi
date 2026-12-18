import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct010yxyxlrrlllrrllr : Tree :=
  (.bis 2 3 (.bis 1 2 (.bis 1 2 (leaf5 .lin y1or y245 y247 y248 yl0 y1ot y246 y249 y24a yai) (.half (leaf5 .lin y1or y247 y24b y248 yl0 y24c y24d y24e y24f y24g) (.bis 2 4 (leaf5 .lin y24c y24d y24e y24f y24h y1ot y249 y24i y24a y24j) (leaf5 .lin y24c y24d y24h y24f y24g y1ot y249 y24j y24a yai)))) (.bis 2 3 (.half (leaf5 .lin y1or y24b y1ty y24k yl0 y24c y24e y24l y24m y24g) (.bis 2 4 (leaf5 .lin y24c y24e y24l y24m y24n y1ot y24i y1tz y24o y1u1) (.bis 3 4 (leaf5 .lin y24c y24e y24n y24m y24p y1ot y24i y1u1 y24o y24q) (.bis 1 4 (leaf5 .lin y24c y24e y24n y24p y24h y1ot y24i y1u1 y24q y24j) (leaf5 .lin y24c y24h y24n y24p y24g y1ot y24j y1u1 y24q yai))))) (.half (leaf5 .lin y1or y24b y24k y248 yl0 y24c y24e y24m y24f y24g) (.bis 2 4 (leaf5 .lin y24c y24e y24m y24f y24p y1ot y24i y24o y24a y24q) (.bis 1 4 (leaf5 .lin y24c y24e y24p y24f y24h y1ot y24i y24q y24a y24j) (leaf5 .lin y24c y24h y24p y24f y24g y1ot y24j y24q y24a yai)))))) (leaf5 .lin y1or y245 y248 y24r yl0 y1ot y246 y24a y24s yai))

theorem ct010yxyxlrrlllrrllrProof : Seen false ((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper).sub 3 1).sub 3 1).sub 1 3) := by
  refine ⟨ct010yxyxlrrlllrrllr, ?_⟩
  decide +kernel

private def ct010yxyxlrrlllrrlr : Tree :=
  (.bis 2 3 (.bis 1 2 (leaf5 .lin y1or y24r y248 y24t yl0 y1ot y24s y24a y24u yai) (.bis 2 3 (.bis 1 2 (.half (leaf5 .lin y1or y248 y24k y24v yl0 y24c y24f y24m y24w y24g) (.bis 1 2 (leaf5 .lin y24c y24f y24x y24w y24g y1ot y24a y24y y24z yai) (.bis 2 4 (leaf5 .lin y24c y24x y24m y24w y24p y1ot y24y y24o y24z y24q) (leaf5 .lin y24c y24x y24p y24w y24g y1ot y24y y24q y24z yai)))) (.half (leaf5 .lin y1or y24k y1ty y24v yl0 y24c y24m y24l y24w y24g) (.bis 2 3 (.bis 2 4 (leaf5 .lin y24c y24m y24l y250 y24n y1ot y24o y1tz y251 y1u1) (.bis 3 4 (leaf5 .lin y24c y24m y24n y250 y252 y1ot y24o y1u1 y251 y253) (.bis 1 4 (leaf5 .lin y24c y24m y24n y252 y24p y1ot y24o y1u1 y253 y24q) (leaf5 .lin y24c y24p y24n y252 y24g y1ot y24q y1u1 y253 yai)))) (.bis 2 4 (leaf5 .lin y24c y24m y250 y24w y252 y1ot y24o y251 y24z y253) (.bis 1 4 (leaf5 .lin y24c y24m y252 y24w y24p y1ot y24o y253 y24z y24q) (leaf5 .lin y24c y24p y252 y24w y24g y1ot y24q y253 y24z yai)))))) (leaf5 .lin y1or y248 y24v y24t yl0 y1ot y24a y24z y24u yai))) (leaf5 .lin y1or y24r y24t y254 yl0 y1ot y24s y24u y255 yai))

theorem ct010yxyxlrrlllrrlrProof : Seen false (((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper).sub 3 1).sub 1 3) := by
  refine ⟨ct010yxyxlrrlllrrlr, ?_⟩
  decide +kernel

private def ct010yxyxlrrlllrrr : Tree :=
  (.bis 2 3 (.bis 1 2 (leaf5 .lin y1or y254 y24t y256 yl0 y1ot y255 y24u y257 yai) (.bis 2 3 (.bis 1 2 (leaf5 .lin y1or y24t y24v y258 yl0 y1ot y24u y24z y259 yai) (.bis 2 3 (.half (leaf5 .lin y1or y24v y1ty y25a yl0 y24c y24w y24l y25b y24g) (.bis 1 2 (.bis 2 4 (leaf5 .lin y24c y24w y250 y25b y252 y1ot y24z y251 y25c y253) (leaf5 .lin y24c y24w y252 y25b y24g y1ot y24z y253 y25c yai)) (.bis 2 3 (.bis 2 4 (leaf5 .lin y24c y250 y24l y25d y24n y1ot y251 y1tz y25e y1u1) (.bis 3 4 (leaf5 .lin y24c y250 y24n y25d y25f y1ot y251 y1u1 y25e y25g) (.bis 1 4 (leaf5 .lin y24c y250 y24n y25f y252 y1ot y251 y1u1 y25g y253) (leaf5 .lin y24c y252 y24n y25f y24g y1ot y253 y1u1 y25g yai)))) (.bis 2 4 (leaf5 .lin y24c y250 y25d y25b y25f y1ot y251 y25e y25c y25g) (.bis 1 4 (leaf5 .lin y24c y250 y25f y25b y252 y1ot y251 y25g y25c y253) (leaf5 .lin y24c y252 y25f y25b y24g y1ot y253 y25g y25c yai)))))) (leaf5 .lin y1or y24v y25a y258 yl0 y1ot y24z y25c y259 yai))) (leaf5 .lin y1or y24t y258 y256 yl0 y1ot y24u y259 y257 yai))) (leaf5 .lin y1or y254 y256 y244 yl0 y1ot y255 y257 y25h yai))

theorem ct010yxyxlrrlllrrrProof : Seen false ((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper).sub 1 3) := by
  refine ⟨ct010yxyxlrrlllrrr, ?_⟩
  decide +kernel

private def ct010yxyxlrrllr : Tree :=
  (.bis 1 2 (.half (leaf5 .lin y1oq y1tx y1uc y243 yae y1or y1ty y1u8 y244 yl0) (.bis 1 3 (.bis 1 2 (.bis 1 3 (.bis 1 2 (.bis 1 3 (.bis 1 4 (leaf5 .lin y1or y1ty y1u4 y25a y1u0 y1ot y1tz y1u5 y25c y1u1) (leaf5 .lin y1or y1u0 y1u4 y25a yl0 y1ot y1u1 y1u5 y25c yai)) (leaf5 .lin y1or y25a y1u4 y258 yl0 y1ot y25c y1u5 y259 yai)) (leaf5 .lin y1or y1u4 y1u6 y258 yl0 y1ot y1u5 y1u7 y259 yai)) (leaf5 .lin y1or y258 y1u6 y256 yl0 y1ot y259 y1u7 y257 yai)) (leaf5 .lin y1or y1u6 y1u8 y256 yl0 y1ot y1u7 y1u9 y257 yai)) (leaf5 .lin y1or y256 y1u8 y244 yl0 y1ot y257 y1u9 y25h yai))) (leaf5 .lin y1oq y1uc y1u2 y243 yae y1ot y1u9 y1ua y25h yai))

theorem ct010yxyxlrrllrProof : Seen false (((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 1 2) := by
  refine ⟨ct010yxyxlrrllr, ?_⟩
  decide +kernel

private def ct010yxyxlrrlr : Tree :=
  (leaf5 .lin y1oq y243 y1u2 y1sw yae y1ot y25h y1ua y1sy yai)

theorem ct010yxyxlrrlrProof : Seen false ((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 1 3) := by
  refine ⟨ct010yxyxlrrlr, ?_⟩
  decide +kernel

private def ct010yxyxlrrr : Tree :=
  (leaf5 .lin y1oq y1u2 y1p0 y1sw yae y1ot y1ua y1p4 y1sy yai)

theorem ct010yxyxlrrrProof : Seen false (((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 1 2) := by
  refine ⟨ct010yxyxlrrr, ?_⟩
  decide +kernel

private def ct010yxyxrl : Tree :=
  (.bis 0 2 (leaf5 .parAll y5 yya y1oj y1ss y9 yz2 yyc y1pb y1t0 yls) (.bis 2 4 (leaf5 .parAll y1oj yya y1pl y1ss y25i y1pb yyc y1pm y1t0 y1xz) (leaf5 .parAll y1oj yya y25i y1ss y9 y1pb yyc y1xz y1t0 yls)))

theorem ct010yxyxrlProof : Seen false (((rootSlice false true false .yxyx).upper).sub 4 0) := by
  refine ⟨ct010yxyxrl, ?_⟩
  decide +kernel

private def ct010yxyxrrllll : Tree :=
  (.bis 1 4 (leaf5 .rawAll y5c yxh y1ui y25j yxi yln yy3 y1uj y25k yyz) (.half (.bis 2 4 (leaf5 .lin y5i yxm y1tz y240 y1u1 y1ux yyk y25l y25m y1uo) (.bis 3 4 (leaf5 .lin y5i yxm y1u1 y240 y242 y1ux yyk y1uo y25m y25n) (.bis 1 4 (leaf5 .rawAll y5c yxi y1uk y25o y25p y14x y25q y1v2 y25r y25s) (leaf5 .parAll y9 y21n y1um y25t ynd yn2 y25u y1un y25v yoe)))) (.bis 2 4 (leaf5 .rawAll y14x y25q y25w y25x y1v2 yln yyz y1uj y25k y1ul) (.bis 3 4 (leaf5 .rawAll y14x y25q y1v2 y25x y25r yln yyz y1ul y25k y25y) (leaf5 .parAll yn2 yyn y1un y25v yoe yls yyo y25z y260 yne)))))

theorem ct010yxyxrrllllProof : Seen false (((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1) := by
  refine ⟨ct010yxyxrrllll, ?_⟩
  decide +kernel

end Affine013.Cert
