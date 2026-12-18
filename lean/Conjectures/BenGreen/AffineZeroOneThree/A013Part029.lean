import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct010yxxyllrl : Tree :=
  (leaf5 .lin y1oy yxj y1p0 y5d y1oq y1p2 yxl y1p4 y5h y1ot)

theorem ct010yxxyllrlProof : Seen false (((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 4 0) := by
  refine ⟨ct010yxxyllrl, ?_⟩
  decide +kernel

private def ct010yxxyllrrl : Tree :=
  (leaf5 .lin y1oq yxj y1p0 y5d ya7 y1ot yxl y1p4 y5h yah)

theorem ct010yxxyllrrlProof : Seen false ((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 4 3) := by
  refine ⟨ct010yxxyllrrl, ?_⟩
  decide +kernel

private def ct010yxxyllrrrll : Tree :=
  (.half (.bis 1 2 (.bis 1 4 (leaf5 .lin y1oq yxj y1tm ya7 yxk y1or y1tn y1to ya8 y1tl) (.bis 2 4 (leaf5 .lin y1oq yxk y1tm ya7 y1tp y1or y1tl y1to ya8 y1tq) (leaf5 .lin y1oq yxk y1tp ya7 yae y1or y1tl y1tq ya8 yl0))) (.bis 1 2 (.bis 1 2 (.bis 1 4 (leaf5 .lin y1oq y1tm y1tr ya7 y1tp y1or y1to y1ts ya8 y1tq) (.bis 2 4 (leaf5 .lin y1oq y1tp y1tr ya7 y1tt y1or y1tq y1ts ya8 y1tu) (leaf5 .lin y1oq y1tp y1tt ya7 yae y1or y1tq y1tu ya8 yl0))) (.bis 1 4 (leaf5 .lin y1oq y1tr y1tv ya7 y1tt y1or y1ts y1tw ya8 y1tu) (leaf5 .lin y1oq y1tt y1tv ya7 yae y1or y1tu y1tw ya8 yl0))) (leaf5 .lin y1oq y1tv y1tx ya7 yae y1or y1tw y1ty ya8 yl0))) (.bis 1 4 (leaf5 .lin y1or y1tn y1ty ya8 y1tl y1ot yxl y1tz yah yxm) (.bis 2 4 (leaf5 .lin y1or y1tl y1ty ya8 y1u0 y1ot yxm y1tz yah y1u1) (leaf5 .lin y1or y1tl y1u0 ya8 yl0 y1ot yxm y1u1 yah yai))))

theorem ct010yxxyllrrrllProof : Seen false ((((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 3 4).sub 2 1).sub 2 1) := by
  refine ⟨ct010yxxyllrrrll, ?_⟩
  decide +kernel

private def ct010yxxyllrrrlr : Tree :=
  (.half (leaf5 .lin y1oq y1tx y1u2 ya7 yae y1or y1ty y1u3 ya8 yl0) (.bis 1 2 (.bis 1 2 (.bis 1 2 (.bis 1 4 (leaf5 .lin y1or y1ty y1u4 ya8 y1u0 y1ot y1tz y1u5 yah y1u1) (leaf5 .lin y1or y1u0 y1u4 ya8 yl0 y1ot y1u1 y1u5 yah yai)) (leaf5 .lin y1or y1u4 y1u6 ya8 yl0 y1ot y1u5 y1u7 yah yai)) (leaf5 .lin y1or y1u6 y1u8 ya8 yl0 y1ot y1u7 y1u9 yah yai)) (leaf5 .lin y1or y1u8 y1u3 ya8 yl0 y1ot y1u9 y1ua yah yai)))

theorem ct010yxxyllrrrlrProof : Seen false ((((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 3 4).sub 2 1).sub 1 2) := by
  refine ⟨ct010yxxyllrrrlr, ?_⟩
  decide +kernel

private def ct010yxxyllrrrr : Tree :=
  (leaf5 .lin y1oq y1u2 y1p0 ya7 yae y1ot y1ua y1p4 yah yai)

theorem ct010yxxyllrrrrProof : Seen false (((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 3 4).sub 1 2) := by
  refine ⟨ct010yxxyllrrrr, ?_⟩
  decide +kernel

private def ct010yxxylrl : Tree :=
  (.bis 0 4 (leaf5 .lin y5d yxj y1p0 yle ya7 y5h yxl y1p4 ylf yah) (.bis 1 2 (.bis 1 2 (.bis 1 4 (leaf5 .lin ya7 yxj y1tx yle yxk yah yxl y1tz ylf yxm) (.half (leaf5 .lin ya7 yxk y1tx yle yae ya8 y1tl y1ty y1ub yl0) (.bis 2 4 (leaf5 .lin ya8 y1tl y1ty y1ub y1u0 yah yxm y1tz ylf y1u1) (leaf5 .lin ya8 y1tl y1u0 y1ub yl0 yah yxm y1u1 ylf yai)))) (.bis 1 2 (.half (leaf5 .lin ya7 y1tx y1uc yle yae ya8 y1ty y1u8 y1ub yl0) (.bis 1 2 (.bis 1 2 (.bis 1 4 (leaf5 .lin ya8 y1ty y1u4 y1ub y1u0 yah y1tz y1u5 ylf y1u1) (leaf5 .lin ya8 y1u0 y1u4 y1ub yl0 yah y1u1 y1u5 ylf yai)) (leaf5 .lin ya8 y1u4 y1u6 y1ub yl0 yah y1u5 y1u7 ylf yai)) (leaf5 .lin ya8 y1u6 y1u8 y1ub yl0 yah y1u7 y1u9 ylf yai))) (leaf5 .lin ya7 y1uc y1u2 yle yae yah y1u9 y1ua ylf yai))) (leaf5 .lin ya7 y1u2 y1p0 yle yae yah y1ua y1p4 ylf yai)))

theorem ct010yxxylrlProof : Seen false ((((rootSlice false true false .yxxy).lower).sub 0 3).sub 3 0) := by
  refine ⟨ct010yxxylrl, ?_⟩
  decide +kernel

private def ct010yxxylrr : Tree :=
  (.bis 1 2 (.bis 1 2 (.bis 1 4 (leaf5 .lin yle yxj y1tx ylg yxk ylf yxl y1tz ylg yxm) (.bis 2 4 (leaf5 .lin yle yxk y1tx ylg y1ud ylf yxm y1tz ylg y1u1) (leaf5 .lin yle yxk y1ud ylg yae ylf yxm y1u1 ylg yai))) (.bis 1 2 (.bis 1 2 (.half (leaf5 .lin yle y1tx y1ue ylg yae y1ub y1ty y1u6 ylg yl0) (.bis 1 2 (.bis 1 4 (leaf5 .lin y1ub y1ty y1u4 ylg y1u0 ylf y1tz y1u5 ylg y1u1) (leaf5 .lin y1ub y1u0 y1u4 ylg yl0 ylf y1u1 y1u5 ylg yai)) (leaf5 .lin y1ub y1u4 y1u6 ylg yl0 ylf y1u5 y1u7 ylg yai))) (leaf5 .lin yle y1ue y1uc ylg yae ylf y1u7 y1u9 ylg yai)) (leaf5 .lin yle y1uc y1u2 ylg yae ylf y1u9 y1ua ylg yai))) (leaf5 .lin yle y1u2 y1p0 ylg yae ylf y1ua y1p4 ylg yai))

theorem ct010yxxylrrProof : Seen false ((((rootSlice false true false .yxxy).lower).sub 0 3).sub 0 3) := by
  refine ⟨ct010yxxylrr, ?_⟩
  decide +kernel

private def ct010yxxyrll : Tree :=
  (.bis 0 2 (leaf5 .rawAll y58 yxh y1p9 y5b y5c ylj yy3 y1pa ylm yln) (.bis 2 4 (leaf5 .rawAll y1p9 yxh y1uf y5b y1ug y1pa yy3 y1qb ylm y1uh) (leaf5 .rawAll y1p9 yxh y1ug y5b y5c y1pa yy3 y1uh ylm yln)))

theorem ct010yxxyrllProof : Seen false ((((rootSlice false true false .yxxy).upper).sub 3 0).sub 4 0) := by
  refine ⟨ct010yxxyrll, ?_⟩
  decide +kernel

end Affine013.Cert
