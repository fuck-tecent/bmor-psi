import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000xyxyrlrrrlrrrrlr : Tree :=
  (.bis 1 3 (.bis 2 4 (leaf5 .parAll yvb yuz ytq yw1 yt2 yvc yva ysh yw2 yt3) (leaf5 .parAll yvb yuz yt2 yw1 yoe yvc yva yt3 yw2 yne)) (.bis 3 4 (leaf5 .parAll yvb yw1 ytq yvh yvm yvc yw2 ysh yvi yvy) (.half (.bis 2 4 (leaf5 .parAll yvb yw1 ytq yvm yt2 yvf yw3 yuf yvp yuh) (leaf5 .parAll yvb yw1 yt2 yvm yoe yvf yw3 yuh yvp yw0)) (.bis 2 4 (leaf5 .parAll yvf yw3 yuf yvp yuh yvc yw2 ysh yvy yt3) (leaf5 .parAll yvf yw3 yuh yvp yw0 yvc yw2 yt3 yvy yne)))))

theorem ct000xyxyrlrrrlrrrrlrProof : Seen false (((((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 0 3).sub 3 1).sub 0 1) := by
  refine ⟨ct000xyxyrlrrrlrrrrlr, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrlrrrrr : Tree :=
  (.bis 3 4 (leaf5 .parAll ytv yvh ytq ytr yto ytx yvi ysh ytt yur) (.bis 0 4 (.bis 2 4 (leaf5 .parAll ytv yvh ytq yto yu1 ytx yvi ysh yur yu2) (leaf5 .rawAll yu6 yvj yu5 yw4 yu7 yub yvk yua yw5 yuc)) (.bis 1 4 (.half (.bis 1 2 (leaf5 .parAll yuq yvh yvw yto yvm yuo yvo yvx yw6 yvp) (leaf5 .recOnly yqa yvr ysp ypn yqa yvs yvv yvu yw7 yvs)) (leaf5 .parAll yuo yvo yuf yw6 yvp yup yvi ysh yur yvy)) (leaf5 .recOnly yqa yqa ysp ypn yoz yqb yqb yt0 ypp ypr))))

theorem ct000xyxyrlrrrlrrrrrProof : Seen false ((((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 0 3).sub 1 3) := by
  refine ⟨ct000xyxyrlrrrlrrrrr, ?_⟩
  decide +kernel

private def ct000xyxyrlrrrr : Tree :=
  (.bis 3 4 (.half (leaf5 .recOnly y92 y92 ysn y8z yad ypi ypi ysp yr3 yow) (leaf5 .parAll ysr ytr ytq yt1 yoa ysk ytt ysh ylt yn5)) (.half (leaf5 .recOnly y92 y92 ysn yad yov ypi ypi ysp yow yoz) (.bis 2 4 (leaf5 .parAll ysr ytr ytq yoa yt2 ysk ytt ysh yn5 yt3) (leaf5 .parAll ysr ytr yt2 yoa yoe ysk ytt yt3 yn5 yne))))

theorem ct000xyxyrlrrrrProof : Seen false (((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 1 3) := by
  refine ⟨ct000xyxyrlrrrr, ?_⟩
  decide +kernel

private def ct000xyxyrrl : Tree :=
  (.bis 1 3 (.bis 0 1 (leaf5 .parAll yhi y8 yse yhj yr7 ylt ylr ysh ynf yt3) (leaf5 .parAll y8 y2y yse yhj yr7 ylr ylp ysh ynf yt3)) (leaf5 .parAll yhi yhj yse yps yr7 ylt ynf ysh ypu yt3))

theorem ct000xyxyrrlProof : Seen false ((((rootSlice false false false .xyxy).upper).sub 0 3).sub 4 2) := by
  refine ⟨ct000xyxyrrl, ?_⟩
  decide +kernel

private def ct000xyxyrrrl : Tree :=
  (.bis 0 4 (.bis 0 1 (leaf5 .parAll yhi y8 yr7 yhj yac ylt ylr yt3 ynf yn5) (leaf5 .parAll y8 y2y yr7 yhj yac ylr ylp yt3 ynf yn5)) (.bis 1 4 (leaf5 .parAll yac y2y yr7 yhj y8n yn5 ylp yt3 ynf yn7) (.bis 3 4 (leaf5 .parAll yac y8n yr7 yhj yl9 yn5 yn7 yt3 ynf yod) (leaf5 .parAll yac y8n yr7 yl9 ynd yn5 yn7 yt3 yod yne))))

theorem ct000xyxyrrrlProof : Seen false (((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 3 1) := by
  refine ⟨ct000xyxyrrrl, ?_⟩
  decide +kernel

private def ct000xyxyrrrrl : Tree :=
  (.bis 0 3 (.bis 0 4 (leaf5 .parAll yhi ype yr7 ypf yac ylt ypg yt3 yph yn5) (.half (leaf5 .recOnly yad y92 yw8 yad yov yow ypi yt4 yow yoz) (.bis 1 4 (leaf5 .parAll yoa ypj yt2 ypk ypl yn5 ypg yt3 yph ypm) (leaf5 .recOnly yow ypn yt4 yow yoz ypo ypp yt5 ypo ypr)))) (.bis 1 4 (leaf5 .parAll ypf ype yr7 yps ypt yph ypg yt3 ypu ypm) (leaf5 .recOnly yad ypv yw8 yov yov ypo ypp yt5 ypr ypr)))

theorem ct000xyxyrrrrlProof : Seen false ((((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3).sub 1 0) := by
  refine ⟨ct000xyxyrrrrl, ?_⟩
  decide +kernel

private def ct000xyxyrrrrrl : Tree :=
  (.bis 0 1 (.half (.bis 0 4 (leaf5 .lin ypw ypx yrk ylg ypy ypz yq0 yti ylg yq2) (.bis 1 4 (leaf5 .lin ypy ypx yrk ylg yq3 yq2 yq0 yti ylg yq4) (leaf5 .lin ypy yq3 yrk ylg yai yq2 yq4 yti ylg yo9))) (.bis 0 4 (leaf5 .parAll ypj yq5 yt2 yq6 ypl ypg yq7 yt3 ypu ypm) (.bis 1 4 (leaf5 .parAll ypl yq5 yt2 yq6 yq8 ypm yq7 yt3 ypu yq9) (leaf5 .recOnly ypn yqa yt4 yoz yoz ypp yqb yt5 ypr ypr)))) (.half (.bis 0 4 (leaf5 .lin ypx yqc yrk ylg yq3 yq0 yqd yti ylg yq4) (.bis 1 4 (leaf5 .lin yq3 yqc yrk ylg yqe yq4 yqd yti ylg yqf) (leaf5 .lin yq3 yqe yrk ylg yai yq4 yqf yti ylg yo9))) (.bis 0 1 (.bis 0 4 (leaf5 .parAll yq5 yqg yt2 yq6 yq8 yq7 yqh yt3 ypu yq9) (.bis 1 4 (leaf5 .parAll yq8 yqg yt2 yq6 yqi yq9 yqh yt3 ypu yqj) (leaf5 .recOnly yqa yqk yt4 yoz yoz yqb yql yt5 ypr ypr))) (.bis 0 4 (leaf5 .rawAll yw9 ywa yui yqw ywb ywc ywd ywe yr1 ywf) (.bis 1 4 (leaf5 .rawAll ywb ywa yui yqw yqt ywf ywd ywe yr1 yqy) (leaf5 .recOnly yqk yqq yt4 yoz yoz yql ypi yt5 ypr ypr))))))

theorem ct000xyxyrrrrrlProof : Seen false (((((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3).sub 0 1).sub 1 0) := by
  refine ⟨ct000xyxyrrrrrl, ?_⟩
  decide +kernel

private def ct000xyxyrrrrrr : Tree :=
  (.bis 0 4 (leaf5 .parAll yqr yhj yr7 yps yqs yqn ynf yt3 ypu yqp) (.half (.bis 1 4 (leaf5 .lin yqe yc6 yrk ylg yjd yqf yo8 yti ylg yo7) (leaf5 .lin yqe yjd yrk ylg yai yqf yo7 yti ylg yo9)) (.bis 1 4 (leaf5 .rawAll yqt yqu yui yqw yqx yqy yqz ywe yr1 yr2) (leaf5 .recOnly yqq yox yt4 yoz yoz ypi yr3 yt5 ypr ypr))))

theorem ct000xyxyrrrrrrProof : Seen false (((((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3).sub 0 1).sub 0 1) := by
  refine ⟨ct000xyxyrrrrrr, ?_⟩
  decide +kernel

end Affine013.Cert
