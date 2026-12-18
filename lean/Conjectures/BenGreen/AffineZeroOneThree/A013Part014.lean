import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct001xxyyrlrlllr : Tree :=
  (.half (.bis 0 2 (leaf5 .parAll ylu y1l ylv y1o y10h ylx ym4 yly ym0 y10w) (.bis 1 2 (leaf5 .parAll ylv y1l ym5 y1o y10h yly ym4 ym6 ym0 y10w) (leaf5 .parAll ylv ym5 y5y y1o y10h yly ym6 ym2 ym0 y10w))) (.bis 1 2 (leaf5 .parAll ylx ym4 ym6 ym0 y10w ymj yml ymm yma y10i) (.bis 0 2 (leaf5 .parAll ylx ym6 yly ym0 y10w ymj ymm ymk yma y10i) (leaf5 .parAll yly ym6 ym2 ym0 y10w ymk ymm ymd yma y10i))))

theorem ct001xxyyrlrlllrProof : Seen false ((((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 1 0).sub 3 2).sub 0 1) := by
  refine ⟨ct001xxyyrlrlllr, ?_⟩
  decide +kernel

private def ct001xxyyrlrllr : Tree :=
  (leaf5 .parAll y7 y1l y1o y9 y10h ylq yml yma yls y10i)

theorem ct001xxyyrlrllrProof : Seen false (((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 1 0).sub 2 3) := by
  refine ⟨ct001xxyyrlrllr, ?_⟩
  decide +kernel

private def ct001xxyyrlrlr : Tree :=
  (.bis 2 3 (.bis 0 2 (leaf5 .parAll y1l y2y ym5 y1o y10h yml ylp ymm yma y10i) (.half (leaf5 .parAll ym5 y2y y5y y1o y10h ym6 ymn ym2 ym0 y10w) (leaf5 .parAll ym6 ymn ym2 ym0 y10w ymm ylp ymd yma y10i))) (leaf5 .parAll y1l y2y y1o y9 y10h yml ylp yma yls y10i))

theorem ct001xxyyrlrlrProof : Seen false ((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 0 1) := by
  refine ⟨ct001xxyyrlrlr, ?_⟩
  decide +kernel

private def ct001xxyyrlrr : Tree :=
  (.bis 3 4 (.bis 2 3 (.bis 1 2 (leaf5 .parAll y10h y2y y10d y1o yzy y10i ylp y112 yma y10j) (leaf5 .parAll y10h y10d y5y y1o yzy y10i y112 ymd yma y10j)) (leaf5 .parAll y10h y2y y1o y9 yzy y10i ylp yma yls y10j)) (.bis 1 2 (leaf5 .parAll y10h y2y y10d yzy yzz y10i ylp y112 y10j y111) (leaf5 .parAll y10h y10d y5y yzy yzz y10i y112 ymd y10j y111)))

theorem ct001xxyyrlrrProof : Seen false (((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 0 4) := by
  refine ⟨ct001xxyyrlrr, ?_⟩
  decide +kernel

private def ct001xxyyrr : Tree :=
  (.bis 1 3 (.bis 0 4 (.bis 0 2 (leaf5 .parAll y9 y2y y1o y8n yzy yls ylp yma yn7 y10j) (.bis 2 3 (.bis 1 2 (leaf5 .parAll y1o y2y y10d yn8 yzy yma ylp y112 y113 y10j) (leaf5 .parAll y1o y10d y5y yn8 yzy yma y112 ymd y113 y10j)) (leaf5 .parAll y1o y2y yn8 y8n yzy yma ylp y113 yn7 y10j))) (.bis 2 3 (.bis 1 2 (leaf5 .parAll yzy y2y y10d yn8 yzz y10j ylp y112 y113 y111) (leaf5 .parAll yzy y10d y5y yn8 yzz y10j y112 ymd y113 y111)) (leaf5 .parAll yzy y2y yn8 y8n yzz y10j ylp y113 yn7 y111))) (.bis 3 4 (.bis 2 3 (.bis 0 2 (leaf5 .parAll y9 y8n y1o y5q y10b yls yn7 yma ync y114) (.bis 1 2 (leaf5 .parAll y1o y8n yn8 y5q y10b yma yn7 y113 ync y114) (leaf5 .parAll y1o yn8 y5y y5q y10b yma y113 ymd ync y114))) (leaf5 .parAll y9 y8n y5q ynd y10b yls yn7 ync yne y114)) (.bis 0 4 (.bis 0 2 (leaf5 .parAll y9 y8n y1o y10b yzy yls yn7 yma y114 y10j) (.bis 1 2 (leaf5 .parAll y1o y8n yn8 y10b yzy yma yn7 y113 y114 y10j) (leaf5 .parAll y1o yn8 y5y y10b yzy yma y113 ymd y114 y10j))) (.bis 1 2 (leaf5 .parAll yzy y8n yn8 y10b yzz y10j yn7 y113 y114 y111) (leaf5 .parAll yzy yn8 y5y y10b yzz y10j y113 ymd y114 y111)))))

theorem ct001xxyyrrProof : Seen false (((rootSlice false false true .xxyy).upper).sub 0 3) := by
  refine ⟨ct001xxyyrr, ?_⟩
  decide +kernel

private def ct001xyxyll : Tree :=
  (.bis 1 3 (.bis 0 1 (leaf5 .rawAll y54 y115 ywl ywt y116 y58 ylh ywp ywv y117) (leaf5 .rawAll y115 y118 ywl ywt y116 ylh y119 ywp ywv y117)) (.bis 0 3 (leaf5 .rawAll y54 ywt ywl y57 y116 y58 ywv ywp y5c y117) (.bis 0 3 (leaf5 .lin y42 y9f ywr y9y y11a y5i y9k yws yaf y11b) (leaf5 .lin y9y y9f ywr yae y11a yaf y9k yws yai y11b))))

theorem ct001xyxyllProof : Seen false (((rootSlice false false true .xyxy).lower).sub 4 2) := by
  refine ⟨ct001xyxyll, ?_⟩
  decide +kernel

private def ct001xyxylrl : Tree :=
  (.bis 1 3 (.bis 0 4 (.bis 0 1 (leaf5 .rawAll y54 y115 y116 ywt y11c y58 ylh y117 ywv y11d) (leaf5 .rawAll y115 y118 y116 ywt y11c ylh y119 y117 ywv y11d)) (leaf5 .parAll y11e y5l y11f y8m y10a y11g y2y y11h y8n y10b)) (.bis 0 3 (.bis 0 4 (leaf5 .rawAll y54 ywt y116 y57 y11c y58 ywv y117 y5c y11d) (leaf5 .parAll y11e y8m y11f y4 y10a y11g y8n y11h y9 y10b)) (.bis 0 3 (leaf5 .parAll y4 y8m y11f yry y10a y9 y8n y11h ya4 y10b) (leaf5 .lin y9y y9f y11a yae y9w yaf y9k y11b yai yag))))

theorem ct001xyxylrlProof : Seen false ((((rootSlice false false true .xyxy).lower).sub 2 4).sub 4 3) := by
  refine ⟨ct001xyxylrl, ?_⟩
  decide +kernel

private def ct001xyxylrr : Tree :=
  (.bis 0 3 (.bis 3 4 (.bis 0 1 (leaf5 .parAll y0 y1 y11f y11e y11i y5 y6 y11h y11g y11j) (leaf5 .parAll y1 y5l y11f y11e y11i y6 y2y y11h y11g y11j)) (.bis 2 4 (.bis 0 1 (leaf5 .split y11k ya y11l y11m y11n y11o yf y11p y11q y11r) (leaf5 .parAll y1 y5l y11f y11i y11s y6 y2y y11h y11j y11t)) (.bis 0 4 (.half (.bis 0 1 (leaf5 .rawAll y54 y115 y11u y11v y11w y11x y11y y11z y120 y121) (leaf5 .parAll y1 y5l y11s y11i yzs y122 y2w y123 y124 y125)) (.bis 0 1 (leaf5 .split y126 y127 y128 y129 y12a y11o yf y11r y11q yzp) (leaf5 .parAll y122 y2w y123 y124 y125 y6 y2y y11t y11j yzw))) (.half (leaf5 .parAll yzs y5l y11s y11i yzv y125 y2w y123 y124 y12b) (leaf5 .parAll y125 y2w y123 y124 y12b yzw y2y y11t y11j yzz))))) (.bis 0 4 (leaf5 .parAll y11e y5l y11f y10a y11i y11g y2y y11h y10b y11j) (leaf5 .parAll y11i y5l y11f y10a yzv y11j y2y y11h y10b yzz)))

theorem ct001xyxylrrProof : Seen false ((((rootSlice false false true .xyxy).lower).sub 2 4).sub 3 4) := by
  refine ⟨ct001xyxylrr, ?_⟩
  decide +kernel

end Affine013.Cert
