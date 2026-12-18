import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000xxyylrrlrll : Tree :=
  (.half (.bis 2 4 (.bis 1 2 (.bis 2 4 (leaf5 .lin ya7 yal yck yk8 ykf ya8 yam ycl yk9 ykg) (leaf5 .lin ya7 yal ykf yk8 ye2 ya8 yam ykg yk9 yei)) (.bis 0 2 (.bis 0 1 (leaf5 .lin ya7 ykh y67 yk8 ye2 ya8 yki y6a yk9 yei) (leaf5 .eighth ykj ycu y78 yjn ykk ykl ycy y7d yjo ykm)) (.bis 2 3 (.bis 1 2 (leaf5 .eighth y78 ycu yg2 yjt ykk y7d ycy yg4 yju ykm) (leaf5 .quarter y72 yfy y19 yjv ydn y73 yg0 y1e yjw ydo)) (leaf5 .eighth y78 ycu yjt yjn ykk y7d ycy yju yjo ykm)))) (leaf5 .lin ya7 yal ye2 yk8 yjg ya8 yam yei yk9 yjc)) (.bis 0 2 (leaf5 .half ykn yao y6s yk4 yko ykp yas ybe yk5 ykq) (.bis 1 2 (leaf5 .half y6s yao yet yk4 yko ybe yas yeu yk5 ykq) (.bis 2 4 (leaf5 .eighth y7d ycy y7l yjo ykm yk7 yev y7o yk6 ykr) (leaf5 .half y6s yet yf4 yk4 yko ybe yeu yf6 yk5 ykq)))))

theorem ct000xxyylrrlrllProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 4 1) := by
  refine ⟨ct000xxyylrrlrll, ?_⟩
  decide +kernel

private def ct000xxyylrrlrlrl : Tree :=
  (.bis 2 4 (.bis 1 2 (.bis 3 4 (leaf5 .lin ya7 yjg ye2 yk8 yks ya8 yjc yei yk9 ykt) (leaf5 .lin ya7 yjg ye2 yks y9w ya8 yjc yei ykt ya0)) (.bis 0 2 (.bis 3 4 (leaf5 .lin ya7 ye2 y67 yk8 yks ya8 yei y6a yk9 ykt) (leaf5 .lin ya7 ye2 y67 yks y9w ya8 yei y6a ykt ya0)) (.bis 2 3 (leaf5 .quarter y72 ydn y19 yjv ygn y73 ydo y1e yjw ygo) (.bis 3 4 (leaf5 .eighth y78 ykk yjt yjn yku y7d ykm yju yjo ykv) (leaf5 .quarter y72 ydn yjv ykw ygn y73 ydo yjw ykx ygo))))) (.bis 3 4 (.bis 2 3 (leaf5 .lin ya7 yjg y9w yks yky ya8 yjc ya0 ykt ykz) (leaf5 .lin ya7 yjg yks yk8 yky ya8 yjc ykt yk9 ykz)) (leaf5 .lin ya7 yjg y9w yky yae ya8 yjc ya0 ykz yl0)))

theorem ct000xxyylrrlrlrlProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 1 4).lower) := by
  refine ⟨ct000xxyylrrlrlrl, ?_⟩
  decide +kernel

private def ct000xxyylrrlrlrr : Tree :=
  (.bis 3 4 (.bis 0 2 (leaf5 .half ykn yko y6s yk4 yl1 ykp ykq ybe yk5 yl2) (.bis 1 2 (leaf5 .half y6s yko yf4 yk4 yl1 ybe ykq yf6 yk5 yl2) (.bis 2 4 (leaf5 .eighth y7d ykm y7l yjo yl3 yk7 ykr y7o yk6 yl4) (leaf5 .half y6s yf4 yl5 yk4 yl1 ybe yf6 yl6 yk5 yl2)))) (.bis 2 4 (.bis 0 2 (leaf5 .parAll yab yl7 y6c yl8 y5p yac yl9 y6g yla y5q) (.bis 1 2 (leaf5 .parAll y6c yl7 yds yl8 y5p y6g yl9 yf7 yla y5q) (.bis 2 3 (leaf5 .parAll y6c yds y5x ylb y5p y6g yf7 y5y ylc y5q) (leaf5 .parAll y6c yds ylb yl8 y5p y6g yf7 ylc yla y5q)))) (leaf5 .lin ya8 yjc ya0 ykz yl0 yah yjd yag yld yai)))

theorem ct000xxyylrrlrlrrProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 1 4).upper) := by
  refine ⟨ct000xxyylrrlrlrr, ?_⟩
  decide +kernel

private def ct000xxyylrrlrr : Tree :=
  (.bis 2 4 (leaf5 .lin ya7 yal yk8 ykc yky yah yc6 ykd yke yld) (leaf5 .lin ya7 yal yky ykc yae yah yc6 yld yke yai))

theorem ct000xxyylrrlrrProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 2 3) := by
  refine ⟨ct000xxyylrrlrr, ?_⟩
  decide +kernel

private def ct000xxyylrrr : Tree :=
  (.bis 0 3 (.bis 0 4 (leaf5 .lin y5d yal ykc yle ya7 y5h yc6 yke ylf yah) (leaf5 .lin ya7 yal ykc yle yae yah yc6 yke ylf yai)) (leaf5 .lin yle yal ykc ylg yae ylf yc6 yke ylg yai))

theorem ct000xxyylrrrProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 2 3) := by
  refine ⟨ct000xxyylrrr, ?_⟩
  decide +kernel

private def ct000xxyyrlll : Tree :=
  (.bis 0 1 (leaf5 .rawAll y58 ylh yli y5b y5c ylj ylk yll ylm yln) (.bis 1 3 (leaf5 .parAll y6 y2y y7 y8 y9 ylo ylp ylq ylr yls) (leaf5 .parAll y6 y8 y7 yhi y9 ylo ylr ylq ylt yls)))

theorem ct000xxyyrlllProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 2 0) := by
  refine ⟨ct000xxyyrlll, ?_⟩
  decide +kernel

private def ct000xxyyrllrllll : Tree :=
  (.bis 0 1 (.bis 1 2 (leaf5 .parAll y7 ylu ylv y8 y1o ylw ylx yly ylz ym0) (.bis 0 2 (leaf5 .parAll y7 ylv y1m y8 y1o ylw yly ym1 ylz ym0) (.bis 2 3 (leaf5 .parAll y1m ylv y5y y1n y1o ym1 yly ym2 ym3 ym0) (leaf5 .parAll y1m ylv y1n y8 y1o ym1 yly ym3 ylz ym0)))) (.bis 0 2 (leaf5 .parAll ylu y1l ylv y8 y1o ylx ym4 yly ylz ym0) (.bis 2 3 (.bis 1 2 (leaf5 .parAll ylv y1l ym5 y1n y1o yly ym4 ym6 ym3 ym0) (leaf5 .parAll ylv ym5 y5y y1n y1o yly ym6 ym2 ym3 ym0)) (leaf5 .parAll ylv y1l y1n y8 y1o yly ym4 ym3 ylz ym0))))

theorem ct000xxyyrllrllllProof : Seen false (((((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1).sub 1 0).sub 4 2).lower) := by
  refine ⟨ct000xxyyrllrllll, ?_⟩
  decide +kernel

private def ct000xxyyrllrlllr : Tree :=
  (.bis 0 1 (.bis 0 1 (.bis 0 1 (.bis 0 2 (leaf5 .parAll ylw ym7 ym1 ylz ym0 ylq ym8 ym9 ylr yma) (.bis 1 2 (leaf5 .parAll ym1 ym7 ymb ylz ym0 ym9 ym8 ymc ylr yma) (.bis 2 3 (leaf5 .parAll ym1 ymb ym2 ym3 ym0 ym9 ymc ymd yme yma) (leaf5 .parAll ym1 ymb ym3 ylz ym0 ym9 ymc yme ylr yma)))) (.bis 0 2 (leaf5 .parAll ym7 ymf ymb ylz ym0 ym8 ymg ymc ylr yma) (.bis 1 2 (leaf5 .parAll ymb ymf ymh ylz ym0 ymc ymg ymi ylr yma) (.bis 2 3 (leaf5 .parAll ymb ymh ym2 ym3 ym0 ymc ymi ymd yme yma) (leaf5 .parAll ymb ymh ym3 ylz ym0 ymc ymi yme ylr yma))))) (.bis 0 2 (leaf5 .parAll ymf ylx ymh ylz ym0 ymg ymj ymi ylr yma) (.bis 2 3 (.bis 1 2 (leaf5 .parAll ymh ylx yly ym3 ym0 ymi ymj ymk yme yma) (leaf5 .parAll ymh yly ym2 ym3 ym0 ymi ymk ymd yme yma)) (leaf5 .parAll ymh ylx ym3 ylz ym0 ymi ymj yme ylr yma)))) (.bis 1 2 (leaf5 .parAll ylx ym4 ym6 ylz ym0 ymj yml ymm ylr yma) (.bis 2 3 (.bis 0 2 (leaf5 .parAll ylx ym6 yly ym3 ym0 ymj ymm ymk yme yma) (leaf5 .parAll yly ym6 ym2 ym3 ym0 ymk ymm ymd yme yma)) (leaf5 .parAll ylx ym6 ym3 ylz ym0 ymj ymm yme ylr yma))))

theorem ct000xxyyrllrlllrProof : Seen false (((((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1).sub 1 0).sub 4 2).upper) := by
  refine ⟨ct000xxyyrllrlllr, ?_⟩
  decide +kernel

end Affine013.Cert
