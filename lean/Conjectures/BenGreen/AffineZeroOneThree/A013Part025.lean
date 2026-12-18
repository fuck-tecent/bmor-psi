import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct010xxyylrrlrlrr : Tree :=
  (.bis 3 4 (.bis 0 2 (leaf5 .half ykn y1mn y6s yk4 yl1 ykp y1mo ybe yk5 yl2) (.bis 1 2 (leaf5 .half y6s y1mn y1g4 yk4 yl1 ybe y1mo y1g5 yk5 yl2) (.bis 2 4 (leaf5 .eighth y7d y1me y7l yjo yl3 yk7 y1mp y7o yk6 yl4) (leaf5 .half y6s y1g4 yl5 yk4 yl1 ybe y1g5 yl6 yk5 yl2)))) (.bis 2 4 (.bis 0 2 (leaf5 .parAll yab y1mq y6c yl8 y5p yac y1mr y6g yla y5q) (.bis 1 2 (leaf5 .parAll y6c y1mq y1fq yl8 y5p y6g y1mr y1g3 yla y5q) (.bis 2 3 (leaf5 .parAll y6c y1fq y5x ylb y5p y6g y1g3 y5y ylc y5q) (leaf5 .parAll y6c y1fq ylb yl8 y5p y6g y1g3 ylc yla y5q)))) (leaf5 .lin ya8 y1lr ya0 ykz yl0 yah y1ls yag yld yai)))

theorem ct010xxyylrrlrlrrProof : Seen false (((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 1 4).upper) := by
  refine ⟨ct010xxyylrrlrlrr, ?_⟩
  decide +kernel

private def ct010xxyylrrlrr : Tree :=
  (.bis 2 4 (leaf5 .lin ya7 y1ek yk8 ykc yky yah y1em ykd yke yld) (leaf5 .lin ya7 y1ek yky ykc yae yah y1em yld yke yai))

theorem ct010xxyylrrlrrProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 2 3) := by
  refine ⟨ct010xxyylrrlrr, ?_⟩
  decide +kernel

private def ct010xxyylrrr : Tree :=
  (.bis 0 3 (.bis 0 4 (leaf5 .lin y5d y1ek ykc yle ya7 y5h y1em yke ylf yah) (leaf5 .lin ya7 y1ek ykc yle yae yah y1em yke ylf yai)) (leaf5 .lin yle y1ek ykc ylg yae ylf y1em yke ylg yai))

theorem ct010xxyylrrrProof : Seen false (((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 2 3) := by
  refine ⟨ct010xxyylrrr, ?_⟩
  decide +kernel

private def ct010xxyyrll : Tree :=
  (.bis 0 2 (.bis 0 1 (leaf5 .rawAll y58 y58 yli y5b y5c ylj y1ms yll ylm yln) (leaf5 .parAll y189 y196 y7 yhi y9 y1mt y1mu ylq ylt yls)) (.bis 2 3 (.bis 2 4 (.bis 0 2 (leaf5 .parAll y7 y196 y1m y45 y1o ylq y1mu ym9 ymw yma) (leaf5 .half y1q y18d y1s y53 y1u y1mv y1mw ynn ynl y1mx)) (leaf5 .parAll y7 y196 y1o y45 y9 ylq y1mu yma ymw yls)) (leaf5 .parAll y7 y196 y45 yhi y9 ylq y1mu ymw ylt yls)))

theorem ct010xxyyrllProof : Seen false ((((rootSlice false true false .xxyy).upper).sub 3 0).sub 4 0) := by
  refine ⟨ct010xxyyrll, ?_⟩
  decide +kernel

private def ct010xxyyrlr : Tree :=
  (.bis 3 4 (.bis 2 3 (.bis 2 4 (.bis 0 2 (leaf5 .parAll y9 y196 y1o y45 y6g yls y1mu yma ymw yn4) (leaf5 .half y1u y18d y1s y53 ybe y1mx y1mw ynn ynl ynp)) (leaf5 .half y18f y18d ybe y53 ykp y1my y1mw ynp ynl y1mz)) (leaf5 .half y18f y18d y53 yaq ykp y1my y1mw ynl y1n0 y1mz)) (.bis 1 4 (.bis 2 3 (.bis 0 2 (leaf5 .parAll y9 y196 y1o y6g y1dq yls y1mu yma yn4 y1n1) (.half (.bis 2 4 (leaf5 .parAll y1o y196 y5y y6g y1n2 ym0 y1n3 ym2 yn3 y1n4) (leaf5 .parAll y1o y196 y1n2 y6g y1dq ym0 y1n3 y1n4 yn3 y1n5)) (leaf5 .parAll ym0 y1n3 ym2 yn3 y1n5 yma y1mu ymd yn4 y1n1))) (leaf5 .half y18f y18d ybe ykp y1n6 y1my y1mw ynp y1mz y1n7)) (.bis 2 4 (.bis 2 3 (.half (.bis 0 2 (leaf5 .parAll y9 y1dq y1o y6g y5q yn2 y1n5 ym0 yn3 ynb) (.bis 1 2 (leaf5 .parAll y1o y1dq y1n2 y6g y5q ym0 y1n5 y1n4 yn3 ynb) (leaf5 .parAll y1o y1n2 y5y y6g y5q ym0 y1n4 ym2 yn3 ynb))) (.bis 0 2 (leaf5 .parAll yn2 y1n5 ym0 yn3 ynb yls y1n1 yma yn4 ync) (leaf5 .parAll ym0 y1n5 ym2 yn3 ynb yma y1n1 ymd yn4 ync))) (leaf5 .parAll y9 y1dq y6g yac y5q yls y1n1 yn4 yn5 ync)) (leaf5 .parAll y9 y1dq y5q yac ynd yls y1n1 ync yn5 yne))))

theorem ct010xxyyrlrProof : Seen false ((((rootSlice false true false .xxyy).upper).sub 3 0).sub 0 4) := by
  refine ⟨ct010xxyyrlr, ?_⟩
  decide +kernel

private def ct010xxyyrrll : Tree :=
  (.bis 0 2 (leaf5 .half yaq y18d y53 y1f5 ykp y1n0 y1mw ynl y1n8 y1mz) (.bis 2 4 (.bis 2 3 (leaf5 .half y53 y18d y1s y1fs ybe ynl y1mw ynn y1n9 ynp) (leaf5 .parAll y45 y196 y1na y1hm y6g ymw y1mu y1nb y1nc yn4)) (leaf5 .half y53 y18d ybe y1f5 ykp ynl y1mw ynp y1n8 y1mz)))

theorem ct010xxyyrrllProof : Seen false (((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1).sub 4 0) := by
  refine ⟨ct010xxyyrrll, ?_⟩
  decide +kernel

private def ct010xxyyrrlrl : Tree :=
  (.bis 0 2 (leaf5 .half ykp y18d ybe y1f5 y1n6 y1mz y1mw ynp y1n8 y1n7) (.bis 2 4 (.half (.bis 2 3 (leaf5 .half ybe y18d y1s y1fs y1nd yn6 y1ne ymt y1nf y1ng) (leaf5 .parAll y6g y196 y1na y1hm y1n2 yn3 y1n3 y1nh y1ni y1n4)) (leaf5 .half yn6 y1ne ymt y1nj y1ng ynp y1mw ynn y1n8 y1nk)) (leaf5 .parAll y6g y196 y1n2 y1hm y1dq yn4 y1mu y1nl y1nc y1n1)))

theorem ct010xxyyrrlrlProof : Seen false ((((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 4 1) := by
  refine ⟨ct010xxyyrrlrl, ?_⟩
  decide +kernel

private def ct010xxyyrrlrrl : Tree :=
  (.bis 2 4 (leaf5 .parAll yac y1dq y6g y1hm ynz yn5 y1n1 yn4 y1nc yo0) (.half (.bis 3 4 (.bis 2 3 (leaf5 .lin yah y1ed yo1 y1nm y1ls yo3 y1nn yo5 y1no y1np) (leaf5 .lin yah y1ed y1nm y1em y1ls yo3 y1nn y1no y1nq y1np)) (leaf5 .lin yah y1ed yo1 y1ls yai yo3 y1nn yo5 y1np yo9)) (.bis 3 4 (leaf5 .parAll yoa y1n5 yob y1ni y1nr yn5 y1n1 yo0 y1nc y1ns) (leaf5 .parAll yoa y1n5 yob y1nr yoe yn5 y1n1 yo0 y1ns yne))))

theorem ct010xxyyrrlrrlProof : Seen false (((((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 1 4).sub 2 0) := by
  refine ⟨ct010xxyyrrlrrl, ?_⟩
  decide +kernel

end Affine013.Cert
