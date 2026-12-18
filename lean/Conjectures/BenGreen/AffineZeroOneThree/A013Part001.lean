import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000xxyyllllrlr : Tree :=
  (.half (.bis 0 1 (.bis 1 4 (.bis 0 2 (.bis 1 4 (.bis 0 3 (leaf5 .parAll y2 yk yn ym y1w yo yp ys yr y1x) (leaf5 .lin y1y y1z y20 y21 y22 y23 y24 y25 y26 y27)) (.bis 0 3 (leaf5 .parAll y2 y1w yn ym y28 yo y1x ys yr y29) (leaf5 .half yt y2a yx yw y2b yy y2c y12 y11 y2d))) (leaf5 .half yx yu y13 yw y2b y12 yz y14 y11 y2d)) (.bis 0 4 (.bis 3 4 (.bis 0 2 (.bis 0 3 (leaf5 .parAll y2 y28 yn ym y2e yo y29 ys yr y2f) (leaf5 .half yt y2b yx yw y2g yy y2d y12 y11 y2h)) (leaf5 .half yx y2b y13 yw y2g y12 y2d y14 y11 y2h)) (leaf5 .rawAll y2i y2j y2k y2l y2m y2n y2o y2p y2q y2r)) (leaf5 .half y2s y2b y13 yw y2t y2u y2d y14 y11 y2v))) (leaf5 .half yu y15 y13 yw y2t yz y16 y14 y11 y2v)) (leaf5 .parAll yo y2w y1k y1j y2x y7 y2y y1o y1n y9))

theorem ct000xxyyllllrlrProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 0 2).sub 3 2).sub 2 4) := by
  refine ⟨ct000xxyyllllrlr, ?_⟩
  decide +kernel

private def ct000xxyyllllrr : Tree :=
  (.bis 1 4 (.half (.bis 0 1 (.bis 0 2 (leaf5 .parAll y2 yk ym y3 y2z yo yp yr y30 y31) (leaf5 .lin y1y y1z y21 y32 y33 y23 y24 y26 y34 y35)) (leaf5 .lin y1z y36 y21 y32 y33 y24 y37 y26 y34 y35)) (leaf5 .parAll yo y2w y1j y30 y31 y7 y2y y1n y8 y38)) (.half (.bis 0 4 (.bis 2 4 (.bis 0 1 (.bis 0 2 (leaf5 .parAll y2 y39 ym y3 y2e yo y3a yr y30 y2f) (leaf5 .lin y1y y3b y21 y32 y3c y23 y3d y26 y34 y3e)) (leaf5 .lin y3b y33 y21 y32 y3c y3d y35 y26 y34 y3e)) (leaf5 .rawAll y2i y3f y2l y3g y2m y2n y3h y2q y3i y2r)) (leaf5 .half y2s y3j yw y3k y2t y2u y3l y11 y3m y2v)) (leaf5 .parAll yo y31 y1j y30 y2x y7 y38 y1n y8 y9)))

theorem ct000xxyyllllrrProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 0 2).sub 2 3) := by
  refine ⟨ct000xxyyllllrr, ?_⟩
  decide +kernel

private def ct000xxyylllrll : Tree :=
  (.bis 0 3 (leaf5 .parAll y0 y3 y2 y3n y4 y5 y8 y7 y3o y9) (.half (.bis 2 4 (.bis 2 3 (leaf5 .parAll y3n y3 y2 y3p y3q y3r y30 yo y3s y3t) (leaf5 .lin y3u y32 y3v y3w y3x y3y y34 y3z y40 y41)) (leaf5 .lin y3u y32 y3x y3w y42 y3y y34 y41 y40 y43)) (leaf5 .parAll y3r y30 yo y44 y2x y3o y8 y7 y45 y9)))

theorem ct000xxyylllrllProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 2 0) := by
  refine ⟨ct000xxyylllrll, ?_⟩
  decide +kernel

private def ct000xxyylllrlrll : Tree :=
  (.bis 0 2 (.bis 2 3 (leaf5 .parAll y2 y3 yl y46 y47 yo y30 yq y48 y1k) (.bis 0 3 (leaf5 .parAll y2 y3 y46 y3p y47 yo y30 y48 y3s y1k) (leaf5 .half y49 y3k y4a y4b y13 y4c y3m y4d y4e y14))) (.bis 2 3 (.bis 1 2 (.bis 0 1 (leaf5 .quarter y17 y4f y1a y4g y1h y1c y4h y1f y4i y1i) (.bis 1 3 (leaf5 .half y4j y3k yw y4k y13 y4l y3m y11 y4m y14) (leaf5 .quarter y4f y4n y1a y4g y1h y4h y4o y1f y4i y1i))) (leaf5 .quarter y17 y1a y19 y4g y1h y1c y1f y1e y4i y1i)) (.bis 0 1 (.bis 0 3 (leaf5 .quarter y17 y4f y4g y4p y1h y1c y4h y4i y4q y1i) (.bis 2 3 (leaf5 .quarter y4p y4f y4g y4r y1h y4q y4h y4i y4s y1i) (leaf5 .quarter y4p y4f y4r y4t y1h y4q y4h y4s y4u y1i))) (.bis 2 3 (.bis 1 2 (leaf5 .quarter y4f y4v y4n y4r y1h y4h y4w y4o y4s y1i) (leaf5 .quarter y4f y4n y4g y4r y1h y4h y4o y4i y4s y1i)) (leaf5 .quarter y4f y4v y4r y4t y1h y4h y4w y4s y4u y1i)))))

theorem ct000xxyylllrlrllProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 0 2).sub 4 2).lower) := by
  refine ⟨ct000xxyylllrlrll, ?_⟩
  decide +kernel

private def ct000xxyylllrlrlr : Tree :=
  (.bis 1 2 (leaf5 .parAll yo y30 y1j y44 y1k y7 y8 y1n y45 y1o) (.bis 2 3 (.bis 0 2 (.bis 0 3 (leaf5 .parAll yo y1j yq y4x y1k y7 y1n y1m y4y y1o) (leaf5 .half y4z y11 y10 y50 y14 y51 y1t y1q y52 y1u)) (leaf5 .half y10 y11 y1p y50 y14 y1q y1t y1s y52 y1u)) (.bis 0 2 (leaf5 .parAll yo y1j y4x y44 y1k y7 y1n y4y y45 y1o) (leaf5 .half y4z y11 y50 y4e y14 y51 y1t y52 y53 y1u))))

theorem ct000xxyylllrlrlrProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 0 2).sub 4 2).upper) := by
  refine ⟨ct000xxyylllrlrlr, ?_⟩
  decide +kernel

private def ct000xxyylllrlrr : Tree :=
  (.half (.bis 0 4 (.bis 0 2 (.bis 0 3 (leaf5 .parAll y2 y3 yn y3p y3q yo y30 ys y3s y3t) (leaf5 .lin y3v y32 y20 y3w y3x y3z y34 y25 y40 y41)) (leaf5 .half yx y3k y13 y4b y2s y12 y3m y14 y4e y2u)) (leaf5 .half y2s y3k y13 y4b y2t y2u y3m y14 y4e y2v)) (leaf5 .parAll yo y30 y1k y44 y2x y7 y8 y1o y45 y9))

theorem ct000xxyylllrlrrProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 0 2).sub 2 4) := by
  refine ⟨ct000xxyylllrlrr, ?_⟩
  decide +kernel

private def ct000xxyylllrr : Tree :=
  (.bis 0 2 (leaf5 .rawAll y54 y3g y55 y56 y57 y58 y59 y5a y5b y5c) (leaf5 .lin y3u y32 y3w y5d y42 y5e y5f y5g y5h y5i))

theorem ct000xxyylllrrProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 2 3) := by
  refine ⟨ct000xxyylllrr, ?_⟩
  decide +kernel

private def ct000xxyyllrll : Tree :=
  (.bis 2 3 (.bis 0 2 (.half (.bis 3 4 (leaf5 .half y2t y15 y13 yw y5j y2v y16 y14 y11 y5k) (leaf5 .parAll y4 y5l y47 y5m y5n y2x y2w y1k y5o y5p)) (leaf5 .parAll y2x y2w y1k y1j y5p y9 y2y y1o y1n y5q)) (.half (.bis 2 3 (leaf5 .half y13 y15 y5r y5s y5t y14 y16 y1p y5u y5v) (.bis 3 4 (leaf5 .half y13 y15 y5s yw y5j y14 y16 y5u y11 y5k) (leaf5 .half y13 y15 y5s y5j y5t y14 y16 y5u y5k y5v))) (.bis 3 4 (leaf5 .half y14 y16 y1p y11 y5k y1u y1v y1s y1t y5w) (leaf5 .parAll y1k y2w y5x y5o y5p y1o y2y y5y y5z y5q)))) (.bis 3 4 (.half (leaf5 .half y2t y15 yw y3k y60 y2v y16 y11 y3m y61) (leaf5 .parAll y2x y2w y1j y30 y62 y9 y2y y1n y8 y63)) (.half (.bis 2 4 (leaf5 .half y2t y15 yw y60 y5j y2v y16 y11 y61 y5k) (leaf5 .parAll y4 y5l y5m y64 y5n y2x y2w y5o y62 y5p)) (leaf5 .parAll y2x y2w y1j y62 y5p y9 y2y y1n y63 y5q))))

theorem ct000xxyyllrllProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 1) := by
  refine ⟨ct000xxyyllrll, ?_⟩
  decide +kernel

end Affine013.Cert
