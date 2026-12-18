import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct000xxyyllrrrr : Tree :=
  (.bis 3 4 (.half (.bis 0 3 (leaf5 .lin y9y y9f y9w y9x ya7 ya2 y9g ya0 ya1 ya8) (.bis 3 4 (.bis 2 3 (leaf5 .recOnly y9n y9m y8f y8c y9n y9p y9o y8j y8g y9p) (leaf5 .recOnly y9n y9m y8c y9l y9n y9p y9o y8g y8w y9p)) (leaf5 .recOnly y9n y9m y8f y9n ya9 y9p y9o y8j y9p yaa))) (.bis 1 3 (leaf5 .parAll ya3 y9j y5p y95 yab ya4 y8n y5q y98 yac) (.bis 0 3 (leaf5 .parAll ya3 y95 y5p ya5 yab ya4 y98 y5q ya6 yac) (.bis 3 4 (leaf5 .recOnly y9p y8y y8j y8w y9p y9q y92 y91 y8z y9q) (leaf5 .recOnly y9p y8y y8j y9p yaa y9q y92 y91 y9q yad))))) (leaf5 .lin y9y y9f y9w ya7 yae yaf y9k yag yah yai))

theorem ct000xxyyllrrrrProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4).sub 1 4).sub 0 4) := by
  refine ⟨ct000xxyyllrrrr, ?_⟩
  decide +kernel

private def ct000xxyylrlllll : Tree :=
  (.half (.bis 2 3 (leaf5 .lin y5d y32 y3w yaj y87 y8u y34 y40 yak y89) (leaf5 .lin y5d y32 yaj yal y87 y8u y34 yak yam y89)) (leaf5 .half yan y3m y4e yao yap yaq yar y53 yas yat))

theorem ct000xxyylrlllllProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 2 0).sub 4 0) := by
  refine ⟨ct000xxyylrlllll, ?_⟩
  decide +kernel

private def ct000xxyylrllllrl : Tree :=
  (.bis 1 4 (.bis 2 3 (leaf5 .lin y87 y32 y3w yaj y65 y89 y34 y40 yak y68) (leaf5 .lin y87 y32 yaj yal y65 y89 y34 yak yam y68)) (.bis 3 4 (.bis 2 3 (leaf5 .quarter yau yav y4t yaw yax yay yaz y4u yb0 yb1) (leaf5 .lin y87 y65 yaj yal yb2 y89 y68 yak yam yb3)) (.bis 0 4 (leaf5 .half yb4 y60 y4b yb5 yb6 yap y61 y4e yb7 yb8) (.bis 2 4 (leaf5 .half yb6 y60 y4b yb5 y6r yb8 y61 y4e yb7 y6s) (leaf5 .parAll yb9 y64 y6b yba y5n ybb y62 y6c ybc y5p)))))

theorem ct000xxyylrllllrlProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 2 0).sub 0 4).lower) := by
  refine ⟨ct000xxyylrllllrl, ?_⟩
  decide +kernel

private def ct000xxyylrllllrr : Tree :=
  (.bis 1 4 (leaf5 .half yap y3m y4e yao y61 yat yar y53 yas ybd) (.bis 2 4 (leaf5 .half yap y61 y4e yao y6s yat ybd y53 yas ybe) (.bis 1 3 (.bis 1 3 (leaf5 .parAll y8k y62 y6c ybf y5p y8l y63 y6g ybg y5q) (.bis 1 3 (leaf5 .parAll y8k ybf y6c ybh y5p y8l ybg y6g ybi y5q) (.bis 0 4 (leaf5 .lin y89 ybj y6a ybk ybl y88 ybm y6f ybn ybo) (.half (leaf5 .recOnly ybp ybq y8i ybr y8j ybs ybt ybu ybv ybw) (leaf5 .half ybx yby ybz yc0 yc1 yc2 yc3 ybe yc4 yc5))))) (.bis 3 4 (leaf5 .lin y89 ybk y6a yam yb3 y88 ybn y6f yc6 yc7) (.bis 0 4 (leaf5 .lin y89 ybk y6a yb3 ybl y88 ybn y6f yc7 ybo) (.bis 1 4 (leaf5 .lin ybl ybk y6a yb3 yc8 ybo ybn y6f yc7 yc9) (leaf5 .parAll ybb yca y6c ybc y5p ycb ycc y6g ycd y5q)))))))

theorem ct000xxyylrllllrrProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 2 0).sub 0 4).upper) := by
  refine ⟨ct000xxyylrllllrr, ?_⟩
  decide +kernel

private def ct000xxyylrlllrllll : Tree :=
  (.bis 0 2 (.bis 0 2 (.bis 0 3 (.bis 0 4 (leaf5 .lin y3w y32 yce ycf y6t y40 y34 ycg ych y6u) (leaf5 .lin y6t y32 yce ycf yci y6u y34 ycg ych ycj)) (leaf5 .lin ycf y32 yce yck yci ych y34 ycg ycl ycj)) (.bis 0 3 (.bis 1 2 (leaf5 .lin yce y32 ycm ycn yci ycg y34 yco ycp ycj) (leaf5 .quarter y4r y4n y4g ycq y6j y4s y4o y4i ycr y6k)) (.bis 1 2 (leaf5 .lin ycn y32 ycm yck yci ycp y34 yco ycl ycj) (leaf5 .eighth ycs yct y76 ycu ycv ycw ycx y7b ycy ycz)))) (.bis 1 2 (.bis 0 1 (leaf5 .eighth y76 yct yd0 ycu ycv y7b ycx yd1 ycy ycz) (leaf5 .lin ycm y32 y21 yck yci yco y34 y26 ycl ycj)) (leaf5 .recOnly yd2 yd3 yd4 yd5 yd6 y7x yd7 y7z yd8 y7y)))

theorem ct000xxyylrlllrllllProof : Seen false (((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 4 1).sub 4 2) := by
  refine ⟨ct000xxyylrlllrllll, ?_⟩
  decide +kernel

private def ct000xxyylrlllrlllr : Tree :=
  (.bis 0 3 (.bis 0 2 (leaf5 .lin y3w y32 y6t ycf y65 y40 y34 y6u ych y68) (.bis 1 2 (leaf5 .lin y6t y32 yd9 ycf y65 y6u y34 yda ych y68) (leaf5 .quarter y6n y6l y6j ydb yav y6o y6m y6k ydc yaz))) (.bis 0 3 (.bis 1 2 (leaf5 .lin ycf y32 yd9 ydd y65 ych y34 yda yde y68) (leaf5 .quarter ydb y6l y6j ydf yav ydc y6m y6k ydg yaz)) (.bis 1 2 (leaf5 .lin ydd y32 yd9 yck y65 yde y34 yda ycl y68) (.bis 0 3 (leaf5 .quarter ydf y6l y6j ydh yav ydg y6m y6k ydi yaz) (leaf5 .quarter ydh y6l y6j ydj yav ydi y6m y6k ydk yaz)))))

theorem ct000xxyylrlllrlllrProof : Seen false (((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 4 1).sub 2 4) := by
  refine ⟨ct000xxyylrlllrlllr, ?_⟩
  decide +kernel

private def ct000xxyylrlllrllrl : Tree :=
  (.bis 0 4 (.bis 0 3 (.bis 0 2 (leaf5 .lin y3w y65 y6t ycf y67 y40 y68 y6u ych y6a) (leaf5 .quarter y6n yav y6j ydb y72 y6o yaz y6k ydc y73)) (.bis 0 3 (leaf5 .quarter ydb yav y6j ydf y72 ydc yaz y6k ydg y73) (.bis 0 3 (leaf5 .quarter ydf yav y6j ydh y72 ydg yaz y6k ydi y73) (leaf5 .quarter ydh yav y6j ydj y72 ydi yaz y6k ydk y73)))) (.bis 2 4 (leaf5 .quarter y72 yav y6j ydj ydl y73 yaz y6k ydk ydm) (.bis 3 4 (leaf5 .quarter y72 yav ydl ydj ydn y73 yaz ydm ydk ydo) (leaf5 .parAll y6b y64 ydp ydq y5n y6c y62 ydr yds y5p))))

theorem ct000xxyylrlllrllrlProof : Seen false (((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 1 4).sub 2 1) := by
  refine ⟨ct000xxyylrlllrllrl, ?_⟩
  decide +kernel

private def ct000xxyylrlllrllrr : Tree :=
  (.bis 0 2 (.bis 0 4 (.bis 0 1 (leaf5 .eighth y77 y75 y76 ycu y78 y7c y7a y7b ycy y7d) (leaf5 .eighth y75 ycv y76 ycu y78 y7a ycz y7b ycy y7d)) (.bis 2 4 (leaf5 .eighth y78 ycv y76 ycu ydt y7d ycz y7b ycy ydu) (.bis 1 4 (leaf5 .quarter y72 y6j y6x ydj ydl y73 y6k y6y ydk ydm) (.half (.bis 3 4 (leaf5 .quarter y72 ydl y6x ydj ydn ydv ydw ydx ydy ydz) (leaf5 .lin y67 ye0 ye1 ye2 y9w ye3 ye4 ye5 ye6 ye7)) (.bis 3 4 (leaf5 .recOnly ye8 ye9 yea yeb yec y8i yed yee yd8 yef) (leaf5 .lin ye3 ye4 ye5 ye6 ye7 y6a yeg yeh yei ya0)))))) (.bis 2 4 (leaf5 .recOnly yd2 yd6 yd4 yd5 yej y7x y7y y7z yd8 y80) (.bis 0 4 (leaf5 .recOnly yd2 yd6 yej yd5 yek y7x y7y y80 yd8 yee) (.bis 1 4 (leaf5 .quarter y6x y6j yel ydj ydl y6y y6k yem ydk ydm) (.half (.bis 3 4 (leaf5 .recOnly yek yen yej yd5 yeo yea ye9 yep yeb yec) (leaf5 .lin ye1 ye0 yeq ye2 y9w ye5 ye4 yer ye6 ye7)) (.bis 3 4 (leaf5 .recOnly yea ye9 yep yeb yec yee yed y80 yd8 yef) (leaf5 .lin ye5 ye4 yer ye6 ye7 yeh yeg yes yei ya0)))))))

theorem ct000xxyylrlllrllrrProof : Seen false (((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 1 4).sub 1 2) := by
  refine ⟨ct000xxyylrlllrllrr, ?_⟩
  decide +kernel

end Affine013.Cert
