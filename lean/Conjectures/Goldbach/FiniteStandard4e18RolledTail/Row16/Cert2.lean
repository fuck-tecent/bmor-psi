import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row16.Cert1
namespace Rolled16Anchors
theorem cert3999999999991480949 : Nat.Prime 3999999999991480949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43478260869472619] }]) [cert43478260869472619]

theorem cert13711 : Nat.Prime 13711 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 457] }])

theorem cert330462523 : Nat.Prime 330462523 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 103, 13711] }]) [cert13711]

theorem cert3999999999991480817 : Nat.Prime 3999999999991480817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 131, 163, 499, 330462523] }]) [cert330462523]

theorem cert11071 : Nat.Prime 11071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert28663 : Nat.Prime 28663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 281] }])

theorem cert2269 : Nat.Prime 2269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7] }])

theorem cert4215803 : Nat.Prime 4215803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 929, 2269] }]) [cert2269]

theorem cert3999999999991480811 : Nat.Prime 3999999999991480811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 23, 11071, 28663, 4215803] }]) [cert11071, cert28663, cert4215803]

theorem cert3299 : Nat.Prime 3299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 97] }])

theorem cert3969487 : Nat.Prime 3969487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 107, 229] }])

theorem cert2254668617 : Nat.Prime 2254668617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 3969487] }]) [cert3969487]

theorem cert13528011703 : Nat.Prime 13528011703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2254668617] }]) [cert2254668617]

theorem cert3999999999991480717 : Nat.Prime 3999999999991480717 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 7, 11, 97, 3299, 13528011703] }]) [cert3299, cert13528011703]

theorem cert3607 : Nat.Prime 3607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 601] }])

theorem cert173137 : Nat.Prime 173137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3607] }]) [cert3607]

theorem cert3261817974241 : Nat.Prime 3261817974241 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 89, 173137] }]) [cert173137]

theorem cert3999999999991480711 : Nat.Prime 3999999999991480711 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41, 997, 3261817974241] }]) [cert3261817974241]

theorem cert3999999999991480673 : Nat.Prime 3999999999991480673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23, 31, 37, 430750781381] }]) [cert430750781381]

theorem cert7129 : Nat.Prime 7129 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert28517 : Nat.Prime 28517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7129] }]) [cert7129]

theorem cert42604399 : Nat.Prime 42604399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 83, 28517] }]) [cert28517]

theorem cert62094589 : Nat.Prime 62094589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 89, 1097] }]) [cert1097]

theorem cert3999999999991480633 : Nat.Prime 3999999999991480633 := by
  primality (cert := .witnesses [.lucas { root := 20, primeFactors := [2, 3, 7, 42604399, 62094589] }]) [cert42604399, cert62094589]

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert13337 : Nat.Prime 13337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1667] }]) [cert1667]

theorem cert3440947 : Nat.Prime 3440947 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 43, 13337] }]) [cert13337]

theorem cert20645683 : Nat.Prime 20645683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3440947] }]) [cert3440947]

theorem cert734160487481 : Nat.Prime 734160487481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 127, 20645683] }]) [cert20645683]

theorem cert18867924528261701 : Nat.Prime 18867924528261701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 257, 734160487481] }]) [cert734160487481]

theorem cert3999999999991480613 : Nat.Prime 3999999999991480613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 18867924528261701] }]) [cert18867924528261701]

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert1097209 : Nat.Prime 1097209 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 7, 311] }])

theorem cert67066832098043 : Nat.Prime 67066832098043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 23, 97, 103, 1097209] }]) [cert1097209]

theorem cert3999999999991480607 : Nat.Prime 3999999999991480607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 2711, 67066832098043] }]) [cert2711, cert67066832098043]

theorem cert2819 : Nat.Prime 2819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1409] }]) [cert1409]

theorem cert191693 : Nat.Prime 191693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 2819] }]) [cert2819]

theorem cert8089 : Nat.Prime 8089 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 337] }])

theorem cert17019257 : Nat.Prime 17019257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 263, 8089] }]) [cert8089]

theorem cert999999999997870117 : Nat.Prime 999999999997870117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 41, 89, 191693, 17019257] }]) [cert191693, cert17019257]

theorem cert3999999999991480469 : Nat.Prime 3999999999991480469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999997870117] }]) [cert999999999997870117]

theorem cert15359 : Nat.Prime 15359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 1097] }]) [cert1097]

theorem cert37717 : Nat.Prime 37717 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 449] }])

theorem cert6177606177593 : Nat.Prime 6177606177593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 43, 15359, 37717] }]) [cert15359, cert37717]

theorem cert308880308879651 : Nat.Prime 308880308879651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 6177606177593] }]) [cert6177606177593]

theorem cert3999999999991480451 : Nat.Prime 3999999999991480451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 37, 308880308879651] }]) [cert308880308879651]

theorem cert9382843 : Nat.Prime 9382843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 113, 659] }])

theorem cert7213 : Nat.Prime 7213 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 601] }])

theorem cert5409751 : Nat.Prime 5409751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7213] }]) [cert7213]

theorem cert119014523 : Nat.Prime 119014523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 5409751] }]) [cert5409751]

theorem cert3999999999991480399 : Nat.Prime 3999999999991480399 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 199, 9382843, 119014523] }]) [cert9382843, cert119014523]

theorem cert98227 : Nat.Prime 98227 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 107] }])

theorem cert2750357 : Nat.Prime 2750357 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 98227] }]) [cert98227]

theorem cert43627 : Nat.Prime 43627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 661] }])

theorem cert5085163121 : Nat.Prime 5085163121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 31, 47, 43627] }]) [cert43627]

theorem cert3999999999991480343 : Nat.Prime 3999999999991480343 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 13, 2750357, 5085163121] }]) [cert2750357, cert5085163121]

theorem cert3999999999991480321 : Nat.Prime 3999999999991480321 := by
  primality (cert := .witnesses [.lucas { root := 46, primeFactors := [2, 3, 5, 11, 19, 9734474681] }]) [cert9734474681]

theorem cert3407 : Nat.Prime 3407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 131] }])

theorem cert63929 : Nat.Prime 63929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 61, 131] }])

theorem cert100626419587 : Nat.Prime 100626419587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 3407, 63929] }]) [cert3407, cert63929]

theorem cert1999999999995740153 : Nat.Prime 1999999999995740153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 109, 991, 100626419587] }]) [cert100626419587]

theorem cert3999999999991480307 : Nat.Prime 3999999999991480307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999995740153] }]) [cert1999999999995740153]

theorem cert4871 : Nat.Prime 4871 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 487] }])

theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert4003 : Nat.Prime 4003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 29] }])

theorem cert30566909 : Nat.Prime 30566909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 83, 4003] }]) [cert4003]

theorem cert427936727 : Nat.Prime 427936727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 30566909] }]) [cert30566909]

theorem cert5702684824003 : Nat.Prime 5702684824003 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2221, 427936727] }]) [cert2221, cert427936727]

theorem cert666666666665246713 : Nat.Prime 666666666665246713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 4871, 5702684824003] }]) [cert4871, cert5702684824003]

theorem cert3999999999991480279 : Nat.Prime 3999999999991480279 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 666666666665246713] }]) [cert666666666665246713]

theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])

theorem cert18049 : Nat.Prime 18049 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 47] }])

theorem cert52389027401 : Nat.Prime 52389027401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 23, 631, 18049] }]) [cert18049]

theorem cert3999999999991480267 : Nat.Prime 3999999999991480267 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 83, 139, 1103, 52389027401] }]) [cert1103, cert52389027401]

theorem cert4621 : Nat.Prime 4621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert74831 : Nat.Prime 74831 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 1069] }]) [cert1069]

theorem cert6884453 : Nat.Prime 6884453 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 74831] }]) [cert74831]

theorem cert216403375892203 : Nat.Prime 216403375892203 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 191, 223, 6884453] }]) [cert6884453]

theorem cert3999999999991480253 : Nat.Prime 3999999999991480253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4621, 216403375892203] }]) [cert4621, cert216403375892203]

theorem cert43793 : Nat.Prime 43793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 23] }])

theorem cert1223 : Nat.Prime 1223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])

theorem cert2447 : Nat.Prime 2447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1223] }]) [cert1223]

theorem cert401309 : Nat.Prime 401309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 2447] }]) [cert2447]

theorem cert3001 : Nat.Prime 3001 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5] }])

theorem cert36013 : Nat.Prime 36013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3001] }]) [cert3001]

theorem cert28450271 : Nat.Prime 28450271 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 79, 36013] }]) [cert36013]

theorem cert3999999999991480217 : Nat.Prime 3999999999991480217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43793, 401309, 28450271] }]) [cert43793, cert401309, cert28450271]

theorem cert32467 : Nat.Prime 32467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 773] }])

theorem cert5741 : Nat.Prime 5741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 41] }])

theorem cert340395373 : Nat.Prime 340395373 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 61, 5741] }]) [cert5741]

theorem cert3999999999991480159 : Nat.Prime 3999999999991480159 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 179, 337, 32467, 340395373] }]) [cert32467, cert340395373]

theorem cert19867 : Nat.Prime 19867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 43] }])

theorem cert15331 : Nat.Prime 15331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 73] }])

theorem cert34832033 : Nat.Prime 34832033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 15331] }]) [cert15331]

theorem cert441501103751819 : Nat.Prime 441501103751819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 19867, 34832033] }]) [cert19867, cert34832033]

theorem cert3999999999991480141 : Nat.Prime 3999999999991480141 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 151, 441501103751819] }]) [cert441501103751819]

theorem cert5261 : Nat.Prime 5261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 263] }])

theorem cert50261 : Nat.Prime 50261 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 359] }])

theorem cert100523 : Nat.Prime 100523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 50261] }]) [cert50261]

theorem cert2833 : Nat.Prime 2833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59] }])

theorem cert67993 : Nat.Prime 67993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2833] }]) [cert2833]

theorem cert407959 : Nat.Prime 407959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 67993] }]) [cert67993]

theorem cert380155863903391 : Nat.Prime 380155863903391 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 103, 100523, 407959] }]) [cert100523, cert407959]

theorem cert3999999999991480103 : Nat.Prime 3999999999991480103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5261, 380155863903391] }]) [cert5261, cert380155863903391]

theorem cert5167 : Nat.Prime 5167 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 41] }])

theorem cert2011 : Nat.Prime 2011 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 67] }])

theorem cert253387 : Nat.Prime 253387 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 2011] }]) [cert2011]

theorem cert153929 : Nat.Prime 153929 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 71, 271] }])

theorem cert509197133 : Nat.Prime 509197133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 827, 153929] }]) [cert153929]

theorem cert3999999999991479943 : Nat.Prime 3999999999991479943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5167, 253387, 509197133] }]) [cert5167, cert253387, cert509197133]

theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])

theorem cert26513 : Nat.Prime 26513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1657] }]) [cert1657]

theorem cert201576847 : Nat.Prime 201576847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151, 271, 821] }])

theorem cert3999999999991479907 : Nat.Prime 3999999999991479907 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79, 1579, 26513, 201576847] }]) [cert1579, cert26513, cert201576847]

theorem cert1291 : Nat.Prime 1291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43] }])

theorem cert4001 : Nat.Prime 4001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert992249 : Nat.Prime 992249 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 4001] }]) [cert4001]

theorem cert11633 : Nat.Prime 11633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 727] }])

theorem cert60049547 : Nat.Prime 60049547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 89, 11633] }]) [cert11633]

theorem cert3999999999991479797 : Nat.Prime 3999999999991479797 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 1291, 992249, 60049547] }]) [cert1291, cert992249, cert60049547]

theorem cert1662653 : Nat.Prime 1662653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 131, 167] }])

theorem cert17609381 : Nat.Prime 17609381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 97, 313] }])

theorem cert133333333333049323 : Nat.Prime 133333333333049323 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 23, 1662653, 17609381] }]) [cert1662653, cert17609381]

theorem cert3999999999991479691 : Nat.Prime 3999999999991479691 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 133333333333049323] }]) [cert133333333333049323]

theorem cert1249 : Nat.Prime 1249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13] }])

theorem cert5519 : Nat.Prime 5519 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 31, 89] }])

theorem cert77267 : Nat.Prime 77267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 5519] }]) [cert5519]

theorem cert4229387 : Nat.Prime 4229387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 103, 419] }])

theorem cert592114181 : Nat.Prime 592114181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 4229387] }]) [cert4229387]

theorem cert3999999999991479611 : Nat.Prime 3999999999991479611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 1249, 77267, 592114181] }]) [cert1249, cert77267, cert592114181]

theorem cert12846433 : Nat.Prime 12846433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 7043] }]) [cert7043]

theorem cert12113 : Nat.Prime 12113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 757] }])

theorem cert15568523963 : Nat.Prime 15568523963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 149, 227, 12113] }]) [cert12113]

theorem cert3999999999991479581 : Nat.Prime 3999999999991479581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 12846433, 15568523963] }]) [cert12846433, cert15568523963]

theorem cert4049 : Nat.Prime 4049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert16589779 : Nat.Prime 16589779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 89, 661] }])

theorem cert1143400748239 : Nat.Prime 1143400748239 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 547, 16589779] }]) [cert16589779]

theorem cert82324853873209 : Nat.Prime 82324853873209 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1143400748239] }]) [cert1143400748239]

theorem cert3999999999991478893 : Nat.Prime 3999999999991478893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4049, 82324853873209] }]) [cert4049, cert82324853873209]

theorem cert2241697 : Nat.Prime 2241697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 1229] }]) [cert1229]

theorem cert3539 : Nat.Prime 3539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 61] }])

theorem cert7079 : Nat.Prime 7079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3539] }]) [cert3539]

theorem cert89218123591 : Nat.Prime 89218123591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61, 71, 97, 7079] }]) [cert7079]

theorem cert1999999999995739271 : Nat.Prime 1999999999995739271 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 5, 2241697, 89218123591] }]) [cert2241697, cert89218123591]

theorem cert3999999999991478543 : Nat.Prime 3999999999991478543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1999999999995739271] }]) [cert1999999999995739271]

end Rolled16Anchors
