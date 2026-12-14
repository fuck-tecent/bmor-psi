import Mathlib.Tactic.Primality
namespace Rolled10Anchors
theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert68437 : Nat.Prime 68437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1901] }]) [cert1901]

theorem cert8179 : Nat.Prime 8179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 47] }])

theorem cert490741 : Nat.Prime 490741 := by
  primality (cert := .witnesses [.lucas { root := 18, primeFactors := [2, 3, 5, 8179] }]) [cert8179]

theorem cert99251 : Nat.Prime 99251 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 397] }])

theorem cert794009 : Nat.Prime 794009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 99251] }]) [cert99251]

theorem cert3999999999941152951 : Nat.Prime 3999999999941152951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 68437, 490741, 794009] }]) [cert68437, cert490741, cert794009]

theorem cert1523 : Nat.Prime 1523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 761] }])

theorem cert1218401 : Nat.Prime 1218401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1523] }]) [cert1523]

theorem cert5953 : Nat.Prime 5953 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 31] }])

theorem cert7263255301 : Nat.Prime 7263255301 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 7, 83, 5953] }]) [cert5953]

theorem cert3999999999941152853 : Nat.Prime 3999999999941152853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 1218401, 7263255301] }]) [cert1218401, cert7263255301]

theorem cert1669 : Nat.Prime 1669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 139] }])

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert10331 : Nat.Prime 10331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1033] }]) [cert1033]

theorem cert17959 : Nat.Prime 17959 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 41, 73] }])

theorem cert25974820061 : Nat.Prime 25974820061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 10331, 17959] }]) [cert10331, cert17959]

theorem cert3999999999941152813 : Nat.Prime 3999999999941152813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 233, 1669, 25974820061] }]) [cert1669, cert25974820061]

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert17203 : Nat.Prime 17203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 61] }])

theorem cert7673 : Nat.Prime 7673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 137] }])

theorem cert3330083 : Nat.Prime 3330083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 31, 7673] }]) [cert7673]

theorem cert25316455695830081 : Nat.Prime 25316455695830081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1381, 17203, 3330083] }]) [cert1381, cert17203, cert3330083]

theorem cert3999999999941152799 : Nat.Prime 3999999999941152799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 79, 25316455695830081] }]) [cert25316455695830081]

theorem cert218641 : Nat.Prime 218641 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 911] }])

theorem cert4073 : Nat.Prime 4073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 509] }])

theorem cert8147 : Nat.Prime 8147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4073] }]) [cert4073]

theorem cert203023241 : Nat.Prime 203023241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 89, 8147] }]) [cert8147]

theorem cert406046483 : Nat.Prime 406046483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 203023241] }]) [cert203023241]

theorem cert3999999999941152769 : Nat.Prime 3999999999941152769 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 11, 218641, 406046483] }]) [cert218641, cert406046483]

theorem cert1163 : Nat.Prime 1163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 83] }])

theorem cert6359 : Nat.Prime 6359 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 11, 17] }])

theorem cert969131 : Nat.Prime 969131 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 199, 487] }])

theorem cert7753049 : Nat.Prime 7753049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 969131] }]) [cert969131]

theorem cert3999999999941152747 : Nat.Prime 3999999999941152747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 151, 1163, 6359, 7753049] }]) [cert1163, cert6359, cert7753049]

theorem cert4129 : Nat.Prime 4129 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 43] }])

theorem cert74323 : Nat.Prime 74323 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 4129] }]) [cert4129]

theorem cert69863621 : Nat.Prime 69863621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 74323] }]) [cert74323]

theorem cert6427 : Nat.Prime 6427 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17] }])

theorem cert4280383 : Nat.Prime 4280383 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 6427] }]) [cert6427]

theorem cert68486129 : Nat.Prime 68486129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4280383] }]) [cert4280383]

theorem cert136972259 : Nat.Prime 136972259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 68486129] }]) [cert68486129]

theorem cert3999999999941152703 : Nat.Prime 3999999999941152703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 19, 69863621, 136972259] }]) [cert69863621, cert136972259]

theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])

theorem cert2633 : Nat.Prime 2633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47] }])

theorem cert147449 : Nat.Prime 147449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 2633] }]) [cert2633]

theorem cert9907 : Nat.Prime 9907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 127] }])

theorem cert594421 : Nat.Prime 594421 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 9907] }]) [cert9907]

theorem cert3074345413 : Nat.Prime 3074345413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 431, 594421] }]) [cert594421]

theorem cert12297381653 : Nat.Prime 12297381653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3074345413] }]) [cert3074345413]

theorem cert3999999999941152583 : Nat.Prime 3999999999941152583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1103, 147449, 12297381653] }]) [cert1103, cert147449, cert12297381653]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert5189 : Nat.Prime 5189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1297] }]) [cert1297]

theorem cert5119 : Nat.Prime 5119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 853] }])

theorem cert92143 : Nat.Prime 92143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 5119] }]) [cert5119]

theorem cert552859 : Nat.Prime 552859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 92143] }]) [cert92143]

theorem cert15480053 : Nat.Prime 15480053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 552859] }]) [cert552859]

theorem cert1829826166487261 : Nat.Prime 1829826166487261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 67, 5189, 15480053] }]) [cert5189, cert15480053]

theorem cert3999999999941152547 : Nat.Prime 3999999999941152547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1093, 1829826166487261] }]) [cert1093, cert1829826166487261]

theorem cert3673 : Nat.Prime 3673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17] }])

theorem cert17539 : Nat.Prime 17539 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 79] }])

theorem cert2297 : Nat.Prime 2297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 41] }])

theorem cert2149993 : Nat.Prime 2149993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 2297] }]) [cert2297]

theorem cert7761474731 : Nat.Prime 7761474731 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 19, 2149993] }]) [cert2149993]

theorem cert3999999999941152457 : Nat.Prime 3999999999941152457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3673, 17539, 7761474731] }]) [cert3673, cert17539, cert7761474731]

theorem cert7129 : Nat.Prime 7129 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert15973 : Nat.Prime 15973 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert3023 : Nat.Prime 3023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1511] }]) [cert1511]

theorem cert36277 : Nat.Prime 36277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3023] }]) [cert3023]

theorem cert3999999999941152373 : Nat.Prime 3999999999941152373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 59, 373, 7129, 15973, 36277] }]) [cert7129, cert15973, cert36277]

theorem cert161453 : Nat.Prime 161453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 181, 223] }])

theorem cert2333 : Nat.Prime 2333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53] }])

theorem cert139981 : Nat.Prime 139981 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 2333] }]) [cert2333]

theorem cert839887 : Nat.Prime 839887 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 139981] }]) [cert139981]

theorem cert1474901 : Nat.Prime 1474901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 43] }])

theorem cert2949803 : Nat.Prime 2949803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1474901] }]) [cert1474901]

theorem cert3999999999941152331 : Nat.Prime 3999999999941152331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 161453, 839887, 2949803] }]) [cert161453, cert839887, cert2949803]

theorem cert4549 : Nat.Prime 4549 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 379] }])

theorem cert45491 : Nat.Prime 45491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 4549] }]) [cert4549]

theorem cert294293 : Nat.Prime 294293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 43, 59] }])

theorem cert2987821 : Nat.Prime 2987821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 503] }])

theorem cert3999999999941152301 : Nat.Prime 3999999999941152301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 45491, 294293, 2987821] }]) [cert45491, cert294293, cert2987821]

theorem cert21433 : Nat.Prime 21433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 47] }])

theorem cert85733 : Nat.Prime 85733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21433] }]) [cert21433]

theorem cert171467 : Nat.Prime 171467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 85733] }]) [cert85733]

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert1011450917 : Nat.Prime 1011450917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 73, 419, 1181] }]) [cert1181]

theorem cert3999999999941152297 : Nat.Prime 3999999999941152297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 171467, 1011450917] }]) [cert171467, cert1011450917]

theorem cert15161 : Nat.Prime 15161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 379] }])

theorem cert16193 : Nat.Prime 16193 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 23] }])

theorem cert97159 : Nat.Prime 97159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 16193] }]) [cert16193]

theorem cert110566943 : Nat.Prime 110566943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 569, 97159] }]) [cert97159]

theorem cert4397247323111 : Nat.Prime 4397247323111 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 41, 97, 110566943] }]) [cert110566943]

theorem cert3999999999941152261 : Nat.Prime 3999999999941152261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 15161, 4397247323111] }]) [cert15161, cert4397247323111]

theorem cert4326859 : Nat.Prime 4326859 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 29, 307] }])

theorem cert51922309 : Nat.Prime 51922309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4326859] }]) [cert4326859]

theorem cert21011 : Nat.Prime 21011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 191] }])

theorem cert389081699 : Nat.Prime 389081699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 197, 21011] }]) [cert21011]

theorem cert3999999999941152219 : Nat.Prime 3999999999941152219 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 11, 51922309, 389081699] }]) [cert51922309, cert389081699]

theorem cert8821 : Nat.Prime 8821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7] }])

theorem cert69497 : Nat.Prime 69497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 73] }])

theorem cert30995663 : Nat.Prime 30995663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 223, 69497] }]) [cert69497]

theorem cert78481018717 : Nat.Prime 78481018717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 211, 30995663] }]) [cert30995663]

theorem cert3999999999941152147 : Nat.Prime 3999999999941152147 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 107, 8821, 78481018717] }]) [cert8821, cert78481018717]

theorem cert2741 : Nat.Prime 2741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 137] }])

theorem cert5483 : Nat.Prime 5483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2741] }]) [cert2741]

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert24373 : Nat.Prime 24373 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 677] }])

theorem cert50257127 : Nat.Prime 50257127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1031, 24373] }]) [cert1031, cert24373]

theorem cert1526208432737 : Nat.Prime 1526208432737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 73, 50257127] }]) [cert50257127]

theorem cert3999999999941152139 : Nat.Prime 3999999999941152139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 239, 5483, 1526208432737] }]) [cert5483, cert1526208432737]

theorem cert2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])

theorem cert1237 : Nat.Prime 1237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])

theorem cert606131 : Nat.Prime 606131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 1237] }]) [cert1237]

theorem cert27290761 : Nat.Prime 27290761 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 7, 53, 613] }])

theorem cert3999999999941152093 : Nat.Prime 3999999999941152093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2239, 606131, 27290761] }]) [cert2239, cert606131, cert27290761]

theorem cert90599 : Nat.Prime 90599 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 97, 467] }])

theorem cert36601997 : Nat.Prime 36601997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 90599] }]) [cert90599]

theorem cert219731 : Nat.Prime 219731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 43, 73] }])

theorem cert46582973 : Nat.Prime 46582973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 219731] }]) [cert219731]

theorem cert3999999999941152027 : Nat.Prime 3999999999941152027 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 23, 36601997, 46582973] }]) [cert36601997, cert46582973]

theorem cert478493 : Nat.Prime 478493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 743] }])

theorem cert5741917 : Nat.Prime 5741917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 478493] }]) [cert478493]

theorem cert21683 : Nat.Prime 21683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 293] }])

theorem cert21769733 : Nat.Prime 21769733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 251, 21683] }]) [cert21683]

theorem cert3999999999941152001 : Nat.Prime 3999999999941152001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 5741917, 21769733] }]) [cert5741917, cert21769733]

theorem cert2791 : Nat.Prime 2791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 31] }])

theorem cert396323 : Nat.Prime 396323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 2791] }]) [cert2791]

theorem cert731047 : Nat.Prime 731047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 89] }])

theorem cert3999999999941151883 : Nat.Prime 3999999999941151883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 263, 673, 396323, 731047] }]) [cert396323, cert731047]

theorem cert12043 : Nat.Prime 12043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])

theorem cert1913 : Nat.Prime 1913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])

theorem cert922067 : Nat.Prime 922067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 241, 1913] }]) [cert1913]

theorem cert56588291881577 : Nat.Prime 56588291881577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 12043, 922067] }]) [cert12043, cert922067]

theorem cert3999999999941151823 : Nat.Prime 3999999999941151823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 17, 56588291881577] }]) [cert56588291881577]

theorem cert18121 : Nat.Prime 18121 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 151] }])

theorem cert4296271649 : Nat.Prime 4296271649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 239, 18121] }]) [cert18121]

theorem cert2331002330968037 : Nat.Prime 2331002330968037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 59, 4296271649] }]) [cert4296271649]

theorem cert13986013985808223 : Nat.Prime 13986013985808223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2331002330968037] }]) [cert2331002330968037]

theorem cert3999999999941151779 : Nat.Prime 3999999999941151779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 13986013985808223] }]) [cert13986013985808223]

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert8779 : Nat.Prime 8779 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 11, 19] }])

theorem cert619604263 : Nat.Prime 619604263 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1307, 8779] }]) [cert1307, cert8779]

theorem cert58242800723 : Nat.Prime 58242800723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 619604263] }]) [cert619604263]

theorem cert1863769623137 : Nat.Prime 1863769623137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 58242800723] }]) [cert58242800723]

theorem cert3999999999941151757 : Nat.Prime 3999999999941151757 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 71, 229, 1863769623137] }]) [cert1863769623137]

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]

theorem cert4079 : Nat.Prime 4079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2039] }]) [cert2039]

theorem cert43067 : Nat.Prime 43067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 353] }])

theorem cert183587 : Nat.Prime 183587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 23, 307] }])

theorem cert3999999999941151749 : Nat.Prime 3999999999941151749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 307, 4079, 43067, 183587] }]) [cert4079, cert43067, cert183587]

theorem cert1987 : Nat.Prime 1987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])

theorem cert1621 : Nat.Prime 1621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5] }])

theorem cert78779 : Nat.Prime 78779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 331] }])

theorem cert157559 : Nat.Prime 157559 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 78779] }]) [cert78779]

theorem cert1260473 : Nat.Prime 1260473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 157559] }]) [cert157559]

theorem cert4086453467 : Nat.Prime 4086453467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1621, 1260473] }]) [cert1621, cert1260473]

theorem cert24518720803 : Nat.Prime 24518720803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4086453467] }]) [cert4086453467]

theorem cert539411857667 : Nat.Prime 539411857667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 24518720803] }]) [cert24518720803]

theorem cert3236471146003 : Nat.Prime 3236471146003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 539411857667] }]) [cert539411857667]

theorem cert3999999999941151743 : Nat.Prime 3999999999941151743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 311, 1987, 3236471146003] }]) [cert1987, cert3236471146003]

theorem cert108727 : Nat.Prime 108727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 18121] }]) [cert18121]

theorem cert1979 : Nat.Prime 1979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43] }])

theorem cert2212523 : Nat.Prime 2212523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43, 1979] }]) [cert1979]

theorem cert505178075264101 : Nat.Prime 505178075264101 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 108727, 2212523] }]) [cert108727, cert2212523]

theorem cert3999999999941151719 : Nat.Prime 3999999999941151719 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 37, 107, 505178075264101] }]) [cert505178075264101]

theorem cert17957 : Nat.Prime 17957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67] }])

theorem cert27073 : Nat.Prime 27073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47] }])

theorem cert6605813 : Nat.Prime 6605813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 27073] }]) [cert27073]

theorem cert132116261 : Nat.Prime 132116261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 6605813] }]) [cert6605813]

theorem cert96180638009 : Nat.Prime 96180638009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 132116261] }]) [cert132116261]

theorem cert3999999999941151709 : Nat.Prime 3999999999941151709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 193, 17957, 96180638009] }]) [cert17957, cert96180638009]

theorem cert18899 : Nat.Prime 18899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 859] }])

theorem cert37799 : Nat.Prime 37799 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 18899] }]) [cert18899]

theorem cert17053 : Nat.Prime 17053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert511591 : Nat.Prime 511591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17053] }]) [cert17053]

theorem cert1724061671 : Nat.Prime 1724061671 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 337, 511591] }]) [cert511591]

theorem cert320675470807 : Nat.Prime 320675470807 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 1724061671] }]) [cert1724061671]

theorem cert3999999999941151691 : Nat.Prime 3999999999941151691 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 37799, 320675470807] }]) [cert37799, cert320675470807]

theorem cert3253 : Nat.Prime 3253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 271] }])

theorem cert67589 : Nat.Prime 67589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 277] }])

theorem cert13788157 : Nat.Prime 13788157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 67589] }]) [cert67589]

theorem cert399999999994115167 : Nat.Prime 399999999994115167 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 239, 691, 3253, 13788157] }]) [cert3253, cert13788157]

theorem cert3999999999941151671 : Nat.Prime 3999999999941151671 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 399999999994115167] }]) [cert399999999994115167]

theorem cert1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])

theorem cert1931 : Nat.Prime 1931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])

theorem cert417097 : Nat.Prime 417097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1931] }]) [cert1931]

theorem cert6673553 : Nat.Prime 6673553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 417097] }]) [cert417097]

theorem cert19777 : Nat.Prime 19777 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 103] }])

theorem cert5339791 : Nat.Prime 5339791 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 19777] }]) [cert19777]

theorem cert64077493 : Nat.Prime 64077493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5339791] }]) [cert5339791]

theorem cert3999999999941151667 : Nat.Prime 3999999999941151667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1559, 6673553, 64077493] }]) [cert1559, cert6673553, cert64077493]

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert3121 : Nat.Prime 3121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert56179 : Nat.Prime 56179 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3121] }]) [cert3121]

theorem cert1613 : Nat.Prime 1613 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])

theorem cert44260721 : Nat.Prime 44260721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 1613] }]) [cert1613]

theorem cert3999999999941151649 : Nat.Prime 3999999999941151649 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 13, 1289, 56179, 44260721] }]) [cert1289, cert56179, cert44260721]

theorem cert1087 : Nat.Prime 1087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert1497337 : Nat.Prime 1497337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 89, 701] }])

theorem cert597907324355927 : Nat.Prime 597907324355927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 71, 199, 1087, 1497337] }]) [cert1087, cert1497337]

theorem cert3999999999941151631 : Nat.Prime 3999999999941151631 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 223, 597907324355927] }]) [cert597907324355927]

theorem cert3347 : Nat.Prime 3347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 239] }])

theorem cert26777 : Nat.Prime 26777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3347] }]) [cert3347]

theorem cert39581 : Nat.Prime 39581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1979] }]) [cert1979]

theorem cert177006233 : Nat.Prime 177006233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 43, 39581] }]) [cert39581]

theorem cert18672741531637 : Nat.Prime 18672741531637 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 149, 177006233] }]) [cert177006233]

theorem cert3999999999941151593 : Nat.Prime 3999999999941151593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 26777, 18672741531637] }]) [cert26777, cert18672741531637]

theorem cert2179 : Nat.Prime 2179 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert119827 : Nat.Prime 119827 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 317] }])

theorem cert479309 : Nat.Prime 479309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 119827] }]) [cert119827]

theorem cert1269210233 : Nat.Prime 1269210233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 331, 479309] }]) [cert479309]

theorem cert3999999999941151553 : Nat.Prime 3999999999941151553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 2179, 1269210233] }]) [cert2179, cert1269210233]

theorem cert3823 : Nat.Prime 3823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13] }])

theorem cert1587554273 : Nat.Prime 1587554273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 683, 3823] }]) [cert3823]

theorem cert77145612342163 : Nat.Prime 77145612342163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 89, 1587554273] }]) [cert1587554273]

theorem cert3999999999941151551 : Nat.Prime 3999999999941151551 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17, 61, 77145612342163] }]) [cert77145612342163]

theorem cert1433 : Nat.Prime 1433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 179] }])

theorem cert816929 : Nat.Prime 816929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 521] }])

theorem cert88228333 : Nat.Prime 88228333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 816929] }]) [cert816929]

theorem cert18880863263 : Nat.Prime 18880863263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 107, 88228333] }]) [cert88228333]

theorem cert41666666666053661 : Nat.Prime 41666666666053661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11, 1433, 18880863263] }]) [cert1433, cert18880863263]

theorem cert3999999999941151457 : Nat.Prime 3999999999941151457 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 41666666666053661] }]) [cert41666666666053661]

theorem cert3571 : Nat.Prime 3571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17] }])

theorem cert2131 : Nat.Prime 2131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert115901 : Nat.Prime 115901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 61] }])

theorem cert886182291229 : Nat.Prime 886182291229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 23, 2131, 115901] }]) [cert2131, cert115901]

theorem cert3999999999941151377 : Nat.Prime 3999999999941151377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 79, 3571, 886182291229] }]) [cert3571, cert886182291229]

theorem cert11351749 : Nat.Prime 11351749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 691] }])

theorem cert1271395889 : Nat.Prime 1271395889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11351749] }]) [cert11351749]

theorem cert10171167113 : Nat.Prime 10171167113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1271395889] }]) [cert1271395889]

theorem cert13568336928743 : Nat.Prime 13568336928743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 29, 10171167113] }]) [cert10171167113]

theorem cert3999999999941151373 : Nat.Prime 3999999999941151373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 431, 13568336928743] }]) [cert13568336928743]

theorem cert2399 : Nat.Prime 2399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 109] }])

theorem cert4799 : Nat.Prime 4799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2399] }]) [cert2399]

theorem cert1951 : Nat.Prime 1951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])

theorem cert81943 : Nat.Prime 81943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1951] }]) [cert1951]

theorem cert2949949 : Nat.Prime 2949949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 81943] }]) [cert81943]

theorem cert11799797 : Nat.Prime 11799797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2949949] }]) [cert2949949]

theorem cert926118867343 : Nat.Prime 926118867343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 103, 127, 11799797] }]) [cert11799797]

theorem cert3999999999941151301 : Nat.Prime 3999999999941151301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 4799, 926118867343] }]) [cert4799, cert926118867343]

theorem cert2581963 : Nat.Prime 2581963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 653, 659] }])

theorem cert10327853 : Nat.Prime 10327853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2581963] }]) [cert2581963]

theorem cert1396529 : Nat.Prime 1396529 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 37, 337] }])

theorem cert337960019 : Nat.Prime 337960019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1396529] }]) [cert1396529]

theorem cert3999999999941151223 : Nat.Prime 3999999999941151223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 191, 10327853, 337960019] }]) [cert10327853, cert337960019]

theorem cert2003 : Nat.Prime 2003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13] }])

theorem cert100151 : Nat.Prime 100151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 2003] }]) [cert2003]

theorem cert45779 : Nat.Prime 45779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 487] }])

theorem cert15473303 : Nat.Prime 15473303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 45779] }]) [cert45779]

theorem cert30946607 : Nat.Prime 30946607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 15473303] }]) [cert15473303]

theorem cert557038927 : Nat.Prime 557038927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 30946607] }]) [cert30946607]

theorem cert19969845532951 : Nat.Prime 19969845532951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 239, 557038927] }]) [cert557038927]

theorem cert3999999999941151203 : Nat.Prime 3999999999941151203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 100151, 19969845532951] }]) [cert100151, cert19969845532951]

theorem cert2543 : Nat.Prime 2543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 41] }])

theorem cert5087 : Nat.Prime 5087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2543] }]) [cert2543]

theorem cert1091399 : Nat.Prime 1091399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 11, 19, 373] }])

theorem cert1675507 : Nat.Prime 1675507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 41, 139] }])

end Rolled10Anchors
