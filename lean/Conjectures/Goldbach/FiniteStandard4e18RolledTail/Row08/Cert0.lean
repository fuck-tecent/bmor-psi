import Mathlib.Tactic.Primality
namespace Rolled08Anchors
theorem cert4813537 : Nat.Prime 4813537 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 13, 19, 29] }])

theorem cert210299 : Nat.Prime 210299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 79] }])

theorem cert7289383939 : Nat.Prime 7289383939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 109, 210299] }]) [cert210299]

theorem cert3999999999924375703 : Nat.Prime 3999999999924375703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 4813537, 7289383939] }]) [cert4813537, cert7289383939]

theorem cert2423 : Nat.Prime 2423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 173] }])

theorem cert18793 : Nat.Prime 18793 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29] }])

theorem cert266559913 : Nat.Prime 266559913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 197, 18793] }]) [cert18793]

theorem cert6397437913 : Nat.Prime 6397437913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 266559913] }]) [cert266559913]

theorem cert3999999999924375553 : Nat.Prime 3999999999924375553 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 2423, 6397437913] }]) [cert2423, cert6397437913]

theorem cert1613 : Nat.Prime 1613 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])

theorem cert1949 : Nat.Prime 1949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 487] }])

theorem cert5310401321 : Nat.Prime 5310401321 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 37, 263, 1949] }]) [cert1949]

theorem cert3999999999924375541 : Nat.Prime 3999999999924375541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43, 181, 1613, 5310401321] }]) [cert1613, cert5310401321]

theorem cert470663 : Nat.Prime 470663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 109, 127] }])

theorem cert24077 : Nat.Prime 24077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 463] }])

theorem cert721202459 : Nat.Prime 721202459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 881, 24077] }]) [cert24077]

theorem cert3999999999924375529 : Nat.Prime 3999999999924375529 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 491, 470663, 721202459] }]) [cert470663, cert721202459]

theorem cert3371 : Nat.Prime 3371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 337] }])

theorem cert2123731 : Nat.Prime 2123731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 3371] }]) [cert3371]

theorem cert6473 : Nat.Prime 6473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 809] }])

theorem cert445899079 : Nat.Prime 445899079 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 43, 89, 6473] }]) [cert6473]

theorem cert117717356857 : Nat.Prime 117717356857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 445899079] }]) [cert445899079]

theorem cert999999999981093869 : Nat.Prime 999999999981093869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2123731, 117717356857] }]) [cert2123731, cert117717356857]

theorem cert1999999999962187739 : Nat.Prime 1999999999962187739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999981093869] }]) [cert999999999981093869]

theorem cert3999999999924375479 : Nat.Prime 3999999999924375479 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1999999999962187739] }]) [cert1999999999962187739]

theorem cert268003 : Nat.Prime 268003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 709] }])

theorem cert1929913 : Nat.Prime 1929913 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 97, 829] }])

theorem cert4118434343 : Nat.Prime 4118434343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 97, 1929913] }]) [cert1929913]

theorem cert8236868687 : Nat.Prime 8236868687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4118434343] }]) [cert4118434343]

theorem cert4415011037444123 : Nat.Prime 4415011037444123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 268003, 8236868687] }]) [cert268003, cert8236868687]

theorem cert3999999999924375439 : Nat.Prime 3999999999924375439 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 151, 4415011037444123] }]) [cert4415011037444123]

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])

theorem cert17627 : Nat.Prime 17627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1259] }]) [cert1259]

theorem cert3842687 : Nat.Prime 3842687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 109, 17627] }]) [cert17627]

theorem cert2178649237431577 : Nat.Prime 2178649237431577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 19, 1051, 3842687] }]) [cert1051, cert3842687]

theorem cert3999999999924375373 : Nat.Prime 3999999999924375373 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 2178649237431577] }]) [cert2178649237431577]

theorem cert1787 : Nat.Prime 1787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 47] }])

theorem cert64333 : Nat.Prime 64333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1787] }]) [cert1787]

theorem cert24223 : Nat.Prime 24223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 367] }])

theorem cert290677 : Nat.Prime 290677 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 24223] }]) [cert24223]

theorem cert1744063 : Nat.Prime 1744063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 290677] }]) [cert290677]

theorem cert320907593 : Nat.Prime 320907593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 1744063] }]) [cert1744063]

theorem cert75092376763 : Nat.Prime 75092376763 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 13, 320907593] }]) [cert320907593]

theorem cert450554260579 : Nat.Prime 450554260579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 75092376763] }]) [cert75092376763]

theorem cert3999999999924375367 : Nat.Prime 3999999999924375367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 64333, 450554260579] }]) [cert64333, cert450554260579]

theorem cert3917 : Nat.Prime 3917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 89] }])

theorem cert1558967 : Nat.Prime 1558967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 199, 3917] }]) [cert3917]

theorem cert1987 : Nat.Prime 1987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])

theorem cert31793 : Nat.Prime 31793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1987] }]) [cert1987]

theorem cert445103 : Nat.Prime 445103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 31793] }]) [cert31793]

theorem cert5172987067 : Nat.Prime 5172987067 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 149, 445103] }]) [cert445103]

theorem cert499999999990546919 : Nat.Prime 499999999990546919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 31, 1558967, 5172987067] }]) [cert1558967, cert5172987067]

theorem cert3999999999924375353 : Nat.Prime 3999999999924375353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999990546919] }]) [cert499999999990546919]

theorem cert4483 : Nat.Prime 4483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83] }])

theorem cert10301 : Nat.Prime 10301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 103] }])

theorem cert10891 : Nat.Prime 10891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11] }])

theorem cert22675063 : Nat.Prime 22675063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 347, 10891] }]) [cert10891]

theorem cert467151647927 : Nat.Prime 467151647927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 10301, 22675063] }]) [cert10301, cert22675063]

theorem cert3999999999924375311 : Nat.Prime 3999999999924375311 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 191, 4483, 467151647927] }]) [cert4483, cert467151647927]

theorem cert7043 : Nat.Prime 7043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 503] }])

theorem cert36943 : Nat.Prime 36943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 131] }])

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert7686703819 : Nat.Prime 7686703819 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 61, 251, 1033] }]) [cert1033]

theorem cert3999999999924375263 : Nat.Prime 3999999999924375263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7043, 36943, 7686703819] }]) [cert7043, cert36943, cert7686703819]

theorem cert20759 : Nat.Prime 20759 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 97, 107] }])

theorem cert39953 : Nat.Prime 39953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 227] }])

theorem cert79907 : Nat.Prime 79907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 39953] }]) [cert39953]

theorem cert3389 : Nat.Prime 3389 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11] }])

theorem cert6779 : Nat.Prime 6779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3389] }]) [cert3389]

theorem cert94907 : Nat.Prime 94907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 6779] }]) [cert6779]

theorem cert75356159 : Nat.Prime 75356159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 397, 94907] }]) [cert94907]

theorem cert150712319 : Nat.Prime 150712319 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 75356159] }]) [cert75356159]

theorem cert301424639 : Nat.Prime 301424639 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 150712319] }]) [cert150712319]

theorem cert3999999999924375257 : Nat.Prime 3999999999924375257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 20759, 79907, 301424639] }]) [cert20759, cert79907, cert301424639]

theorem cert1699 : Nat.Prime 1699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 283] }])

theorem cert1951 : Nat.Prime 1951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])

theorem cert81943 : Nat.Prime 81943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1951] }]) [cert1951]

theorem cert725537 : Nat.Prime 725537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 41, 79] }])

theorem cert239427211 : Nat.Prime 239427211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 725537] }]) [cert725537]

theorem cert3999999999924375241 : Nat.Prime 3999999999924375241 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 1699, 81943, 239427211] }]) [cert1699, cert81943, cert239427211]

theorem cert50350637 : Nat.Prime 50350637 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 37, 53, 131] }])

theorem cert34238433161 : Nat.Prime 34238433161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 50350637] }]) [cert50350637]

theorem cert42729564584929 : Nat.Prime 42729564584929 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 34238433161] }]) [cert34238433161]

theorem cert2478314745925883 : Nat.Prime 2478314745925883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 42729564584929] }]) [cert42729564584929]

theorem cert3999999999924375163 : Nat.Prime 3999999999924375163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 269, 2478314745925883] }]) [cert2478314745925883]

theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert7331 : Nat.Prime 7331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 733] }])

theorem cert87973 : Nat.Prime 87973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7331] }]) [cert7331]

theorem cert1935407 : Nat.Prime 1935407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 87973] }]) [cert87973]

theorem cert247732097 : Nat.Prime 247732097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1935407] }]) [cert1935407]

theorem cert14305537673363 : Nat.Prime 14305537673363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 2221, 247732097] }]) [cert2221, cert247732097]

theorem cert3999999999924375157 : Nat.Prime 3999999999924375157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 863, 14305537673363] }]) [cert14305537673363]

theorem cert6159677 : Nat.Prime 6159677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 41, 71] }])

theorem cert15004973173 : Nat.Prime 15004973173 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 29, 6159677] }]) [cert6159677]

theorem cert3999999999924375133 : Nat.Prime 3999999999924375133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 59, 149, 15004973173] }]) [cert15004973173]

theorem cert2131 : Nat.Prime 2131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert161957 : Nat.Prime 161957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 2131] }]) [cert2131]

theorem cert44917 : Nat.Prime 44917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 197] }])

theorem cert354305297 : Nat.Prime 354305297 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 29, 44917] }]) [cert44917]

theorem cert12348956821639 : Nat.Prime 12348956821639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 157, 354305297] }]) [cert354305297]

theorem cert3999999999924375047 : Nat.Prime 3999999999924375047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 161957, 12348956821639] }]) [cert161957, cert12348956821639]

theorem cert27271 : Nat.Prime 27271 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 101] }])

theorem cert52389509 : Nat.Prime 52389509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 103, 1259] }]) [cert1259]

theorem cert40339921931 : Nat.Prime 40339921931 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 11, 52389509] }]) [cert52389509]

theorem cert6600660065881807 : Nat.Prime 6600660065881807 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 27271, 40339921931] }]) [cert27271, cert40339921931]

theorem cert3999999999924375043 : Nat.Prime 3999999999924375043 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 101, 6600660065881807] }]) [cert6600660065881807]

theorem cert7127 : Nat.Prime 7127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 509] }])

theorem cert40699 : Nat.Prime 40699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 19] }])

theorem cert1637 : Nat.Prime 1637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 409] }])

theorem cert176797 : Nat.Prime 176797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1637] }]) [cert1637]

theorem cert70155745754251 : Nat.Prime 70155745754251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 40699, 176797] }]) [cert40699, cert176797]

theorem cert3999999999924375017 : Nat.Prime 3999999999924375017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7127, 70155745754251] }]) [cert7127, cert70155745754251]

theorem cert24907 : Nat.Prime 24907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 593] }])

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert10197749 : Nat.Prime 10197749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 227, 1021] }]) [cert1021]

theorem cert20395499 : Nat.Prime 20395499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10197749] }]) [cert10197749]

theorem cert66693281731 : Nat.Prime 66693281731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 109, 20395499] }]) [cert20395499]

theorem cert1867411888469 : Nat.Prime 1867411888469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 66693281731] }]) [cert66693281731]

theorem cert3999999999924374939 : Nat.Prime 3999999999924374939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 24907, 1867411888469] }]) [cert24907, cert1867411888469]

theorem cert1277 : Nat.Prime 1277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29] }])

theorem cert31973527 : Nat.Prime 31973527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 107, 1277] }]) [cert1277]

theorem cert14983 : Nat.Prime 14983 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 227] }])

theorem cert217193569 : Nat.Prime 217193569 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 151, 14983] }]) [cert14983]

theorem cert5212645657 : Nat.Prime 5212645657 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 217193569] }]) [cert217193569]

theorem cert20850582629 : Nat.Prime 20850582629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5212645657] }]) [cert5212645657]

theorem cert3999999999924374899 : Nat.Prime 3999999999924374899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31973527, 20850582629] }]) [cert31973527, cert20850582629]

theorem cert2473 : Nat.Prime 2473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103] }])

theorem cert657421998511 : Nat.Prime 657421998511 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 83, 241, 443, 2473] }]) [cert2473]

theorem cert842815002091103 : Nat.Prime 842815002091103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 641, 657421998511] }]) [cert657421998511]

theorem cert3999999999924374839 : Nat.Prime 3999999999924374839 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 113, 842815002091103] }]) [cert842815002091103]

theorem cert54919 : Nat.Prime 54919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 113] }])

theorem cert58393 : Nat.Prime 58393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 811] }])

theorem cert26993 : Nat.Prime 26993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 241] }])

theorem cert53987 : Nat.Prime 53987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 26993] }]) [cert26993]

theorem cert2051507 : Nat.Prime 2051507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 53987] }]) [cert53987]

theorem cert3999999999924374753 : Nat.Prime 3999999999924374753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 54919, 58393, 2051507] }]) [cert54919, cert58393, cert2051507]

theorem cert52889 : Nat.Prime 52889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 601] }])

theorem cert13591 : Nat.Prime 13591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 151] }])

theorem cert81547 : Nat.Prime 81547 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13591] }]) [cert13591]

theorem cert7608661289 : Nat.Prime 7608661289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 107, 109, 81547] }]) [cert81547]

theorem cert3999999999924374741 : Nat.Prime 3999999999924374741 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 71, 52889, 7608661289] }]) [cert52889, cert7608661289]

theorem cert11117 : Nat.Prime 11117 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 397] }])

theorem cert3739 : Nat.Prime 3739 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 89] }])

theorem cert22075057 : Nat.Prime 22075057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 3739] }]) [cert3739]

theorem cert3270993646033 : Nat.Prime 3270993646033 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 22075057] }]) [cert22075057]

theorem cert3999999999924374711 : Nat.Prime 3999999999924374711 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 11, 11117, 3270993646033] }]) [cert11117, cert3270993646033]

theorem cert8513 : Nat.Prime 8513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19] }])

theorem cert6691219 : Nat.Prime 6691219 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 131, 8513] }]) [cert8513]

theorem cert1663 : Nat.Prime 1663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 277] }])

theorem cert4806071 : Nat.Prime 4806071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17, 1663] }]) [cert1663]

theorem cert9612143 : Nat.Prime 9612143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4806071] }]) [cert4806071]

theorem cert884317157 : Nat.Prime 884317157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 9612143] }]) [cert9612143]

theorem cert22992246083 : Nat.Prime 22992246083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 884317157] }]) [cert884317157]

theorem cert3999999999924374603 : Nat.Prime 3999999999924374603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 6691219, 22992246083] }]) [cert6691219, cert22992246083]

theorem cert13933 : Nat.Prime 13933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert55733 : Nat.Prime 55733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13933] }]) [cert13933]

theorem cert19060687 : Nat.Prime 19060687 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 55733] }]) [cert55733]

theorem cert10826470217 : Nat.Prime 10826470217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 19060687] }]) [cert19060687]

theorem cert86611761737 : Nat.Prime 86611761737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 10826470217] }]) [cert10826470217]

theorem cert3118023422533 : Nat.Prime 3118023422533 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 86611761737] }]) [cert86611761737]

theorem cert3999999999924374513 : Nat.Prime 3999999999924374513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37, 197, 3118023422533] }]) [cert3118023422533]

theorem cert45497 : Nat.Prime 45497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 47] }])

theorem cert2111 : Nat.Prime 2111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 211] }])

theorem cert63331 : Nat.Prime 63331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 2111] }]) [cert2111]

theorem cert810881 : Nat.Prime 810881 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 181] }])

theorem cert9345794392346669 : Nat.Prime 9345794392346669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 45497, 63331, 810881] }]) [cert45497, cert63331, cert810881]

theorem cert3999999999924374333 : Nat.Prime 3999999999924374333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 9345794392346669] }]) [cert9345794392346669]

theorem cert5494505494401613 : Nat.Prime 5494505494401613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 17, 19, 1051, 3842687] }]) [cert1051, cert3842687]

theorem cert285714285708883877 : Nat.Prime 285714285708883877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 5494505494401613] }]) [cert5494505494401613]

theorem cert3999999999924374279 : Nat.Prime 3999999999924374279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 285714285708883877] }]) [cert285714285708883877]

theorem cert1217 : Nat.Prime 1217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19] }])

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert8423 : Nat.Prime 8423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4211] }]) [cert4211]

theorem cert9203 : Nat.Prime 9203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 107] }])

theorem cert42571 : Nat.Prime 42571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 43] }])

theorem cert3999999999924374269 : Nat.Prime 3999999999924374269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 1217, 8423, 9203, 42571] }]) [cert1217, cert8423, cert9203, cert42571]

theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])

theorem cert10391 : Nat.Prime 10391 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 1039] }]) [cert1039]

theorem cert1453 : Nat.Prime 1453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert1877 : Nat.Prime 1877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67] }])

theorem cert534650712679 : Nat.Prime 534650712679 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1453, 1877, 10891] }]) [cert1453, cert1877, cert10891]

theorem cert2138602850717 : Nat.Prime 2138602850717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 534650712679] }]) [cert534650712679]

theorem cert12831617104303 : Nat.Prime 12831617104303 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2138602850717] }]) [cert2138602850717]

theorem cert3999999999924374191 : Nat.Prime 3999999999924374191 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 10391, 12831617104303] }]) [cert10391, cert12831617104303]

theorem cert2749 : Nat.Prime 2749 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 229] }])

theorem cert1483 : Nat.Prime 1483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19] }])

theorem cert587269 : Nat.Prime 587269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 1483] }]) [cert1483]

theorem cert634331 : Nat.Prime 634331 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 229, 277] }])

theorem cert3999999999924374167 : Nat.Prime 3999999999924374167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 31, 2749, 587269, 634331] }]) [cert2749, cert587269, cert634331]

theorem cert21377 : Nat.Prime 21377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 167] }])

theorem cert1867 : Nat.Prime 1867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert29873 : Nat.Prime 29873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1867] }]) [cert1867]

theorem cert32681063 : Nat.Prime 32681063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 547, 29873] }]) [cert29873]

theorem cert1119194180169103 : Nat.Prime 1119194180169103 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 89, 21377, 32681063] }]) [cert21377, cert32681063]

theorem cert3999999999924374123 : Nat.Prime 3999999999924374123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1787, 1119194180169103] }]) [cert1787, cert1119194180169103]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])

theorem cert4822319 : Nat.Prime 4822319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 23, 79, 1327] }]) [cert1327]

theorem cert31627053781207 : Nat.Prime 31627053781207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 47, 1789, 4822319] }]) [cert1789, cert4822319]

theorem cert3999999999924374119 : Nat.Prime 3999999999924374119 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 107, 197, 31627053781207] }]) [cert31627053781207]

theorem cert2347 : Nat.Prime 2347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])

theorem cert28549 : Nat.Prime 28549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 61] }])

theorem cert5481409 : Nat.Prime 5481409 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 28549] }]) [cert28549]

theorem cert39032006244383 : Nat.Prime 39032006244383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 41, 2347, 5481409] }]) [cert2347, cert5481409]

theorem cert936768149865193 : Nat.Prime 936768149865193 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 39032006244383] }]) [cert39032006244383]

theorem cert3999999999924374111 : Nat.Prime 3999999999924374111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61, 936768149865193] }]) [cert936768149865193]

theorem cert10429 : Nat.Prime 10429 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 79] }])

theorem cert6829 : Nat.Prime 6829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 569] }])

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert6217 : Nat.Prime 6217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 37] }])

theorem cert16251239 : Nat.Prime 16251239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1307, 6217] }]) [cert1307, cert6217]

theorem cert3551350756193 : Nat.Prime 3551350756193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6829, 16251239] }]) [cert6829, cert16251239]

theorem cert3999999999924374077 : Nat.Prime 3999999999924374077 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 10429, 3551350756193] }]) [cert10429, cert3551350756193]

theorem cert1933 : Nat.Prime 1933 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 23] }])

theorem cert1367 : Nat.Prime 1367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 683] }])

theorem cert10937 : Nat.Prime 10937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1367] }]) [cert1367]

theorem cert415607 : Nat.Prime 415607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 10937] }]) [cert10937]

theorem cert132994241 : Nat.Prime 132994241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 415607] }]) [cert415607]

theorem cert114962349828257 : Nat.Prime 114962349828257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 227, 132994241] }]) [cert132994241]

theorem cert3999999999924374059 : Nat.Prime 3999999999924374059 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1933, 114962349828257] }]) [cert1933, cert114962349828257]

theorem cert2269 : Nat.Prime 2269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7] }])

theorem cert2399 : Nat.Prime 2399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 109] }])

theorem cert4799 : Nat.Prime 4799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2399] }]) [cert2399]

theorem cert5881 : Nat.Prime 5881 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 7] }])

theorem cert105316949 : Nat.Prime 105316949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 37, 5881] }]) [cert5881]

theorem cert91836379529 : Nat.Prime 91836379529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 109, 105316949] }]) [cert105316949]

theorem cert3999999999924373997 : Nat.Prime 3999999999924373997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2269, 4799, 91836379529] }]) [cert2269, cert4799, cert91836379529]

theorem cert6521 : Nat.Prime 6521 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 163] }])

theorem cert1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])

theorem cert25411 : Nat.Prime 25411 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert36845951 : Nat.Prime 36845951 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 29, 25411] }]) [cert25411]

theorem cert73691903 : Nat.Prime 73691903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 36845951] }]) [cert36845951]

theorem cert1481649401719 : Nat.Prime 1481649401719 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1117, 73691903] }]) [cert1117, cert73691903]

theorem cert3999999999924373987 : Nat.Prime 3999999999924373987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 6521, 1481649401719] }]) [cert6521, cert1481649401719]

theorem cert1001953 : Nat.Prime 1001953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 71] }])

theorem cert99079 : Nat.Prime 99079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 337] }])

theorem cert2504518963 : Nat.Prime 2504518963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 383, 99079] }]) [cert99079]

theorem cert3999999999924373967 : Nat.Prime 3999999999924373967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 797, 1001953, 2504518963] }]) [cert1001953, cert2504518963]

theorem cert118373 : Nat.Prime 118373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 293] }])

theorem cert3285192457 : Nat.Prime 3285192457 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 13, 83, 863] }])

theorem cert3999999999924373847 : Nat.Prime 3999999999924373847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 139, 118373, 3285192457] }]) [cert118373, cert3285192457]

theorem cert90971 : Nat.Prime 90971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 827] }])

theorem cert649752577 : Nat.Prime 649752577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 19, 23] }])

theorem cert1998638926853 : Nat.Prime 1998638926853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 769, 649752577] }]) [cert649752577]

theorem cert3999999999924373787 : Nat.Prime 3999999999924373787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 90971, 1998638926853] }]) [cert90971, cert1998638926853]

theorem cert76163 : Nat.Prime 76163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 337] }])

theorem cert456979 : Nat.Prime 456979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 76163] }]) [cert76163]

theorem cert41190402635407 : Nat.Prime 41190402635407 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 79, 7043, 456979] }]) [cert7043, cert456979]

theorem cert3999999999924373771 : Nat.Prime 3999999999924373771 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13, 83, 41190402635407] }]) [cert41190402635407]

theorem cert71339 : Nat.Prime 71339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 673] }])

theorem cert39704433841 : Nat.Prime 39704433841 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 773, 71339] }]) [cert71339]

theorem cert1826403956687 : Nat.Prime 1826403956687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 39704433841] }]) [cert39704433841]

theorem cert2202643171764523 : Nat.Prime 2202643171764523 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 1826403956687] }]) [cert1826403956687]

theorem cert3999999999924373769 : Nat.Prime 3999999999924373769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 227, 2202643171764523] }]) [cert2202643171764523]

end Rolled08Anchors
