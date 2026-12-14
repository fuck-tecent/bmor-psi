import Mathlib.Tactic.Primality
namespace Rolled01Anchors
theorem cert11863 : Nat.Prime 11863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 659] }])

theorem cert168013 : Nat.Prime 168013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 359] }])

theorem cert3313 : Nat.Prime 3313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23] }])

theorem cert795121 : Nat.Prime 795121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 3313] }]) [cert3313]

theorem cert3999999999865655477 : Nat.Prime 3999999999865655477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 631, 11863, 168013, 795121] }]) [cert11863, cert168013, cert795121]

theorem cert123833 : Nat.Prime 123833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 673] }])

theorem cert10401973 : Nat.Prime 10401973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 123833] }]) [cert123833]

theorem cert15263 : Nat.Prime 15263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 587] }])

theorem cert139969 : Nat.Prime 139969 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3] }])

theorem cert64090405411 : Nat.Prime 64090405411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 15263, 139969] }]) [cert15263, cert139969]

theorem cert3999999999865655419 : Nat.Prime 3999999999865655419 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 10401973, 64090405411] }]) [cert10401973, cert64090405411]

theorem cert2281 : Nat.Prime 2281 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19] }])

theorem cert2069 : Nat.Prime 2069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47] }])

theorem cert844153 : Nat.Prime 844153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 2069] }]) [cert2069]

theorem cert10611003211 : Nat.Prime 10611003211 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 419, 844153] }]) [cert844153]

theorem cert145222189945747 : Nat.Prime 145222189945747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2281, 10611003211] }]) [cert2281, cert10611003211]

theorem cert3999999999865655369 : Nat.Prime 3999999999865655369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 313, 145222189945747] }]) [cert145222189945747]

theorem cert1987 : Nat.Prime 1987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])

theorem cert7949 : Nat.Prime 7949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1987] }]) [cert1987]

theorem cert2731 : Nat.Prime 2731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] }])

theorem cert4637239 : Nat.Prime 4637239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 283, 2731] }]) [cert2731]

theorem cert519370769 : Nat.Prime 519370769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 4637239] }]) [cert4637239]

theorem cert99999999996641383 : Nat.Prime 99999999996641383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 367, 7949, 519370769] }]) [cert7949, cert519370769]

theorem cert3999999999865655321 : Nat.Prime 3999999999865655321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 99999999996641383] }]) [cert99999999996641383]

theorem cert3461 : Nat.Prime 3461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173] }])

theorem cert8009 : Nat.Prime 8009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 13] }])

theorem cert75347 : Nat.Prime 75347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 373] }])

theorem cert7241449477 : Nat.Prime 7241449477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 8009, 75347] }]) [cert8009, cert75347]

theorem cert28965797909 : Nat.Prime 28965797909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7241449477] }]) [cert7241449477]

theorem cert19047619046979311 : Nat.Prime 19047619046979311 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 19, 3461, 28965797909] }]) [cert3461, cert28965797909]

theorem cert3999999999865655311 : Nat.Prime 3999999999865655311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 19047619046979311] }]) [cert19047619046979311]

theorem cert3761 : Nat.Prime 3761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47] }])

theorem cert62099 : Nat.Prime 62099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 509] }])

theorem cert18401 : Nat.Prime 18401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 23] }])

theorem cert1140863 : Nat.Prime 1140863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 18401] }]) [cert18401]

theorem cert3825708377599 : Nat.Prime 3825708377599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 62099, 1140863] }]) [cert62099, cert1140863]

theorem cert3999999999865655243 : Nat.Prime 3999999999865655243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 3761, 3825708377599] }]) [cert3761, cert3825708377599]

theorem cert2971 : Nat.Prime 2971 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 11] }])

theorem cert3049 : Nat.Prime 3049 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 127] }])

theorem cert141931 : Nat.Prime 141931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 83] }])

theorem cert1419311 : Nat.Prime 1419311 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 141931] }]) [cert141931]

theorem cert21715290821303 : Nat.Prime 21715290821303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 193, 3049, 1419311] }]) [cert3049, cert1419311]

theorem cert3999999999865655207 : Nat.Prime 3999999999865655207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 2971, 21715290821303] }]) [cert2971, cert21715290821303]

theorem cert44119 : Nat.Prime 44119 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19, 43] }])

theorem cert441191 : Nat.Prime 441191 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 44119] }]) [cert44119]

theorem cert2025479 : Nat.Prime 2025479 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 13, 31, 359] }])

theorem cert464684014854281 : Nat.Prime 464684014854281 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13, 441191, 2025479] }]) [cert441191, cert2025479]

theorem cert929368029708563 : Nat.Prime 929368029708563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 464684014854281] }]) [cert464684014854281]

theorem cert3999999999865655153 : Nat.Prime 3999999999865655153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 269, 929368029708563] }]) [cert929368029708563]

theorem cert9391 : Nat.Prime 9391 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 313] }])

theorem cert4939667 : Nat.Prime 4939667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 263, 9391] }]) [cert9391]

theorem cert4366665629 : Nat.Prime 4366665629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 17, 4939667] }]) [cert4939667]

theorem cert17239595903293 : Nat.Prime 17239595903293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 47, 4366665629] }]) [cert4366665629]

theorem cert3999999999865655033 : Nat.Prime 3999999999865655033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23, 97, 17239595903293] }]) [cert17239595903293]

theorem cert1879 : Nat.Prime 1879 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 313] }])

theorem cert221723 : Nat.Prime 221723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 1879] }]) [cert1879]

theorem cert20149 : Nat.Prime 20149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 73] }])

theorem cert10933653361 : Nat.Prime 10933653361 := by
  primality (cert := .witnesses [.lucas { root := 53, primeFactors := [2, 3, 5, 7, 17, 19, 20149] }]) [cert20149]

theorem cert3999999999865654951 : Nat.Prime 3999999999865654951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 221723, 10933653361] }]) [cert221723, cert10933653361]

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert3121 : Nat.Prime 3121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert163222988059 : Nat.Prime 163222988059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19, 1307, 3121] }]) [cert1307, cert3121]

theorem cert967585873213753 : Nat.Prime 967585873213753 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 19, 163222988059] }]) [cert163222988059]

theorem cert3999999999865654903 : Nat.Prime 3999999999865654903 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 53, 967585873213753] }]) [cert967585873213753]

theorem cert1009 : Nat.Prime 1009 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7] }])

theorem cert5303 : Nat.Prime 5303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 241] }])

theorem cert27427 : Nat.Prime 27427 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 653] }])

theorem cert274271 : Nat.Prime 274271 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 27427] }]) [cert27427]

theorem cert4936879 : Nat.Prime 4936879 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 274271] }]) [cert274271]

theorem cert1026870833 : Nat.Prime 1026870833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 4936879] }]) [cert4936879]

theorem cert2053741667 : Nat.Prime 2053741667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1026870833] }]) [cert1026870833]

theorem cert3999999999865654877 : Nat.Prime 3999999999865654877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 1009, 5303, 2053741667] }]) [cert1009, cert5303, cert2053741667]

theorem cert1163 : Nat.Prime 1163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 83] }])

theorem cert802471 : Nat.Prime 802471 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 23, 1163] }]) [cert1163]

theorem cert844818999613 : Nat.Prime 844818999613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 83, 151, 802471] }]) [cert802471]

theorem cert3999999999865654847 : Nat.Prime 3999999999865654847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 109, 587, 844818999613] }]) [cert844818999613]

theorem cert1303 : Nat.Prime 1303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert1295183 : Nat.Prime 1295183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 71, 1303] }]) [cert1303]

theorem cert4423 : Nat.Prime 4423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 67] }])

theorem cert1158827 : Nat.Prime 1158827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 131, 4423] }]) [cert4423]

theorem cert1559781143 : Nat.Prime 1559781143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 673, 1158827] }]) [cert1158827]

theorem cert20202020201341691 : Nat.Prime 20202020201341691 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 1295183, 1559781143] }]) [cert1295183, cert1559781143]

theorem cert3999999999865654819 : Nat.Prime 3999999999865654819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 20202020201341691] }]) [cert20202020201341691]

theorem cert1913 : Nat.Prime 1913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])

theorem cert29851 : Nat.Prime 29851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 199] }])

theorem cert36358519 : Nat.Prime 36358519 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 29, 29851] }]) [cert29851]

theorem cert1432162063411 : Nat.Prime 1432162063411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 101, 36358519] }]) [cert36358519]

theorem cert3999999999865654781 : Nat.Prime 3999999999865654781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 73, 1913, 1432162063411] }]) [cert1913, cert1432162063411]

theorem cert17573 : Nat.Prime 17573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 191] }])

theorem cert10965553 : Nat.Prime 10965553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 17573] }]) [cert17573]

theorem cert20921 : Nat.Prime 20921 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 523] }])

theorem cert41843 : Nat.Prime 41843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 20921] }]) [cert20921]

theorem cert251059 : Nat.Prime 251059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41843] }]) [cert41843]

theorem cert22798667791 : Nat.Prime 22798667791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 1009, 251059] }]) [cert1009, cert251059]

theorem cert3999999999865654769 : Nat.Prime 3999999999865654769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 10965553, 22798667791] }]) [cert10965553, cert22798667791]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert12157 : Nat.Prime 12157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert3613 : Nat.Prime 3613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 43] }])

theorem cert36131 : Nat.Prime 36131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3613] }]) [cert3613]

theorem cert970433 : Nat.Prime 970433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59, 257] }])

theorem cert11645197 : Nat.Prime 11645197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 970433] }]) [cert970433]

theorem cert3999999999865654619 : Nat.Prime 3999999999865654619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 23, 12157, 36131, 11645197] }]) [cert12157, cert36131, cert11645197]

theorem cert3137 : Nat.Prime 3137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7] }])

theorem cert19081 : Nat.Prime 19081 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 53] }])

theorem cert136421 : Nat.Prime 136421 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 359] }])

theorem cert3999999999865654451 : Nat.Prime 3999999999865654451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 97, 101, 3137, 19081, 136421] }]) [cert3137, cert19081, cert136421]

theorem cert3853 : Nat.Prime 3853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107] }])

theorem cert15413 : Nat.Prime 15413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3853] }]) [cert3853]

theorem cert4733 : Nat.Prime 4733 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13] }])

theorem cert9467 : Nat.Prime 9467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4733] }]) [cert4733]

theorem cert3351319 : Nat.Prime 3351319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59, 9467] }]) [cert9467]

theorem cert3999999999865654441 : Nat.Prime 3999999999865654441 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 251, 857, 15413, 3351319] }]) [cert15413, cert3351319]

theorem cert4903 : Nat.Prime 4903 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 43] }])

theorem cert62119 : Nat.Prime 62119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 17, 29] }])

theorem cert3795749 : Nat.Prime 3795749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 281, 307] }])

theorem cert7591499 : Nat.Prime 7591499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3795749] }]) [cert3795749]

theorem cert3999999999865654391 : Nat.Prime 3999999999865654391 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 173, 4903, 62119, 7591499] }]) [cert4903, cert62119, cert7591499]

theorem cert13001 : Nat.Prime 13001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])

theorem cert26003 : Nat.Prime 26003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13001] }]) [cert13001]

theorem cert327721 : Nat.Prime 327721 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 2731] }]) [cert2731]

theorem cert4455694717 : Nat.Prime 4455694717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 103, 327721] }]) [cert327721]

theorem cert231722859452303 : Nat.Prime 231722859452303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 26003, 4455694717] }]) [cert26003, cert4455694717]

theorem cert3999999999865654387 : Nat.Prime 3999999999865654387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 137, 231722859452303] }]) [cert231722859452303]

theorem cert2886517 : Nat.Prime 2886517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59, 151] }])

theorem cert5651 : Nat.Prime 5651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 113] }])

theorem cert542156941 : Nat.Prime 542156941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 41, 5651] }]) [cert5651]

theorem cert3999999999865654333 : Nat.Prime 3999999999865654333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71, 2886517, 542156941] }]) [cert2886517, cert542156941]

theorem cert136483 : Nat.Prime 136483 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 43] }])

theorem cert545933 : Nat.Prime 545933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 136483] }]) [cert136483]

theorem cert7386739 : Nat.Prime 7386739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 139, 521] }])

theorem cert8051545511 : Nat.Prime 8051545511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 109, 7386739] }]) [cert7386739]

theorem cert3999999999865654331 : Nat.Prime 3999999999865654331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13, 545933, 8051545511] }]) [cert545933, cert8051545511]

theorem cert17068913 : Nat.Prime 17068913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 257, 593] }])

theorem cert34137827 : Nat.Prime 34137827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17068913] }]) [cert17068913]

theorem cert20346144893 : Nat.Prime 20346144893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 149, 34137827] }]) [cert34137827]

theorem cert122076869359 : Nat.Prime 122076869359 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 20346144893] }]) [cert20346144893]

theorem cert282485875696727 : Nat.Prime 282485875696727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 89, 122076869359] }]) [cert122076869359]

theorem cert666666666644275721 : Nat.Prime 666666666644275721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 59, 282485875696727] }]) [cert282485875696727]

theorem cert3999999999865654327 : Nat.Prime 3999999999865654327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666644275721] }]) [cert666666666644275721]

theorem cert5987 : Nat.Prime 5987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 73] }])

theorem cert1889 : Nat.Prime 1889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59] }])

theorem cert37781 : Nat.Prime 37781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1889] }]) [cert1889]

theorem cert27202321 : Nat.Prime 27202321 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 37781] }]) [cert37781]

theorem cert597371565093437 : Nat.Prime 597371565093437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 131, 5987, 27202321] }]) [cert5987, cert27202321]

theorem cert32258064515045599 : Nat.Prime 32258064515045599 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 597371565093437] }]) [cert597371565093437]

theorem cert3999999999865654277 : Nat.Prime 3999999999865654277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 32258064515045599] }]) [cert32258064515045599]

theorem cert1399 : Nat.Prime 1399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 233] }])

theorem cert1999 : Nat.Prime 1999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37] }])

theorem cert47977 : Nat.Prime 47977 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 1999] }]) [cert1999]

theorem cert479771 : Nat.Prime 479771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47977] }]) [cert47977]

theorem cert12848103298319 : Nat.Prime 12848103298319 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 17, 563, 1399, 479771] }]) [cert1399, cert479771]

theorem cert3999999999865654271 : Nat.Prime 3999999999865654271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 163, 191, 12848103298319] }]) [cert12848103298319]

theorem cert7297 : Nat.Prime 7297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19] }])

theorem cert13921 : Nat.Prime 13921 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 29] }])

theorem cert5441 : Nat.Prime 5441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert32647 : Nat.Prime 32647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5441] }]) [cert5441]

theorem cert195883 : Nat.Prime 195883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 32647] }]) [cert32647]

theorem cert783533 : Nat.Prime 783533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 195883] }]) [cert195883]

theorem cert2187624137 : Nat.Prime 2187624137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 349, 783533] }]) [cert783533]

theorem cert3999999999865654243 : Nat.Prime 3999999999865654243 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7297, 13921, 2187624137] }]) [cert7297, cert13921, cert2187624137]

theorem cert6091 : Nat.Prime 6091 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 29] }])

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert11273 : Nat.Prime 11273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1409] }]) [cert1409]

theorem cert1613707 : Nat.Prime 1613707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 449, 599] }])

theorem cert221606648192003 : Nat.Prime 221606648192003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6091, 11273, 1613707] }]) [cert6091, cert11273, cert1613707]

theorem cert3999999999865654151 : Nat.Prime 3999999999865654151 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 19, 221606648192003] }]) [cert221606648192003]

theorem cert2633 : Nat.Prime 2633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47] }])

theorem cert55147 : Nat.Prime 55147 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 101] }])

theorem cert220589 : Nat.Prime 220589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 55147] }]) [cert55147]

theorem cert5861 : Nat.Prime 5861 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 293] }])

theorem cert597823 : Nat.Prime 597823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 5861] }]) [cert5861]

theorem cert2391293 : Nat.Prime 2391293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 597823] }]) [cert597823]

theorem cert133333333328855137 : Nat.Prime 133333333328855137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2633, 220589, 2391293] }]) [cert2633, cert220589, cert2391293]

theorem cert3999999999865654111 : Nat.Prime 3999999999865654111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 133333333328855137] }]) [cert133333333328855137]

theorem cert44203 : Nat.Prime 44203 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 139] }])

theorem cert125185507 : Nat.Prime 125185507 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 107, 227, 859] }])

theorem cert3999999999865654061 : Nat.Prime 3999999999865654061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 769, 44203, 125185507] }]) [cert44203, cert125185507]

theorem cert664633 : Nat.Prime 664633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 181] }])

theorem cert5279 : Nat.Prime 5279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 13, 29] }])

theorem cert5737 : Nat.Prime 5737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 239] }])

theorem cert4361129713 : Nat.Prime 4361129713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 5279, 5737] }]) [cert5279, cert5737]

theorem cert3999999999865654021 : Nat.Prime 3999999999865654021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23, 664633, 4361129713] }]) [cert664633, cert4361129713]

theorem cert12959 : Nat.Prime 12959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 19, 31] }])

theorem cert158071 : Nat.Prime 158071 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 479] }])

theorem cert2727239 : Nat.Prime 2727239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 41, 79, 421] }])

theorem cert5454479 : Nat.Prime 5454479 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2727239] }]) [cert2727239]

theorem cert3999999999865653899 : Nat.Prime 3999999999865653899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 179, 12959, 158071, 5454479] }]) [cert12959, cert158071, cert5454479]

theorem cert26224213 : Nat.Prime 26224213 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 7, 103, 433] }])

theorem cert24281 : Nat.Prime 24281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 607] }])

theorem cert145687 : Nat.Prime 145687 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 24281] }]) [cert24281]

theorem cert501746029 : Nat.Prime 501746029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 41, 145687] }]) [cert145687]

theorem cert3999999999865653809 : Nat.Prime 3999999999865653809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 26224213, 501746029] }]) [cert26224213, cert501746029]

theorem cert3371 : Nat.Prime 3371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 337] }])

theorem cert54013 : Nat.Prime 54013 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 643] }])

theorem cert1856713 : Nat.Prime 1856713 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 13, 541] }])

theorem cert3999999999865653769 : Nat.Prime 3999999999865653769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 29, 3371, 54013, 1856713] }]) [cert3371, cert54013, cert1856713]

theorem cert1811 : Nat.Prime 1811 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 181] }])

theorem cert2243 : Nat.Prime 2243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 59] }])

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert558413 : Nat.Prime 558413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 1019] }]) [cert1019]

theorem cert176928520871623 : Nat.Prime 176928520871623 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 1811, 2243, 558413] }]) [cert1811, cert2243, cert558413]

theorem cert4246284500918953 : Nat.Prime 4246284500918953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 176928520871623] }]) [cert176928520871623]

theorem cert3999999999865653727 : Nat.Prime 3999999999865653727 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 157, 4246284500918953] }]) [cert4246284500918953]

theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])

theorem cert6781 : Nat.Prime 6781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 113] }])

theorem cert1369763 : Nat.Prime 1369763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 6781] }]) [cert6781]

theorem cert15101 : Nat.Prime 15101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 151] }])

theorem cert1661111 : Nat.Prime 1661111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 15101] }]) [cert15101]

theorem cert222222222214758539 : Nat.Prime 222222222214758539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 1039, 1369763, 1661111] }]) [cert1039, cert1369763, cert1661111]

theorem cert3999999999865653703 : Nat.Prime 3999999999865653703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 222222222214758539] }]) [cert222222222214758539]

theorem cert5419 : Nat.Prime 5419 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 43] }])

theorem cert3923 : Nat.Prime 3923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 53] }])

theorem cert16231 : Nat.Prime 16231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 541] }])

theorem cert61511964074947 : Nat.Prime 61511964074947 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 17, 41, 3923, 16231] }]) [cert3923, cert16231]

theorem cert3999999999865653517 : Nat.Prime 3999999999865653517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 5419, 61511964074947] }]) [cert5419, cert61511964074947]

theorem cert12541 : Nat.Prime 12541 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 11, 19] }])

theorem cert1881151 : Nat.Prime 1881151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 12541] }]) [cert12541]

theorem cert2848589 : Nat.Prime 2848589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 163, 257] }])

theorem cert2478272431 : Nat.Prime 2478272431 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 29, 2848589] }]) [cert2848589]

theorem cert3999999999865653499 : Nat.Prime 3999999999865653499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 1881151, 2478272431] }]) [cert1881151, cert2478272431]

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert40476283 : Nat.Prime 40476283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 79, 1109] }]) [cert1109]

theorem cert3989 : Nat.Prime 3989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 997] }])

theorem cert127649 : Nat.Prime 127649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3989] }]) [cert3989]

theorem cert143222179 : Nat.Prime 143222179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17, 127649] }]) [cert127649]

theorem cert3999999999865653331 : Nat.Prime 3999999999865653331 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 23, 40476283, 143222179] }]) [cert40476283, cert143222179]

theorem cert3072029 : Nat.Prime 3072029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 71, 373] }])

theorem cert390362725031 : Nat.Prime 390362725031 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 97, 131, 3072029] }]) [cert3072029]

theorem cert3999999999865653281 : Nat.Prime 3999999999865653281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 1307, 390362725031] }]) [cert1307, cert390362725031]

theorem cert3299 : Nat.Prime 3299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 97] }])

theorem cert58057 : Nat.Prime 58057 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 41, 59] }])

theorem cert139569029 : Nat.Prime 139569029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 601, 58057] }]) [cert58057]

theorem cert2762629360027 : Nat.Prime 2762629360027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3299, 139569029] }]) [cert3299, cert139569029]

theorem cert3999999999865653193 : Nat.Prime 3999999999865653193 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 43, 61, 2762629360027] }]) [cert2762629360027]

theorem cert1709 : Nat.Prime 1709 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])

theorem cert2677 : Nat.Prime 2677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])

theorem cert157543 : Nat.Prime 157543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 31] }])

theorem cert10090613710787 : Nat.Prime 10090613710787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1709, 2677, 157543] }]) [cert1709, cert2677, cert157543]

theorem cert3999999999865653097 : Nat.Prime 3999999999865653097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83, 199, 10090613710787] }]) [cert10090613710787]

theorem cert3847 : Nat.Prime 3847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 641] }])

theorem cert24107 : Nat.Prime 24107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 709] }])

theorem cert13831 : Nat.Prime 13831 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 461] }])

theorem cert138311 : Nat.Prime 138311 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 5, 13831] }]) [cert13831]

theorem cert829867 : Nat.Prime 829867 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 138311] }]) [cert138311]

theorem cert3999999999865653083 : Nat.Prime 3999999999865653083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 1999, 3847, 24107, 829867] }]) [cert1999, cert3847, cert24107, cert829867]

theorem cert12917291 : Nat.Prime 12917291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 79, 83, 197] }])

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert4649 : Nat.Prime 4649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 83] }])

theorem cert5161040861 : Nat.Prime 5161040861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 1181, 4649] }]) [cert1181, cert4649]

theorem cert3999999999865653061 : Nat.Prime 3999999999865653061 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 12917291, 5161040861] }]) [cert12917291, cert5161040861]

theorem cert14437 : Nat.Prime 14437 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 401] }])

theorem cert71633 : Nat.Prime 71633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37] }])

theorem cert22619 : Nat.Prime 22619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 263] }])

theorem cert1130951 : Nat.Prime 1130951 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 5, 22619] }]) [cert22619]

theorem cert21052631578240279 : Nat.Prime 21052631578240279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 14437, 71633, 1130951] }]) [cert14437, cert71633, cert1130951]

theorem cert3999999999865653011 : Nat.Prime 3999999999865653011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 21052631578240279] }]) [cert21052631578240279]

theorem cert318137 : Nat.Prime 318137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 19, 23] }])

end Rolled01Anchors
