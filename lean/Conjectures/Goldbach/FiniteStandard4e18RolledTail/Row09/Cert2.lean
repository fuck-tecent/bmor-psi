import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row09.Cert1
namespace Rolled09Anchors
theorem cert6131 : Nat.Prime 6131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 613] }])

theorem cert12263 : Nat.Prime 12263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 6131] }]) [cert6131]

theorem cert1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])

theorem cert3581 : Nat.Prime 3581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 179] }])

theorem cert21487 : Nat.Prime 21487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3581] }]) [cert3581]

theorem cert128923 : Nat.Prime 128923 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 21487] }]) [cert21487]

theorem cert1289231 : Nat.Prime 1289231 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 128923] }]) [cert128923]

theorem cert168832534837 : Nat.Prime 168832534837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1559, 1289231] }]) [cert1559, cert1289231]

theorem cert7766296602503 : Nat.Prime 7766296602503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 168832534837] }]) [cert168832534837]

theorem cert3999999999932760139 : Nat.Prime 3999999999932760139 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 12263, 7766296602503] }]) [cert12263, cert7766296602503]

theorem cert15661 : Nat.Prime 15661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])

theorem cert402823 : Nat.Prime 402823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 23, 139] }])

theorem cert1611293 : Nat.Prime 1611293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 402823] }]) [cert402823]

theorem cert1514067580381 : Nat.Prime 1514067580381 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 15661, 1611293] }]) [cert15661, cert1611293]

theorem cert3999999999932760091 : Nat.Prime 3999999999932760091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 83, 1061, 1514067580381] }]) [cert1061, cert1514067580381]

theorem cert5003 : Nat.Prime 5003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 61] }])

theorem cert216807526513 : Nat.Prime 216807526513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 47, 337, 5003] }]) [cert5003]

theorem cert3999999999932760073 : Nat.Prime 3999999999932760073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 127, 6053, 216807526513] }]) [cert6053, cert216807526513]

theorem cert6229 : Nat.Prime 6229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 173] }])

theorem cert24917 : Nat.Prime 24917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6229] }]) [cert6229]

theorem cert47797 : Nat.Prime 47797 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 569] }])

theorem cert1911881 : Nat.Prime 1911881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47797] }]) [cert47797]

theorem cert5857 : Nat.Prime 5857 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 61] }])

theorem cert2623937 : Nat.Prime 2623937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 5857] }]) [cert5857]

theorem cert3999999999932759969 : Nat.Prime 3999999999932759969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 24917, 1911881, 2623937] }]) [cert24917, cert1911881, cert2623937]

theorem cert304169 : Nat.Prime 304169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 193, 197] }])

theorem cert608339 : Nat.Prime 608339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 304169] }]) [cert304169]

theorem cert3253 : Nat.Prime 3253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 271] }])

theorem cert273253 : Nat.Prime 273253 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 3253] }]) [cert3253]

theorem cert9837109 : Nat.Prime 9837109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 273253] }]) [cert273253]

theorem cert39348437 : Nat.Prime 39348437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9837109] }]) [cert9837109]

theorem cert3999999999932759873 : Nat.Prime 3999999999932759873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 373, 608339, 39348437] }]) [cert608339, cert39348437]

theorem cert1223 : Nat.Prime 1223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])

theorem cert1087873 : Nat.Prime 1087873 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2833] }]) [cert2833]

theorem cert4351493 : Nat.Prime 4351493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1087873] }]) [cert1087873]

theorem cert26108959 : Nat.Prime 26108959 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 4351493] }]) [cert4351493]

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert62634553 : Nat.Prime 62634553 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 41, 53, 1201] }]) [cert1201]

theorem cert3999999999932759843 : Nat.Prime 3999999999932759843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1223, 26108959, 62634553] }]) [cert1223, cert26108959, cert62634553]

theorem cert20333 : Nat.Prime 20333 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 17, 23] }])

theorem cert9497 : Nat.Prime 9497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1187] }]) [cert1187]

theorem cert18757106833 : Nat.Prime 18757106833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 1789, 9497] }]) [cert1789, cert9497]

theorem cert3999999999932759833 : Nat.Prime 3999999999932759833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 23, 20333, 18757106833] }]) [cert20333, cert18757106833]

theorem cert15137 : Nat.Prime 15137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 43] }])

theorem cert10477 : Nat.Prime 10477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97] }])

theorem cert14543 : Nat.Prime 14543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 661] }])

theorem cert3775045064537 : Nat.Prime 3775045064537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 163, 10477, 14543] }]) [cert10477, cert14543]

theorem cert3999999999932759831 : Nat.Prime 3999999999932759831 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7, 15137, 3775045064537] }]) [cert15137, cert3775045064537]

theorem cert3109 : Nat.Prime 3109 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 37] }])

theorem cert8243 : Nat.Prime 8243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 317] }])

theorem cert16487 : Nat.Prime 16487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 8243] }]) [cert8243]

theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])

theorem cert75793 : Nat.Prime 75793 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 1579] }]) [cert1579]

theorem cert32489578967 : Nat.Prime 32489578967 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 13, 16487, 75793] }]) [cert16487, cert75793]

theorem cert4444444444369733 : Nat.Prime 4444444444369733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 3109, 32489578967] }]) [cert3109, cert32489578967]

theorem cert3999999999932759701 : Nat.Prime 3999999999932759701 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 4444444444369733] }]) [cert4444444444369733]

theorem cert3463 : Nat.Prime 3463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 577] }])

theorem cert183329 : Nat.Prime 183329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 337] }])

theorem cert1913 : Nat.Prime 1913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])

theorem cert1575129767 : Nat.Prime 1575129767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 103, 571, 1913] }]) [cert1913]

theorem cert3999999999932759237 : Nat.Prime 3999999999932759237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3463, 183329, 1575129767] }]) [cert3463, cert183329, cert1575129767]

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]

theorem cert1871 : Nat.Prime 1871 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

theorem cert33679 : Nat.Prime 33679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1871] }]) [cert1871]

theorem cert224014336913797 : Nat.Prime 224014336913797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 1901, 2039, 33679] }]) [cert1901, cert2039, cert33679]

theorem cert3999999999932759233 : Nat.Prime 3999999999932759233 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 31, 224014336913797] }]) [cert224014336913797]

theorem cert21313 : Nat.Prime 21313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37] }])

theorem cert213131 : Nat.Prime 213131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 21313] }]) [cert21313]

theorem cert42239 : Nat.Prime 42239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 431] }])

theorem cert26658806939 : Nat.Prime 26658806939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 19, 977, 42239] }]) [cert42239]

theorem cert853081822049 : Nat.Prime 853081822049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 26658806939] }]) [cert26658806939]

theorem cert3999999999932759219 : Nat.Prime 3999999999932759219 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 213131, 853081822049] }]) [cert213131, cert853081822049]

theorem cert2843 : Nat.Prime 2843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29] }])

theorem cert3541 : Nat.Prime 3541 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 59] }])

theorem cert81553 : Nat.Prime 81553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1699] }]) [cert1699]

theorem cert3484320557432717 : Nat.Prime 3484320557432717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1061, 2843, 3541, 81553] }]) [cert1061, cert2843, cert3541, cert81553]

theorem cert3999999999932759117 : Nat.Prime 3999999999932759117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41, 3484320557432717] }]) [cert3484320557432717]

theorem cert4861 : Nat.Prime 4861 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert11057 : Nat.Prime 11057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 691] }])

theorem cert135230161733 : Nat.Prime 135230161733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37, 4861, 11057] }]) [cert4861, cert11057]

theorem cert757288905704801 : Nat.Prime 757288905704801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 135230161733] }]) [cert135230161733]

theorem cert3999999999932758883 : Nat.Prime 3999999999932758883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 139, 757288905704801] }]) [cert757288905704801]

theorem cert18047 : Nat.Prime 18047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 1289] }]) [cert1289]

theorem cert13331 : Nat.Prime 13331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31, 43] }])

theorem cert19759 : Nat.Prime 19759 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 89] }])

theorem cert526814459 : Nat.Prime 526814459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13331, 19759] }]) [cert13331, cert19759]

theorem cert3999999999932758853 : Nat.Prime 3999999999932758853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 983, 18047, 526814459] }]) [cert18047, cert526814459]

theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert39979 : Nat.Prime 39979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2221] }]) [cert2221]

theorem cert9199 : Nat.Prime 9199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 73] }])

theorem cert18313 : Nat.Prime 18313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 109] }])

theorem cert390830185841 : Nat.Prime 390830185841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29, 9199, 18313] }]) [cert9199, cert18313]

theorem cert499999999991594849 : Nat.Prime 499999999991594849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 39979, 390830185841] }]) [cert39979, cert390830185841]

theorem cert3999999999932758793 : Nat.Prime 3999999999932758793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999991594849] }]) [cert499999999991594849]

theorem cert3061 : Nat.Prime 3061 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert36739 : Nat.Prime 36739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 157] }])

theorem cert11115253 : Nat.Prime 11115253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 1019] }]) [cert1019]

theorem cert12499999999789871 : Nat.Prime 12499999999789871 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 3061, 36739, 11115253] }]) [cert3061, cert36739, cert11115253]

theorem cert3999999999932758721 : Nat.Prime 3999999999932758721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 12499999999789871] }]) [cert12499999999789871]

theorem cert9845233 : Nat.Prime 9845233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 443, 463] }])

theorem cert122868507841 : Nat.Prime 122868507841 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 13, 9845233] }]) [cert9845233]

theorem cert3999999999932758649 : Nat.Prime 3999999999932758649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 101, 937, 122868507841] }]) [cert122868507841]

theorem cert1619 : Nat.Prime 1619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 809] }])

theorem cert2467 : Nat.Prime 2467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137] }])

theorem cert2780937231419 : Nat.Prime 2780937231419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 97, 1619, 2467] }]) [cert1619, cert2467]

theorem cert3999999999932758517 : Nat.Prime 3999999999932758517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 3299, 2780937231419] }]) [cert3299, cert2780937231419]

theorem cert2311 : Nat.Prime 2311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert6689 : Nat.Prime 6689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 19] }])

theorem cert2463077 : Nat.Prime 2463077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 727] }])

theorem cert123632317485713 : Nat.Prime 123632317485713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 67, 6689, 2463077] }]) [cert6689, cert2463077]

theorem cert3999999999932758403 : Nat.Prime 3999999999932758403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2311, 123632317485713] }]) [cert2311, cert123632317485713]

theorem cert36697 : Nat.Prime 36697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 139] }])

theorem cert11821 : Nat.Prime 11821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 197] }])

theorem cert141853 : Nat.Prime 141853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11821] }]) [cert11821]

theorem cert34501 : Nat.Prime 34501 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23] }])

theorem cert128067713 : Nat.Prime 128067713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 34501] }]) [cert34501]

theorem cert3999999999932758399 : Nat.Prime 3999999999932758399 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 36697, 141853, 128067713] }]) [cert36697, cert141853, cert128067713]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert1549 : Nat.Prime 1549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert3053389 : Nat.Prime 3053389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 23, 37] }])

theorem cert5679303541 : Nat.Prime 5679303541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31, 3053389] }]) [cert3053389]

theorem cert1181295136529 : Nat.Prime 1181295136529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 5679303541] }]) [cert5679303541]

theorem cert3999999999932758307 : Nat.Prime 3999999999932758307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1093, 1549, 1181295136529] }]) [cert1093, cert1549, cert1181295136529]

theorem cert58031 : Nat.Prime 58031 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 829] }])

theorem cert9377 : Nat.Prime 9377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 293] }])

theorem cert618883 : Nat.Prime 618883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 9377] }]) [cert9377]

theorem cert25993087 : Nat.Prime 25993087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 618883] }]) [cert618883]

theorem cert86956521737668657 : Nat.Prime 86956521737668657 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 1201, 58031, 25993087] }]) [cert1201, cert58031, cert25993087]

theorem cert3999999999932758223 : Nat.Prime 3999999999932758223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 86956521737668657] }]) [cert86956521737668657]

theorem cert4457 : Nat.Prime 4457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 557] }])

theorem cert44221 : Nat.Prime 44221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 67] }])

theorem cert510463 : Nat.Prime 510463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 137] }])

theorem cert3999999999932758139 : Nat.Prime 3999999999932758139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 193, 4457, 44221, 510463] }]) [cert4457, cert44221, cert510463]

theorem cert7591 : Nat.Prime 7591 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 23] }])

theorem cert23081 : Nat.Prime 23081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 577] }])

theorem cert692431 : Nat.Prime 692431 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 23081] }]) [cert23081]

theorem cert999999999983189531 : Nat.Prime 999999999983189531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 37, 1069, 7591, 692431] }]) [cert1069, cert7591, cert692431]

theorem cert1999999999966379063 : Nat.Prime 1999999999966379063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 999999999983189531] }]) [cert999999999983189531]

theorem cert3999999999932758127 : Nat.Prime 3999999999932758127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1999999999966379063] }]) [cert1999999999966379063]

theorem cert14321 : Nat.Prime 14321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 179] }])

theorem cert28643 : Nat.Prime 28643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 14321] }]) [cert14321]

theorem cert6133 : Nat.Prime 6133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 73] }])

theorem cert13177 : Nat.Prime 13177 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 61] }])

theorem cert52709 : Nat.Prime 52709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13177] }]) [cert13177]

theorem cert69825088153 : Nat.Prime 69825088153 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 6133, 52709] }]) [cert6133, cert52709]

theorem cert3999999999932758001 : Nat.Prime 3999999999932758001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 28643, 69825088153] }]) [cert28643, cert69825088153]

theorem cert3499 : Nat.Prime 3499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 53] }])

theorem cert1879 : Nat.Prime 1879 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 313] }])

theorem cert22549 : Nat.Prime 22549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1879] }]) [cert1879]

theorem cert324795797 : Nat.Prime 324795797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 277, 22549] }]) [cert22549]

theorem cert16239789851 : Nat.Prime 16239789851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 324795797] }]) [cert324795797]

theorem cert3999999999932757707 : Nat.Prime 3999999999932757707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 577, 3499, 16239789851] }]) [cert3499, cert16239789851]

theorem cert253879 : Nat.Prime 253879 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 19, 131] }])

theorem cert2818421 : Nat.Prime 2818421 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 5, 11, 23, 557] }])

theorem cert1302110503 : Nat.Prime 1302110503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 2818421] }]) [cert2818421]

theorem cert3999999999932757701 : Nat.Prime 3999999999932757701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 253879, 1302110503] }]) [cert253879, cert1302110503]

theorem cert1109607293 : Nat.Prime 1109607293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307, 701, 1289] }]) [cert1289]

theorem cert1087 : Nat.Prime 1087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert30707 : Nat.Prime 30707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 1181] }]) [cert1181]

theorem cert1802439487 : Nat.Prime 1802439487 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1087, 30707] }]) [cert1087, cert30707]

theorem cert3999999999932757383 : Nat.Prime 3999999999932757383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1109607293, 1802439487] }]) [cert1109607293, cert1802439487]

theorem cert138587 : Nat.Prime 138587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 521] }])

theorem cert10243 : Nat.Prime 10243 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 569] }])

theorem cert1905199 : Nat.Prime 1905199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 10243] }]) [cert10243]

theorem cert759545685331 : Nat.Prime 759545685331 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 97, 137, 1905199] }]) [cert1905199]

theorem cert3999999999932757287 : Nat.Prime 3999999999932757287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 138587, 759545685331] }]) [cert138587, cert759545685331]

end Rolled09Anchors
