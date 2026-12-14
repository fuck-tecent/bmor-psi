import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row15.Cert0
namespace Rolled15Anchors
theorem cert38633218541 : Nat.Prime 38633218541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 275951561] }]) [cert275951561]

theorem cert1520912547522089 : Nat.Prime 1520912547522089 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 19, 37, 38633218541] }]) [cert38633218541]

theorem cert3999999999983094071 : Nat.Prime 3999999999983094071 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 5, 263, 1520912547522089] }]) [cert1520912547522089]

theorem cert2171626453 : Nat.Prime 2171626453 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 59, 101, 191] }])

theorem cert99443118535777 : Nat.Prime 99443118535777 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 53, 2171626453] }]) [cert2171626453]

theorem cert3999999999983094049 : Nat.Prime 3999999999983094049 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 419, 99443118535777] }]) [cert99443118535777]

theorem cert1652137 : Nat.Prime 1652137 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23, 41, 73] }])

theorem cert404671 : Nat.Prime 404671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 41, 47] }])

theorem cert4046711 : Nat.Prime 4046711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 404671] }]) [cert404671]

theorem cert3999999999983094031 : Nat.Prime 3999999999983094031 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 11, 37, 1652137, 4046711] }]) [cert1652137, cert4046711]

theorem cert2357 : Nat.Prime 2357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 31] }])

theorem cert35684981 : Nat.Prime 35684981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 757, 2357] }]) [cert2357]

theorem cert6961 : Nat.Prime 6961 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 29] }])

theorem cert292363 : Nat.Prime 292363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 6961] }]) [cert6961]

theorem cert131563351 : Nat.Prime 131563351 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 292363] }]) [cert292363]

theorem cert3999999999983094013 : Nat.Prime 3999999999983094013 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 35684981, 131563351] }]) [cert35684981, cert131563351]

theorem cert3581 : Nat.Prime 3581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 179] }])

theorem cert4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 439] }])

theorem cert1723 : Nat.Prime 1723 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 41] }])

theorem cert4555613 : Nat.Prime 4555613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 661, 1723] }]) [cert1723]

theorem cert320059146929 : Nat.Prime 320059146929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4391, 4555613] }]) [cert4391, cert4555613]

theorem cert3999999999983094011 : Nat.Prime 3999999999983094011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 349, 3581, 320059146929] }]) [cert3581, cert320059146929]

theorem cert10181 : Nat.Prime 10181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 509] }])

theorem cert1438991 : Nat.Prime 1438991 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 7, 61, 337] }])

theorem cert171867329077 : Nat.Prime 171867329077 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 269, 1438991] }]) [cert1438991]

theorem cert3999999999983093983 : Nat.Prime 3999999999983093983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 127, 10181, 171867329077] }]) [cert10181, cert171867329077]

theorem cert8377 : Nat.Prime 8377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 349] }])

theorem cert10090963 : Nat.Prime 10090963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 673] }])

theorem cert507191982307 : Nat.Prime 507191982307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 8377, 10090963] }]) [cert8377, cert10090963]

theorem cert3999999999983093921 : Nat.Prime 3999999999983093921 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 4481, 507191982307] }]) [cert4481, cert507191982307]

theorem cert2069 : Nat.Prime 2069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47] }])

theorem cert136653313 : Nat.Prime 136653313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 2069] }]) [cert2069]

theorem cert1231 : Nat.Prime 1231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert22159 : Nat.Prime 22159 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1231] }]) [cert1231]

theorem cert243926273 : Nat.Prime 243926273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 22159] }]) [cert22159]

theorem cert3999999999983093881 : Nat.Prime 3999999999983093881 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 136653313, 243926273] }]) [cert136653313, cert243926273]

theorem cert2677 : Nat.Prime 2677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])

theorem cert10709 : Nat.Prime 10709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2677] }]) [cert2677]

theorem cert21419 : Nat.Prime 21419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10709] }]) [cert10709]

theorem cert42839 : Nat.Prime 42839 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 21419] }]) [cert21419]

theorem cert357060929 : Nat.Prime 357060929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 173, 271] }])

theorem cert324211323533 : Nat.Prime 324211323533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 227, 357060929] }]) [cert357060929]

theorem cert3999999999983093857 : Nat.Prime 3999999999983093857 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 42839, 324211323533] }]) [cert42839, cert324211323533]

theorem cert106129 : Nat.Prime 106129 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 11, 67] }])

theorem cert3183871 : Nat.Prime 3183871 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 106129] }]) [cert106129]

theorem cert171401 : Nat.Prime 171401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 857] }])

theorem cert28553006987 : Nat.Prime 28553006987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 73, 163, 171401] }]) [cert171401]

theorem cert3999999999983093789 : Nat.Prime 3999999999983093789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 3183871, 28553006987] }]) [cert3183871, cert28553006987]

theorem cert166853 : Nat.Prime 166853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 59, 101] }])

theorem cert30033541 : Nat.Prime 30033541 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 166853] }]) [cert166853]

theorem cert3907 : Nat.Prime 3907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 31] }])

theorem cert70327 : Nat.Prime 70327 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 3907] }]) [cert3907]

theorem cert5122478027 : Nat.Prime 5122478027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 461, 70327] }]) [cert70327]

theorem cert3999999999983093783 : Nat.Prime 3999999999983093783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 30033541, 5122478027] }]) [cert30033541, cert5122478027]

theorem cert9613 : Nat.Prime 9613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89] }])

theorem cert38453 : Nat.Prime 38453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9613] }]) [cert9613]

theorem cert76907 : Nat.Prime 76907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 38453] }]) [cert38453]

theorem cert12920377 : Nat.Prime 12920377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 76907] }]) [cert76907]

theorem cert545730883727 : Nat.Prime 545730883727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 431, 12920377] }]) [cert12920377]

theorem cert3999999999983093741 : Nat.Prime 3999999999983093741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 79, 4639, 545730883727] }]) [cert4639, cert545730883727]

theorem cert1759 : Nat.Prime 1759 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 293] }])

theorem cert122602301 : Nat.Prime 122602301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 41, 1759] }]) [cert1759]

theorem cert980818409 : Nat.Prime 980818409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 122602301] }]) [cert122602301]

theorem cert8721437292829 : Nat.Prime 8721437292829 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 19, 980818409] }]) [cert980818409]

theorem cert3401360544203311 : Nat.Prime 3401360544203311 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 13, 8721437292829] }]) [cert8721437292829]

theorem cert3999999999983093737 : Nat.Prime 3999999999983093737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 3401360544203311] }]) [cert3401360544203311]

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert66137 : Nat.Prime 66137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1181] }]) [cert1181]

theorem cert525661571 : Nat.Prime 525661571 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 101, 149, 499] }])

theorem cert3999999999983093713 : Nat.Prime 3999999999983093713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 47, 66137, 525661571] }]) [cert66137, cert525661571]

theorem cert7177 : Nat.Prime 7177 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 23] }])

theorem cert19421 : Nat.Prime 19421 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 971] }])

theorem cert134770889487301 : Nat.Prime 134770889487301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 293, 7177, 19421] }]) [cert7177, cert19421]

theorem cert3999999999983093681 : Nat.Prime 3999999999983093681 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 53, 134770889487301] }]) [cert134770889487301]

theorem cert208391 : Nat.Prime 208391 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 13, 229] }])

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert23015212123 : Nat.Prime 23015212123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 271, 1213, 1667] }]) [cert1213, cert1667]

theorem cert3999999999983093563 : Nat.Prime 3999999999983093563 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 139, 208391, 23015212123] }]) [cert208391, cert23015212123]

theorem cert9661 : Nat.Prime 9661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 23] }])

theorem cert36054853 : Nat.Prime 36054853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311, 9661] }]) [cert9661]

theorem cert42539137 : Nat.Prime 42539137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 2357] }]) [cert2357]

theorem cert3999999999983093489 : Nat.Prime 3999999999983093489 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163, 36054853, 42539137] }]) [cert36054853, cert42539137]

theorem cert1291 : Nat.Prime 1291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43] }])

theorem cert2389 : Nat.Prime 2389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 199] }])

theorem cert26985709 : Nat.Prime 26985709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 47, 389] }])

theorem cert3999999999983093461 : Nat.Prime 3999999999983093461 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 89, 1291, 2389, 26985709] }]) [cert1291, cert2389, cert26985709]

theorem cert292801 : Nat.Prime 292801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 61] }])

theorem cert55632191 : Nat.Prime 55632191 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 19, 292801] }]) [cert292801]

theorem cert663024452339 : Nat.Prime 663024452339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 101, 55632191] }]) [cert55632191]

theorem cert3999999999983093441 : Nat.Prime 3999999999983093441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 1109, 663024452339] }]) [cert1109, cert663024452339]

theorem cert45757 : Nat.Prime 45757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 41] }])

theorem cert39679 : Nat.Prime 39679 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 389] }])

theorem cert34044583 : Nat.Prime 34044583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 13, 39679] }]) [cert39679]

theorem cert1361783321 : Nat.Prime 1361783321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 34044583] }]) [cert34044583]

theorem cert3999999999983093419 : Nat.Prime 3999999999983093419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 823, 45757, 1361783321] }]) [cert45757, cert1361783321]

theorem cert56731 : Nat.Prime 56731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31, 61] }])

theorem cert2333 : Nat.Prime 2333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53] }])

theorem cert35447 : Nat.Prime 35447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 479] }])

theorem cert173665487101 : Nat.Prime 173665487101 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 2333, 35447] }]) [cert2333, cert35447]

theorem cert3999999999983093387 : Nat.Prime 3999999999983093387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 56731, 173665487101] }]) [cert56731, cert173665487101]

theorem cert2441 : Nat.Prime 2441 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 61] }])

theorem cert491329 : Nat.Prime 491329 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 853] }])

theorem cert29479741 : Nat.Prime 29479741 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 491329] }]) [cert491329]

theorem cert644132340851 : Nat.Prime 644132340851 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 19, 23, 29479741] }]) [cert29479741]

theorem cert1288264681703 : Nat.Prime 1288264681703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 644132340851] }]) [cert644132340851]

theorem cert37735849056444277 : Nat.Prime 37735849056444277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2441, 1288264681703] }]) [cert2441, cert1288264681703]

theorem cert3999999999983093363 : Nat.Prime 3999999999983093363 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 37735849056444277] }]) [cert37735849056444277]

theorem cert14939 : Nat.Prime 14939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 97] }])

theorem cert29879 : Nat.Prime 29879 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 14939] }]) [cert14939]

theorem cert382507 : Nat.Prime 382507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 1723] }]) [cert1723]

theorem cert220324033 : Nat.Prime 220324033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 382507] }]) [cert382507]

theorem cert3999999999983093341 : Nat.Prime 3999999999983093341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 19, 41, 29879, 220324033] }]) [cert29879, cert220324033]

theorem cert21517 : Nat.Prime 21517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 163] }])

theorem cert989783 : Nat.Prime 989783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 21517] }]) [cert21517]

theorem cert269220977 : Nat.Prime 269220977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 989783] }]) [cert989783]

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert2671 : Nat.Prime 2671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 89] }])

theorem cert928605203 : Nat.Prime 928605203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 1307, 2671] }]) [cert1307, cert2671]

theorem cert3999999999983093297 : Nat.Prime 3999999999983093297 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 269220977, 928605203] }]) [cert269220977, cert928605203]

theorem cert4245091 : Nat.Prime 4245091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71, 1993] }]) [cert1993]

theorem cert305857 : Nat.Prime 305857 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 59] }])

theorem cert5505427 : Nat.Prime 5505427 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 305857] }]) [cert305857]

theorem cert499999999997886659 : Nat.Prime 499999999997886659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 563, 4245091, 5505427] }]) [cert4245091, cert5505427]

theorem cert3999999999983093273 : Nat.Prime 3999999999983093273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999997886659] }]) [cert499999999997886659]

theorem cert6481 : Nat.Prime 6481 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert30841 : Nat.Prime 30841 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 257] }])

theorem cert60161 : Nat.Prime 60161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47] }])

theorem cert11132552407 : Nat.Prime 11132552407 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 30841, 60161] }]) [cert30841, cert60161]

theorem cert432900432898603 : Nat.Prime 432900432898603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6481, 11132552407] }]) [cert6481, cert11132552407]

theorem cert2597402597391619 : Nat.Prime 2597402597391619 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 432900432898603] }]) [cert432900432898603]

theorem cert3999999999983093261 : Nat.Prime 3999999999983093261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11, 2597402597391619] }]) [cert2597402597391619]

theorem cert2972408617 : Nat.Prime 2972408617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 83, 4481] }]) [cert4481]

theorem cert172043010751961 : Nat.Prime 172043010751961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1447, 2972408617] }]) [cert1447, cert2972408617]

theorem cert3999999999983093251 : Nat.Prime 3999999999983093251 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 31, 172043010751961] }]) [cert172043010751961]

theorem cert21701 : Nat.Prime 21701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 31] }])

theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])

theorem cert15791 : Nat.Prime 15791 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 5, 1579] }]) [cert1579]

theorem cert31583 : Nat.Prime 31583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 15791] }]) [cert15791]

theorem cert9215655555619 : Nat.Prime 9215655555619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 21701, 31583] }]) [cert21701, cert31583]

theorem cert3999999999983093237 : Nat.Prime 3999999999983093237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 17, 491, 9215655555619] }]) [cert9215655555619]

theorem cert6101 : Nat.Prime 6101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 61] }])

theorem cert12203 : Nat.Prime 12203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6101] }]) [cert6101]

theorem cert24407 : Nat.Prime 24407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 12203] }]) [cert12203]

theorem cert8707 : Nat.Prime 8707 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1451] }]) [cert1451]

theorem cert87071 : Nat.Prime 87071 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 8707] }]) [cert8707]

theorem cert256685309 : Nat.Prime 256685309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 67, 87071] }]) [cert87071]

theorem cert3999999999983093189 : Nat.Prime 3999999999983093189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 31, 271, 24407, 256685309] }]) [cert24407, cert256685309]

theorem cert2473 : Nat.Prime 2473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103] }])

theorem cert65437 : Nat.Prime 65437 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 19, 41] }])

theorem cert22109081 : Nat.Prime 22109081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 281] }])

theorem cert3999999999983093159 : Nat.Prime 3999999999983093159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 43, 2473, 65437, 22109081] }]) [cert2473, cert65437, cert22109081]

theorem cert8123 : Nat.Prime 8123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 131] }])

theorem cert156703 : Nat.Prime 156703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 41] }])

theorem cert19431173 : Nat.Prime 19431173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 156703] }]) [cert156703]

theorem cert3999999999983093149 : Nat.Prime 3999999999983093149 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 47, 131, 8123, 19431173] }]) [cert8123, cert19431173]

theorem cert4271 : Nat.Prime 4271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61] }])

theorem cert2981159 : Nat.Prime 2981159 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 349, 4271] }]) [cert4271]

theorem cert7650413 : Nat.Prime 7650413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 59, 421] }])

theorem cert3999999999983093129 : Nat.Prime 3999999999983093129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1993, 2981159, 7650413] }]) [cert1993, cert2981159, cert7650413]

theorem cert2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])

theorem cert2134728797 : Nat.Prime 2134728797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 59, 5381] }]) [cert5381]

theorem cert181818181817413321 : Nat.Prime 181818181817413321 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 317, 2239, 2134728797] }]) [cert2239, cert2134728797]

theorem cert3999999999983093063 : Nat.Prime 3999999999983093063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 181818181817413321] }]) [cert181818181817413321]

theorem cert13901 : Nat.Prime 13901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 139] }])

theorem cert573569 : Nat.Prime 573569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4481] }]) [cert4481]

theorem cert10324243 : Nat.Prime 10324243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 573569] }]) [cert573569]

theorem cert27842356576943 : Nat.Prime 27842356576943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 97, 13901, 10324243] }]) [cert13901, cert10324243]

theorem cert3999999999983093039 : Nat.Prime 3999999999983093039 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 29, 2477, 27842356576943] }]) [cert2477, cert27842356576943]

theorem cert2309 : Nat.Prime 2309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 577] }])

theorem cert35863 : Nat.Prime 35863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 139] }])

theorem cert430357 : Nat.Prime 430357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 35863] }]) [cert35863]

theorem cert13361213732599 : Nat.Prime 13361213732599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 83, 2309, 430357] }]) [cert2309, cert430357]

theorem cert3999999999983093027 : Nat.Prime 3999999999983093027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 181, 827, 13361213732599] }]) [cert13361213732599]

theorem cert2017 : Nat.Prime 2017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7] }])

theorem cert2903 : Nat.Prime 2903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1451] }]) [cert1451]

theorem cert3359 : Nat.Prime 3359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 73] }])

theorem cert1612786168739 : Nat.Prime 1612786168739 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 41, 2017, 2903, 3359] }]) [cert2017, cert2903, cert3359]

theorem cert3999999999983093021 : Nat.Prime 3999999999983093021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 269, 461, 1612786168739] }]) [cert1612786168739]

theorem cert5197 : Nat.Prime 5197 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 433] }])

theorem cert20789 : Nat.Prime 20789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5197] }]) [cert5197]

theorem cert41579 : Nat.Prime 41579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 20789] }]) [cert20789]

theorem cert977272817 : Nat.Prime 977272817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 113, 41579] }]) [cert41579]

theorem cert100100100099677 : Nat.Prime 100100100099677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 883, 977272817] }]) [cert977272817]

theorem cert44444444444256589 : Nat.Prime 44444444444256589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 100100100099677] }]) [cert100100100099677]

theorem cert3999999999983093011 : Nat.Prime 3999999999983093011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 44444444444256589] }]) [cert44444444444256589]

theorem cert9931 : Nat.Prime 9931 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 331] }])

theorem cert357517 : Nat.Prime 357517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 9931] }]) [cert9931]

theorem cert134769317 : Nat.Prime 134769317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 307, 907] }])

theorem cert3999999999983093003 : Nat.Prime 3999999999983093003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 31, 103, 357517, 134769317] }]) [cert357517, cert134769317]

theorem cert455491 : Nat.Prime 455491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 241] }])

theorem cert2104703 : Nat.Prime 2104703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 103, 601] }])

theorem cert4209407 : Nat.Prime 4209407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2104703] }]) [cert2104703]

theorem cert1321753799 : Nat.Prime 1321753799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 157, 4209407] }]) [cert4209407]

theorem cert3999999999983092997 : Nat.Prime 3999999999983092997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 151, 455491, 1321753799] }]) [cert455491, cert1321753799]

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert12613 : Nat.Prime 12613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1051] }]) [cert1051]

theorem cert908137 : Nat.Prime 908137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 12613] }]) [cert12613]

theorem cert1076750796791 : Nat.Prime 1076750796791 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 139, 853, 908137] }]) [cert908137]

theorem cert27995520716567 : Nat.Prime 27995520716567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 1076750796791] }]) [cert1076750796791]

theorem cert3999999999983092961 : Nat.Prime 3999999999983092961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 47, 27995520716567] }]) [cert27995520716567]

theorem cert38873 : Nat.Prime 38873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 113] }])

theorem cert77747 : Nat.Prime 77747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 38873] }]) [cert38873]

theorem cert466483 : Nat.Prime 466483 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 77747] }]) [cert77747]

theorem cert102829 : Nat.Prime 102829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 19, 41] }])

theorem cert7366669561 : Nat.Prime 7366669561 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 199, 102829] }]) [cert102829]

theorem cert3999999999983092933 : Nat.Prime 3999999999983092933 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 97, 466483, 7366669561] }]) [cert466483, cert7366669561]

theorem cert12941 : Nat.Prime 12941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 647] }])

theorem cert4003 : Nat.Prime 4003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 29] }])

theorem cert120091 : Nat.Prime 120091 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 4003] }]) [cert4003]

theorem cert720547 : Nat.Prime 720547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 120091] }]) [cert120091]

theorem cert136903931 : Nat.Prime 136903931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 720547] }]) [cert720547]

theorem cert7490636704088189 : Nat.Prime 7490636704088189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 151, 12941, 136903931] }]) [cert12941, cert136903931]

theorem cert3999999999983092927 : Nat.Prime 3999999999983092927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 89, 7490636704088189] }]) [cert7490636704088189]

theorem cert20173 : Nat.Prime 20173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41] }])

theorem cert38449 : Nat.Prime 38449 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 89] }])

theorem cert9381557 : Nat.Prime 9381557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 38449] }]) [cert38449]

theorem cert5347487491 : Nat.Prime 5347487491 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 19, 9381557] }]) [cert9381557]

theorem cert5507912115731 : Nat.Prime 5507912115731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 103, 5347487491] }]) [cert5347487491]

theorem cert3999999999983092669 : Nat.Prime 3999999999983092669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 20173, 5507912115731] }]) [cert20173, cert5507912115731]

theorem cert7577 : Nat.Prime 7577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 947] }])

theorem cert1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])

theorem cert8923 : Nat.Prime 8923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1487] }]) [cert1487]

theorem cert2609 : Nat.Prime 2609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163] }])

theorem cert36527 : Nat.Prime 36527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 2609] }]) [cert2609]

theorem cert64871953 : Nat.Prime 64871953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 36527] }]) [cert36527]

theorem cert3999999999983092657 : Nat.Prime 3999999999983092657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 7577, 8923, 64871953] }]) [cert7577, cert8923, cert64871953]

theorem cert517721 : Nat.Prime 517721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 43] }])

theorem cert175753 : Nat.Prime 175753 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2441] }]) [cert2441]

theorem cert703013 : Nat.Prime 703013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 175753] }]) [cert175753]

theorem cert2429612929 : Nat.Prime 2429612929 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 703013] }]) [cert703013]

theorem cert3999999999983092621 : Nat.Prime 3999999999983092621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 53, 517721, 2429612929] }]) [cert517721, cert2429612929]

theorem cert20023 : Nat.Prime 20023 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 71] }])

theorem cert2083 : Nat.Prime 2083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 347] }])

theorem cert3511 : Nat.Prime 3511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert3802974761 : Nat.Prime 3802974761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 2083, 3511] }]) [cert2083, cert3511]

theorem cert3999999999983092591 : Nat.Prime 3999999999983092591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 103, 20023, 3802974761] }]) [cert20023, cert3802974761]

theorem cert4000561 : Nat.Prime 4000561 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 79, 211] }])

theorem cert5232733789 : Nat.Prime 5232733789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 109, 4000561] }]) [cert4000561]

theorem cert3999999999983092577 : Nat.Prime 3999999999983092577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113, 179, 1181, 5232733789] }]) [cert1181, cert5232733789]

theorem cert3943 : Nat.Prime 3943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 73] }])

theorem cert15773 : Nat.Prime 15773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3943] }]) [cert3943]

theorem cert2957 : Nat.Prime 2957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 739] }])

theorem cert1833341 : Nat.Prime 1833341 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 31, 2957] }]) [cert2957]

theorem cert12679896024799 : Nat.Prime 12679896024799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 101, 113, 1833341] }]) [cert1833341]

theorem cert3999999999983092541 : Nat.Prime 3999999999983092541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 15773, 12679896024799] }]) [cert15773, cert12679896024799]

theorem cert66571 : Nat.Prime 66571 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 317] }])

theorem cert87385433 : Nat.Prime 87385433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 263, 1013] }]) [cert1013]

theorem cert698080279229161 : Nat.Prime 698080279229161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 66571, 87385433] }]) [cert66571, cert87385433]

theorem cert3999999999983092531 : Nat.Prime 3999999999983092531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 191, 698080279229161] }]) [cert698080279229161]

theorem cert30937 : Nat.Prime 30937 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 1289] }]) [cert1289]

theorem cert1811 : Nat.Prime 1811 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 181] }])

theorem cert3623 : Nat.Prime 3623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1811] }]) [cert1811]

theorem cert7247 : Nat.Prime 7247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3623] }]) [cert3623]

theorem cert262022533 : Nat.Prime 262022533 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 131, 7247] }]) [cert7247]

end Rolled15Anchors
