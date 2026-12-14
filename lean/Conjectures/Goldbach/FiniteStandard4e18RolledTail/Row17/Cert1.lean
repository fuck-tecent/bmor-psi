import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row17.Cert0
namespace Rolled17Anchors
theorem cert1889 : Nat.Prime 1889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59] }])

theorem cert377801 : Nat.Prime 377801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1889] }]) [cert1889]

theorem cert166666666666661279 : Nat.Prime 166666666666661279 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 13, 17, 89, 103, 108877, 377801] }]) [cert108877, cert377801]

theorem cert3999999999999870697 : Nat.Prime 3999999999999870697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 166666666666661279] }]) [cert166666666666661279]

theorem cert542005420054183 : Nat.Prime 542005420054183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 23, 561082215377] }]) [cert561082215377]

theorem cert44444444444443007 : Nat.Prime 44444444444443007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 542005420054183] }]) [cert542005420054183]

theorem cert3999999999999870631 : Nat.Prime 3999999999999870631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 44444444444443007] }]) [cert44444444444443007]

theorem cert3011 : Nat.Prime 3011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 43] }])

theorem cert30781 : Nat.Prime 30781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert5231 : Nat.Prime 5231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 523] }])

theorem cert8976397 : Nat.Prime 8976397 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 13, 5231] }]) [cert5231]

theorem cert3999999999999870617 : Nat.Prime 3999999999999870617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 601, 3011, 30781, 8976397] }]) [cert3011, cert30781, cert8976397]

theorem cert46229 : Nat.Prime 46229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 127] }])

theorem cert92459 : Nat.Prime 92459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 46229] }]) [cert46229]

theorem cert54206629 : Nat.Prime 54206629 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 37, 107, 163] }])

theorem cert3999999999999870523 : Nat.Prime 3999999999999870523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 439, 92459, 54206629] }]) [cert92459, cert54206629]

theorem cert13183 : Nat.Prime 13183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13] }])

theorem cert52733 : Nat.Prime 52733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13183] }]) [cert13183]

theorem cert105467 : Nat.Prime 105467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 52733] }]) [cert52733]

theorem cert1163 : Nat.Prime 1163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 83] }])

theorem cert37217 : Nat.Prime 37217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1163] }]) [cert1163]

theorem cert223303 : Nat.Prime 223303 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37217] }]) [cert37217]

theorem cert205885367 : Nat.Prime 205885367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 461, 223303] }]) [cert223303]

theorem cert3999999999999870469 : Nat.Prime 3999999999999870469 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17, 43, 105467, 205885367] }]) [cert105467, cert205885367]

theorem cert34539683 : Nat.Prime 34539683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 19, 127, 421] }])

theorem cert3999999999999870439 : Nat.Prime 3999999999999870439 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 13, 409, 523, 631, 34539683] }]) [cert34539683]

theorem cert1319 : Nat.Prime 1319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659] }])

theorem cert36947 : Nat.Prime 36947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 29] }])

theorem cert1330093 : Nat.Prime 1330093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 36947] }]) [cert36947]

theorem cert227999129 : Nat.Prime 227999129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 59, 151, 457] }])

theorem cert3999999999999870431 : Nat.Prime 3999999999999870431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1319, 1330093, 227999129] }]) [cert1319, cert1330093, cert227999129]

theorem cert2551 : Nat.Prime 2551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert13399 : Nat.Prime 13399 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 29] }])

theorem cert1849063 : Nat.Prime 1849063 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 23, 13399] }]) [cert13399]

theorem cert7396253 : Nat.Prime 7396253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1849063] }]) [cert1849063]

theorem cert2208343 : Nat.Prime 2208343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 47, 191] }])

theorem cert35333489 : Nat.Prime 35333489 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2208343] }]) [cert2208343]

theorem cert3999999999999870403 : Nat.Prime 3999999999999870403 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 2551, 7396253, 35333489] }]) [cert2551, cert7396253, cert35333489]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert4363 : Nat.Prime 4363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 727] }])

theorem cert4999999 : Nat.Prime 4999999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 191, 4363] }]) [cert4363]

theorem cert49999991 : Nat.Prime 49999991 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 4999999] }]) [cert4999999]

theorem cert3999999999999870401 : Nat.Prime 3999999999999870401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 1451, 2027, 49999991] }]) [cert1451, cert2027, cert49999991]

theorem cert2429033 : Nat.Prime 2429033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 211, 1439] }]) [cert1439]

theorem cert4858067 : Nat.Prime 4858067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2429033] }]) [cert2429033]

theorem cert66179 : Nat.Prime 66179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 163] }])

theorem cert7941481 : Nat.Prime 7941481 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 66179] }]) [cert66179]

theorem cert285893317 : Nat.Prime 285893317 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7941481] }]) [cert7941481]

theorem cert27445758433 : Nat.Prime 27445758433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 285893317] }]) [cert285893317]

theorem cert3999999999999870331 : Nat.Prime 3999999999999870331 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 4858067, 27445758433] }]) [cert4858067, cert27445758433]

theorem cert1597 : Nat.Prime 1597 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 19] }])

theorem cert2341 : Nat.Prime 2341 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert208207 : Nat.Prime 208207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 269] }])

theorem cert3348524472691 : Nat.Prime 3348524472691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 229, 2341, 208207] }]) [cert2341, cert208207]

theorem cert3999999999999870197 : Nat.Prime 3999999999999870197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 17, 1597, 3348524472691] }]) [cert1597, cert3348524472691]

theorem cert12577 : Nat.Prime 12577 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 131] }])

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert3803 : Nat.Prime 3803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901] }]) [cert1901]

theorem cert43019 : Nat.Prime 43019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 157] }])

theorem cert12905701 : Nat.Prime 12905701 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 43019] }]) [cert43019]

theorem cert2650340568763 : Nat.Prime 2650340568763 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3803, 12905701] }]) [cert3803, cert12905701]

theorem cert3999999999999870121 : Nat.Prime 3999999999999870121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 12577, 2650340568763] }]) [cert12577, cert2650340568763]

theorem cert708221 : Nat.Prime 708221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 2083] }]) [cert2083]

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert16611630949 : Nat.Prime 16611630949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 167, 239, 1051] }]) [cert1051]

theorem cert564795452267 : Nat.Prime 564795452267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 16611630949] }]) [cert16611630949]

theorem cert3999999999999870071 : Nat.Prime 3999999999999870071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 708221, 564795452267] }]) [cert708221, cert564795452267]

theorem cert1873 : Nat.Prime 1873 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13] }])

theorem cert67429 : Nat.Prime 67429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1873] }]) [cert1873]

theorem cert3851 : Nat.Prime 3851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11] }])

theorem cert30809 : Nat.Prime 30809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3851] }]) [cert3851]

theorem cert3342821 : Nat.Prime 3342821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 23, 43] }])

theorem cert6685643 : Nat.Prime 6685643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3342821] }]) [cert3342821]

theorem cert3295647602993 : Nat.Prime 3295647602993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 30809, 6685643] }]) [cert30809, cert6685643]

theorem cert3999999999999869947 : Nat.Prime 3999999999999869947 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 67429, 3295647602993] }]) [cert67429, cert3295647602993]

theorem cert3463 : Nat.Prime 3463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 577] }])

theorem cert13669 : Nat.Prime 13669 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 67] }])

theorem cert136691 : Nat.Prime 136691 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13669] }]) [cert13669]

theorem cert4100731 : Nat.Prime 4100731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 136691] }]) [cert136691]

theorem cert18233867585653 : Nat.Prime 18233867585653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107, 3463, 4100731] }]) [cert3463, cert4100731]

theorem cert3999999999999869917 : Nat.Prime 3999999999999869917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 181, 18233867585653] }]) [cert18233867585653]

theorem cert17981 : Nat.Prime 17981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 31] }])

theorem cert25247 : Nat.Prime 25247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 971] }])

theorem cert353459 : Nat.Prime 353459 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 25247] }]) [cert25247]

theorem cert3999999999999869893 : Nat.Prime 3999999999999869893 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 31, 47, 71, 17981, 353459] }]) [cert17981, cert353459]

theorem cert7529 : Nat.Prime 7529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 941] }])

theorem cert225871 : Nat.Prime 225871 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7529] }]) [cert7529]

theorem cert50513 : Nat.Prime 50513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 41] }])

theorem cert357328963 : Nat.Prime 357328963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 131, 50513] }]) [cert50513]

theorem cert3999999999999869881 : Nat.Prime 3999999999999869881 := by
  primality (cert := .witnesses [.lucas { root := 37, primeFactors := [2, 3, 5, 7, 59, 225871, 357328963] }]) [cert225871, cert357328963]

theorem cert195809 : Nat.Prime 195809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 211] }])

theorem cert6236516651 : Nat.Prime 6236516651 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 13, 195809] }]) [cert195809]

theorem cert18684603886397 : Nat.Prime 18684603886397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107, 6236516651] }]) [cert6236516651]

theorem cert249999999999991861 : Nat.Prime 249999999999991861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 223, 18684603886397] }]) [cert18684603886397]

theorem cert3999999999999869777 : Nat.Prime 3999999999999869777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 249999999999991861] }]) [cert249999999999991861]

theorem cert39619 : Nat.Prime 39619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 71] }])

theorem cert7606849 : Nat.Prime 7606849 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 39619] }]) [cert39619]

theorem cert156371 : Nat.Prime 156371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 823] }])

theorem cert43158397 : Nat.Prime 43158397 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 156371] }]) [cert156371]

theorem cert3999999999999869753 : Nat.Prime 3999999999999869753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1523, 7606849, 43158397] }]) [cert1523, cert7606849, cert43158397]

theorem cert79283 : Nat.Prime 79283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 809] }])

theorem cert158567 : Nat.Prime 158567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 79283] }]) [cert79283]

theorem cert14271031 : Nat.Prime 14271031 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 158567] }]) [cert158567]

theorem cert137131 : Nat.Prime 137131 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 653] }])

theorem cert72953693 : Nat.Prime 72953693 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19, 137131] }]) [cert137131]

theorem cert3999999999999869687 : Nat.Prime 3999999999999869687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 113, 14271031, 72953693] }]) [cert14271031, cert72953693]

theorem cert47041 : Nat.Prime 47041 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 5, 7] }])

theorem cert2213 : Nat.Prime 2213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 79] }])

theorem cert6353 : Nat.Prime 6353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 397] }])

theorem cert38119 : Nat.Prime 38119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6353] }]) [cert6353]

theorem cert506144083 : Nat.Prime 506144083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2213, 38119] }]) [cert2213, cert38119]

theorem cert21258051487 : Nat.Prime 21258051487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 506144083] }]) [cert506144083]

theorem cert3999999999999869 : Nat.Prime 3999999999999869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47041, 21258051487] }]) [cert47041, cert21258051487]

theorem cert7999999999999739 : Nat.Prime 7999999999999739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3999999999999869] }]) [cert3999999999999869]

theorem cert3999999999999869501 : Nat.Prime 3999999999999869501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7999999999999739] }]) [cert7999999999999739]

theorem cert2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert231131413 : Nat.Prime 231131413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 71, 2917] }]) [cert2917]

theorem cert6163 : Nat.Prime 6163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 79] }])

theorem cert36979 : Nat.Prime 36979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6163] }]) [cert6163]

theorem cert332811001 : Nat.Prime 332811001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 36979] }]) [cert36979]

theorem cert3999999999999869477 : Nat.Prime 3999999999999869477 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 231131413, 332811001] }]) [cert231131413, cert332811001]

theorem cert4861 : Nat.Prime 4861 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert4820936161 : Nat.Prime 4820936161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 23, 1511] }]) [cert1511]

theorem cert539944850033 : Nat.Prime 539944850033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 4820936161] }]) [cert4820936161]

theorem cert3999999999999869413 : Nat.Prime 3999999999999869413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 127, 4861, 539944850033] }]) [cert4861, cert539944850033]

theorem cert2251 : Nat.Prime 2251 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert8243 : Nat.Prime 8243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 317] }])

theorem cert16487 : Nat.Prime 16487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 8243] }]) [cert8243]

theorem cert4021 : Nat.Prime 4021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 67] }])

theorem cert72379 : Nat.Prime 72379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4021] }]) [cert4021]

theorem cert82729 : Nat.Prime 82729 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 383] }])

theorem cert3999999999999869407 : Nat.Prime 3999999999999869407 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2251, 16487, 72379, 82729] }]) [cert2251, cert16487, cert72379, cert82729]

theorem cert25903 : Nat.Prime 25903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1439] }]) [cert1439]

theorem cert47297 : Nat.Prime 47297 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 739] }])

theorem cert6709 : Nat.Prime 6709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 43] }])

theorem cert120763 : Nat.Prime 120763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6709] }]) [cert6709]

theorem cert3999999999999869389 : Nat.Prime 3999999999999869389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 751, 25903, 47297, 120763] }]) [cert25903, cert47297, cert120763]

theorem cert1489 : Nat.Prime 1489 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31] }])

theorem cert9199 : Nat.Prime 9199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 73] }])

theorem cert1367 : Nat.Prime 1367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 683] }])

theorem cert1667741 : Nat.Prime 1667741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 61, 1367] }]) [cert1367]

theorem cert213470849 : Nat.Prime 213470849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1667741] }]) [cert1667741]

theorem cert3999999999999869353 : Nat.Prime 3999999999999869353 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 1489, 9199, 213470849] }]) [cert1489, cert9199, cert213470849]

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert9767 : Nat.Prime 9767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 257] }])

theorem cert3821 : Nat.Prime 3821 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 191] }])

theorem cert7643 : Nat.Prime 7643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3821] }]) [cert3821]

theorem cert61602581 : Nat.Prime 61602581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 31, 7643] }]) [cert7643]

theorem cert3999999999999869273 : Nat.Prime 3999999999999869273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31, 2437, 9767, 61602581] }]) [cert2437, cert9767, cert61602581]

theorem cert149531 : Nat.Prime 149531 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 19, 787] }])

theorem cert299063 : Nat.Prime 299063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 149531] }]) [cert149531]

theorem cert1619 : Nat.Prime 1619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 809] }])

theorem cert3477613 : Nat.Prime 3477613 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 179, 1619] }]) [cert1619]

theorem cert6687554127391 : Nat.Prime 6687554127391 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 23, 929, 3477613] }]) [cert3477613]

theorem cert3999999999999869267 : Nat.Prime 3999999999999869267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 299063, 6687554127391] }]) [cert299063, cert6687554127391]

theorem cert1601 : Nat.Prime 1601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert8377 : Nat.Prime 8377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 349] }])

theorem cert7523 : Nat.Prime 7523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3761] }]) [cert3761]

theorem cert45139 : Nat.Prime 45139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7523] }]) [cert7523]

theorem cert1805561 : Nat.Prime 1805561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 45139] }]) [cert45139]

theorem cert3999999999999869249 : Nat.Prime 3999999999999869249 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 89, 1601, 8377, 1805561] }]) [cert1601, cert8377, cert1805561]

theorem cert594091 : Nat.Prime 594091 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 7, 23, 41] }])

theorem cert122203 : Nat.Prime 122203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 73] }])

theorem cert2688467 : Nat.Prime 2688467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 122203] }]) [cert122203]

theorem cert1602326333 : Nat.Prime 1602326333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 149, 2688467] }]) [cert2688467]

theorem cert3999999999999869207 : Nat.Prime 3999999999999869207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 191, 594091, 1602326333] }]) [cert594091, cert1602326333]

theorem cert1747 : Nat.Prime 1747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97] }])

theorem cert6829 : Nat.Prime 6829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 569] }])

theorem cert210076313 : Nat.Prime 210076313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 53, 89, 293] }])

theorem cert95238095238092123 : Nat.Prime 95238095238092123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 1747, 6829, 210076313] }]) [cert1747, cert6829, cert210076313]

theorem cert3999999999999869167 : Nat.Prime 3999999999999869167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 95238095238092123] }]) [cert95238095238092123]

theorem cert1283 : Nat.Prime 1283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 641] }])

theorem cert3989 : Nat.Prime 3989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 997] }])

theorem cert119671 : Nat.Prime 119671 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 3989] }]) [cert3989]

theorem cert20655453943 : Nat.Prime 20655453943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 223, 119671] }]) [cert119671]

theorem cert3999999999999869123 : Nat.Prime 3999999999999869123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 463, 1283, 20655453943] }]) [cert1283, cert20655453943]

theorem cert7121 : Nat.Prime 7121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 89] }])

theorem cert14243 : Nat.Prime 14243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7121] }]) [cert7121]

theorem cert22853 : Nat.Prime 22853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 197] }])

theorem cert594179 : Nat.Prime 594179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 22853] }]) [cert22853]

theorem cert1188359 : Nat.Prime 1188359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 594179] }]) [cert594179]

theorem cert101554783423 : Nat.Prime 101554783423 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 14243, 1188359] }]) [cert14243, cert1188359]

theorem cert406219133693 : Nat.Prime 406219133693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101554783423] }]) [cert101554783423]

theorem cert3999999999999869087 : Nat.Prime 3999999999999869087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 19, 31, 643, 406219133693] }]) [cert406219133693]

theorem cert31253 : Nat.Prime 31253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 601] }])

theorem cert62507 : Nat.Prime 62507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31253] }]) [cert31253]

theorem cert3347 : Nat.Prime 3347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 239] }])

theorem cert368171 : Nat.Prime 368171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 3347] }]) [cert3347]

theorem cert154631821 : Nat.Prime 154631821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 368171] }]) [cert368171]

theorem cert1142729157191 : Nat.Prime 1142729157191 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 739, 154631821] }]) [cert154631821]

theorem cert2285458314383 : Nat.Prime 2285458314383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1142729157191] }]) [cert1142729157191]

theorem cert3999999999999869069 : Nat.Prime 3999999999999869069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 62507, 2285458314383] }]) [cert62507, cert2285458314383]

theorem cert3593 : Nat.Prime 3593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 449] }])

theorem cert7187 : Nat.Prime 7187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3593] }]) [cert3593]

theorem cert435221 : Nat.Prime 435221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 463] }])

theorem cert21517 : Nat.Prime 21517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 163] }])

theorem cert989783 : Nat.Prime 989783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 21517] }]) [cert21517]

theorem cert3999999999999868973 : Nat.Prime 3999999999999868973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 19, 7187, 435221, 989783] }]) [cert7187, cert435221, cert989783]

theorem cert14759 : Nat.Prime 14759 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 47, 157] }])

theorem cert2479513 : Nat.Prime 2479513 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 14759] }]) [cert14759]

theorem cert110042293 : Nat.Prime 110042293 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 37, 61, 239] }])

theorem cert806610007691 : Nat.Prime 806610007691 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 733, 110042293] }]) [cert110042293]

theorem cert3999999999999868967 : Nat.Prime 3999999999999868967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2479513, 806610007691] }]) [cert2479513, cert806610007691]

theorem cert26737 : Nat.Prime 26737 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 557] }])

theorem cert106949 : Nat.Prime 106949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 26737] }]) [cert26737]

theorem cert1063 : Nat.Prime 1063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59] }])

theorem cert4253 : Nat.Prime 4253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1063] }]) [cert1063]

theorem cert1663 : Nat.Prime 1663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 277] }])

theorem cert16631 : Nat.Prime 16631 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 1663] }]) [cert1663]

theorem cert99787 : Nat.Prime 99787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 16631] }]) [cert16631]

theorem cert13580611553 : Nat.Prime 13580611553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4253, 99787] }]) [cert4253, cert99787]

theorem cert3999999999999868939 : Nat.Prime 3999999999999868939 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 106949, 13580611553] }]) [cert106949, cert13580611553]

theorem cert32779 : Nat.Prime 32779 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 607] }])

theorem cert1361 : Nat.Prime 1361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert24499 : Nat.Prime 24499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1361] }]) [cert1361]

theorem cert440983 : Nat.Prime 440983 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 24499] }]) [cert24499]

theorem cert39688471 : Nat.Prime 39688471 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 440983] }]) [cert440983]

theorem cert2778192971 : Nat.Prime 2778192971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 39688471] }]) [cert39688471]

theorem cert1999999999999934459 : Nat.Prime 1999999999999934459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 139, 32779, 2778192971] }]) [cert32779, cert2778192971]

theorem cert3999999999999868919 : Nat.Prime 3999999999999868919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 1999999999999934459] }]) [cert1999999999999934459]

theorem cert11527 : Nat.Prime 11527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 113] }])

theorem cert134033 : Nat.Prime 134033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 8377] }]) [cert8377]

theorem cert110641 : Nat.Prime 110641 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 461] }])

theorem cert43149991 : Nat.Prime 43149991 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 110641] }]) [cert110641]

theorem cert3999999999999868861 : Nat.Prime 3999999999999868861 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11527, 134033, 43149991] }]) [cert11527, cert134033, cert43149991]

theorem cert7873 : Nat.Prime 7873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41] }])

theorem cert2713 : Nat.Prime 2713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 113] }])

theorem cert6087973 : Nat.Prime 6087973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 17, 2713] }]) [cert2713]

theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])

theorem cert15443 : Nat.Prime 15443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1103] }]) [cert1103]

theorem cert41726987 : Nat.Prime 41726987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 193, 15443] }]) [cert15443]

theorem cert3999999999999868847 : Nat.Prime 3999999999999868847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7873, 6087973, 41726987] }]) [cert7873, cert6087973, cert41726987]

theorem cert1493 : Nat.Prime 1493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373] }])

theorem cert253811 : Nat.Prime 253811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 1493] }]) [cert1493]

theorem cert6971 : Nat.Prime 6971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 41] }])

theorem cert2436573631 : Nat.Prime 2436573631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61, 191, 6971] }]) [cert6971]

theorem cert3999999999999868789 : Nat.Prime 3999999999999868789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 11, 253811, 2436573631] }]) [cert253811, cert2436573631]

theorem cert3359 : Nat.Prime 3359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 73] }])

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert7577 : Nat.Prime 7577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 947] }])

theorem cert33611573 : Nat.Prime 33611573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1109, 7577] }]) [cert1109, cert7577]

theorem cert19644821625019 : Nat.Prime 19644821625019 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 3359, 33611573] }]) [cert3359, cert33611573]

theorem cert166666666666661197 : Nat.Prime 166666666666661197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 101, 19644821625019] }]) [cert19644821625019]

theorem cert3999999999999868729 : Nat.Prime 3999999999999868729 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 166666666666661197] }]) [cert166666666666661197]

theorem cert68227 : Nat.Prime 68227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 137] }])

theorem cert110494991041 : Nat.Prime 110494991041 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 241, 68227] }]) [cert68227]

theorem cert1767919856657 : Nat.Prime 1767919856657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 110494991041] }]) [cert110494991041]

theorem cert3999999999999868723 : Nat.Prime 3999999999999868723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 293, 1767919856657] }]) [cert1767919856657]

theorem cert21835061 : Nat.Prime 21835061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 137, 613] }])

theorem cert282703 : Nat.Prime 282703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 53, 127] }])

theorem cert2827031 : Nat.Prime 2827031 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 282703] }]) [cert282703]

theorem cert84810931 : Nat.Prime 84810931 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 2827031] }]) [cert2827031]

theorem cert3999999999999868561 : Nat.Prime 3999999999999868561 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 21835061, 84810931] }]) [cert21835061, cert84810931]

theorem cert3391 : Nat.Prime 3391 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 113] }])

theorem cert1931 : Nat.Prime 1931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])

theorem cert3863 : Nat.Prime 3863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1931] }]) [cert1931]

theorem cert7727 : Nat.Prime 7727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3863] }]) [cert3863]

theorem cert2287 : Nat.Prime 2287 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 127] }])

theorem cert13723 : Nat.Prime 13723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2287] }]) [cert2287]

end Rolled17Anchors
