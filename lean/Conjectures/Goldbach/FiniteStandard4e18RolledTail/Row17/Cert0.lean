import Mathlib.Tactic.Primality
namespace Rolled17Anchors
theorem cert365251 : Nat.Prime 365251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 487] }])

theorem cert10227029 : Nat.Prime 10227029 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 365251] }]) [cert365251]

theorem cert81816233 : Nat.Prime 81816233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 10227029] }]) [cert10227029]

theorem cert490897399 : Nat.Prime 490897399 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 81816233] }]) [cert81816233]

theorem cert1118264274923 : Nat.Prime 1118264274923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 67, 490897399] }]) [cert490897399]

theorem cert3999999999999873157 : Nat.Prime 3999999999999873157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 97, 439, 1118264274923] }]) [cert1118264274923]

theorem cert9923 : Nat.Prime 9923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 41] }])

theorem cert3701 : Nat.Prime 3701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37] }])

theorem cert59430659 : Nat.Prime 59430659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 31, 37, 3701] }]) [cert3701]

theorem cert118861319 : Nat.Prime 118861319 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 59430659] }]) [cert59430659]

theorem cert3999999999999873061 : Nat.Prime 3999999999999873061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 83, 227, 9923, 118861319] }]) [cert9923, cert118861319]

theorem cert2137 : Nat.Prime 2137 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 89] }])

theorem cert12823 : Nat.Prime 12823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2137] }]) [cert2137]

theorem cert42982697 : Nat.Prime 42982697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 419, 12823] }]) [cert12823]

theorem cert195446105736337 : Nat.Prime 195446105736337 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 13, 347, 42982697] }]) [cert42982697]

theorem cert3999999999999873043 : Nat.Prime 3999999999999873043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 379, 195446105736337] }]) [cert195446105736337]

theorem cert17539 : Nat.Prime 17539 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 79] }])

theorem cert10739 : Nat.Prime 10739 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 13, 59] }])

theorem cert2985443 : Nat.Prime 2985443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 10739] }]) [cert10739]

theorem cert57015793374763 : Nat.Prime 57015793374763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 79, 937, 2985443] }]) [cert2985443]

theorem cert3999999999999873029 : Nat.Prime 3999999999999873029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17539, 57015793374763] }]) [cert17539, cert57015793374763]

theorem cert309259 : Nat.Prime 309259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 83] }])

theorem cert1237037 : Nat.Prime 1237037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 309259] }]) [cert309259]

theorem cert17191 : Nat.Prime 17191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 191] }])

theorem cert33682635739 : Nat.Prime 33682635739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 19, 337, 17191] }]) [cert17191]

theorem cert3999999999999872929 : Nat.Prime 3999999999999872929 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 1237037, 33682635739] }]) [cert1237037, cert33682635739]

theorem cert1453 : Nat.Prime 1453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert13711 : Nat.Prime 13711 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 457] }])

theorem cert82267 : Nat.Prime 82267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13711] }]) [cert13711]

theorem cert13820857 : Nat.Prime 13820857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 82267] }]) [cert82267]

theorem cert2460112547 : Nat.Prime 2460112547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 89, 13820857] }]) [cert13820857]

theorem cert814995925020349 : Nat.Prime 814995925020349 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19, 1453, 2460112547] }]) [cert1453, cert2460112547]

theorem cert3999999999999872893 : Nat.Prime 3999999999999872893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 409, 814995925020349] }]) [cert814995925020349]

theorem cert3889 : Nat.Prime 3889 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3] }])

theorem cert4049 : Nat.Prime 4049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert6551 : Nat.Prime 6551 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 131] }])

theorem cert5345617 : Nat.Prime 5345617 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 17, 6551] }]) [cert6551]

theorem cert43288806467 : Nat.Prime 43288806467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4049, 5345617] }]) [cert4049, cert5345617]

theorem cert3999999999999872881 : Nat.Prime 3999999999999872881 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 3889, 43288806467] }]) [cert3889, cert43288806467]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert274117 : Nat.Prime 274117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 431] }])

theorem cert35899 : Nat.Prime 35899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 193] }])

theorem cert476810519 : Nat.Prime 476810519 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 29, 229, 35899] }]) [cert35899]

theorem cert1829826166514123 : Nat.Prime 1829826166514123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 274117, 476810519] }]) [cert274117, cert476810519]

theorem cert3999999999999872879 : Nat.Prime 3999999999999872879 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 1093, 1829826166514123] }]) [cert1093, cert1829826166514123]

theorem cert1439 : Nat.Prime 1439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 719] }])

theorem cert20147 : Nat.Prime 20147 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 1439] }]) [cert1439]

theorem cert3527 : Nat.Prime 3527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 43] }])

theorem cert1403747 : Nat.Prime 1403747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 199, 3527] }]) [cert3527]

theorem cert1575720044971 : Nat.Prime 1575720044971 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 31, 71, 1403747] }]) [cert1403747]

theorem cert3999999999999872863 : Nat.Prime 3999999999999872863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 20147, 1575720044971] }]) [cert20147, cert1575720044971]

theorem cert4271 : Nat.Prime 4271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61] }])

theorem cert1609 : Nat.Prime 1609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67] }])

theorem cert206281 : Nat.Prime 206281 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 191] }])

theorem cert25888678063 : Nat.Prime 25888678063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 1609, 206281] }]) [cert1609, cert206281]

theorem cert3999999999999872849 : Nat.Prime 3999999999999872849 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 17, 19, 4271, 25888678063] }]) [cert4271, cert25888678063]

theorem cert51449 : Nat.Prime 51449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59, 109] }])

theorem cert584460641 : Nat.Prime 584460641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 71, 51449] }]) [cert51449]

theorem cert35067638461 : Nat.Prime 35067638461 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 584460641] }]) [cert584460641]

theorem cert561082215377 : Nat.Prime 561082215377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 35067638461] }]) [cert35067638461]

theorem cert414078674948227 : Nat.Prime 414078674948227 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 41, 561082215377] }]) [cert561082215377]

theorem cert3999999999999872821 : Nat.Prime 3999999999999872821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 23, 414078674948227] }]) [cert414078674948227]

theorem cert2617 : Nat.Prime 2617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 109] }])

theorem cert5669 : Nat.Prime 5669 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 109] }])

theorem cert1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])

theorem cert11234107361 : Nat.Prime 11234107361 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 5, 7, 31, 257, 1259] }]) [cert1259]

theorem cert134809288333 : Nat.Prime 134809288333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11234107361] }]) [cert11234107361]

theorem cert3999999999999872819 : Nat.Prime 3999999999999872819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2617, 5669, 134809288333] }]) [cert2617, cert5669, cert134809288333]

theorem cert1697 : Nat.Prime 1697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53] }])

theorem cert3923 : Nat.Prime 3923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 53] }])

theorem cert2969 : Nat.Prime 2969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 53] }])

theorem cert16424509 : Nat.Prime 16424509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 461, 2969] }]) [cert2969]

theorem cert3999999999999872779 : Nat.Prime 3999999999999872779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 13, 67, 1697, 3923, 16424509] }]) [cert1697, cert3923, cert16424509]

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert3037 : Nat.Prime 3037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23] }])

theorem cert22189 : Nat.Prime 22189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert17909 : Nat.Prime 17909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 37] }])

theorem cert358181 : Nat.Prime 358181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17909] }]) [cert17909]

theorem cert3999999999999872761 : Nat.Prime 3999999999999872761 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 1381, 3037, 22189, 358181] }]) [cert1381, cert3037, cert22189, cert358181]

theorem cert11071 : Nat.Prime 11071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert2333 : Nat.Prime 2333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53] }])

theorem cert13999 : Nat.Prime 13999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2333] }]) [cert2333]

theorem cert1523 : Nat.Prime 1523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 761] }])

theorem cert716924837 : Nat.Prime 716924837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 859, 1523] }]) [cert1523]

theorem cert222222222222215147 : Nat.Prime 222222222222215147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11071, 13999, 716924837] }]) [cert11071, cert13999, cert716924837]

theorem cert3999999999999872647 : Nat.Prime 3999999999999872647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 222222222222215147] }]) [cert222222222222215147]

theorem cert657607 : Nat.Prime 657607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 127, 863] }])

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert2027 : Nat.Prime 2027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1013] }]) [cert1013]

theorem cert1289792263 : Nat.Prime 1289792263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 31, 311, 2027] }]) [cert2027]

theorem cert1013776718719 : Nat.Prime 1013776718719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 131, 1289792263] }]) [cert1289792263]

theorem cert3999999999999872599 : Nat.Prime 3999999999999872599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 657607, 1013776718719] }]) [cert657607, cert1013776718719]

theorem cert8863 : Nat.Prime 8863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 211] }])

theorem cert2887 : Nat.Prime 2887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 37] }])

theorem cert70286903 : Nat.Prime 70286903 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 37, 47, 2887] }]) [cert2887]

theorem cert309543520813 : Nat.Prime 309543520813 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 367, 70286903] }]) [cert70286903]

theorem cert3999999999999872503 : Nat.Prime 3999999999999872503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 8863, 309543520813] }]) [cert8863, cert309543520813]

theorem cert2833 : Nat.Prime 2833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59] }])

theorem cert522937339 : Nat.Prime 522937339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 23, 29, 1697] }]) [cert1697]

theorem cert15688120171 : Nat.Prime 15688120171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 522937339] }]) [cert522937339]

theorem cert1599999999999949 : Nat.Prime 1599999999999949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2833, 15688120171] }]) [cert2833, cert15688120171]

theorem cert3999999999999872501 : Nat.Prime 3999999999999872501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1599999999999949] }]) [cert1599999999999949]

theorem cert4421 : Nat.Prime 4421 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 17] }])

theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])

theorem cert8162347 : Nat.Prime 8162347 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 43, 1861] }]) [cert1861]

theorem cert48974083 : Nat.Prime 48974083 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 8162347] }]) [cert8162347]

theorem cert46511627906975261 : Nat.Prime 46511627906975261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 467, 4421, 48974083] }]) [cert4421, cert48974083]

theorem cert3999999999999872447 : Nat.Prime 3999999999999872447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 46511627906975261] }]) [cert46511627906975261]

theorem cert3833 : Nat.Prime 3833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 479] }])

theorem cert53455019 : Nat.Prime 53455019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 367, 3833] }]) [cert3833]

theorem cert4676829317 : Nat.Prime 4676829317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 89, 181, 401] }])

theorem cert3999999999999872369 : Nat.Prime 3999999999999872369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53455019, 4676829317] }]) [cert53455019, cert4676829317]

theorem cert4937 : Nat.Prime 4937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 617] }])

theorem cert31151 : Nat.Prime 31151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 89] }])

theorem cert62303 : Nat.Prime 62303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31151] }]) [cert31151]

theorem cert28161579031 : Nat.Prime 28161579031 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 13, 19, 61, 62303] }]) [cert62303]

theorem cert3999999999999872191 : Nat.Prime 3999999999999872191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 137, 4937, 28161579031] }]) [cert4937, cert28161579031]

theorem cert10141 : Nat.Prime 10141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert923505463 : Nat.Prime 923505463 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 227, 761] }])

theorem cert3999999999999872131 : Nat.Prime 3999999999999872131 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 23, 619, 10141, 923505463] }]) [cert10141, cert923505463]

theorem cert4957 : Nat.Prime 4957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 59] }])

theorem cert170851 : Nat.Prime 170851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 67] }])

theorem cert50814504421 : Nat.Prime 50814504421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 4957, 170851] }]) [cert4957, cert170851]

theorem cert3999999999999872123 : Nat.Prime 3999999999999872123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 773, 863, 50814504421] }]) [cert50814504421]

theorem cert2129 : Nat.Prime 2129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19] }])

theorem cert4259 : Nat.Prime 4259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2129] }]) [cert2129]

theorem cert2161 : Nat.Prime 2161 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5] }])

theorem cert1361431 : Nat.Prime 1361431 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 2161] }]) [cert2161]

theorem cert469593801361807 : Nat.Prime 469593801361807 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 59, 283, 313, 1361431] }]) [cert1361431]

theorem cert3999999999999872027 : Nat.Prime 3999999999999872027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4259, 469593801361807] }]) [cert4259, cert469593801361807]

theorem cert205846027171669 : Nat.Prime 205846027171669 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 379, 42982697] }]) [cert42982697]

theorem cert3999999999999872009 : Nat.Prime 3999999999999872009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 347, 205846027171669] }]) [cert205846027171669]

theorem cert271410653 : Nat.Prime 271410653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 41, 149, 383] }])

theorem cert4729 : Nat.Prime 4729 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 197] }])

theorem cert669900683 : Nat.Prime 669900683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47, 137, 4729] }]) [cert4729]

theorem cert3999999999999871979 : Nat.Prime 3999999999999871979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 271410653, 669900683] }]) [cert271410653, cert669900683]

theorem cert3761 : Nat.Prime 3761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47] }])

theorem cert30089 : Nat.Prime 30089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3761] }]) [cert3761]

theorem cert78779 : Nat.Prime 78779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 331] }])

theorem cert4726741 : Nat.Prime 4726741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 78779] }]) [cert78779]

theorem cert3999999999999871937 : Nat.Prime 3999999999999871937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 101, 229, 30089, 4726741] }]) [cert30089, cert4726741]

theorem cert18973 : Nat.Prime 18973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 31] }])

theorem cert986597 : Nat.Prime 986597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 18973] }]) [cert18973]

theorem cert23678329 : Nat.Prime 23678329 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 986597] }]) [cert986597]

theorem cert1054296257248253 : Nat.Prime 1054296257248253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29, 67, 337, 23678329] }]) [cert23678329]

theorem cert3999999999999871883 : Nat.Prime 3999999999999871883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 271, 1054296257248253] }]) [cert1054296257248253]

theorem cert3709 : Nat.Prime 3709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])

theorem cert7744393 : Nat.Prime 7744393 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 3709] }]) [cert3709]

theorem cert12731782093 : Nat.Prime 12731782093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137, 7744393] }]) [cert7744393]

theorem cert4710759374411 : Nat.Prime 4710759374411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37, 12731782093] }]) [cert12731782093]

theorem cert1130582249858641 : Nat.Prime 1130582249858641 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 4710759374411] }]) [cert4710759374411]

theorem cert3999999999999871859 : Nat.Prime 3999999999999871859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 61, 1130582249858641] }]) [cert1130582249858641]

theorem cert18457 : Nat.Prime 18457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 769] }])

theorem cert184571 : Nat.Prime 184571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 18457] }]) [cert18457]

theorem cert9701833 : Nat.Prime 9701833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 17, 43, 79] }])

theorem cert3415045217 : Nat.Prime 3415045217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 9701833] }]) [cert9701833]

theorem cert3999999999999871823 : Nat.Prime 3999999999999871823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 167, 184571, 3415045217] }]) [cert184571, cert3415045217]

theorem cert3329 : Nat.Prime 3329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13] }])

theorem cert26633 : Nat.Prime 26633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3329] }]) [cert3329]

theorem cert53267 : Nat.Prime 53267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 26633] }]) [cert26633]

theorem cert1598011 : Nat.Prime 1598011 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 53267] }]) [cert53267]

theorem cert8093 : Nat.Prime 8093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert9481483639 : Nat.Prime 9481483639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 61, 97, 8093] }]) [cert8093]

theorem cert208592640059 : Nat.Prime 208592640059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 9481483639] }]) [cert9481483639]

theorem cert3999999999999871789 : Nat.Prime 3999999999999871789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1598011, 208592640059] }]) [cert1598011, cert208592640059]

theorem cert2083 : Nat.Prime 2083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 347] }])

theorem cert19301 : Nat.Prime 19301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])

theorem cert3877 : Nat.Prime 3877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 19] }])

theorem cert4831 : Nat.Prime 4831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] }])

theorem cert74919149 : Nat.Prime 74919149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3877, 4831] }]) [cert3877, cert4831]

theorem cert5784057979397 : Nat.Prime 5784057979397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19301, 74919149] }]) [cert19301, cert74919149]

theorem cert3999999999999871733 : Nat.Prime 3999999999999871733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83, 2083, 5784057979397] }]) [cert2083, cert5784057979397]

theorem cert406561 : Nat.Prime 406561 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])

theorem cert3467 : Nat.Prime 3467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1733] }]) [cert1733]

theorem cert27737 : Nat.Prime 27737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3467] }]) [cert3467]

theorem cert1639770333767 : Nat.Prime 1639770333767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 197, 227, 661, 27737] }]) [cert27737]

theorem cert3999999999999871723 : Nat.Prime 3999999999999871723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 406561, 1639770333767] }]) [cert406561, cert1639770333767]

theorem cert16573 : Nat.Prime 16573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1381] }]) [cert1381]

theorem cert1283509 : Nat.Prime 1283509 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 101, 353] }])

theorem cert123800680903741 : Nat.Prime 123800680903741 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 97, 16573, 1283509] }]) [cert16573, cert1283509]

theorem cert3999999999999871711 : Nat.Prime 3999999999999871711 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 359, 123800680903741] }]) [cert123800680903741]

theorem cert20899 : Nat.Prime 20899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert376183 : Nat.Prime 376183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 20899] }]) [cert20899]

theorem cert1847 : Nat.Prime 1847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 71] }])

theorem cert33247 : Nat.Prime 33247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1847] }]) [cert1847]

theorem cert1068226111 : Nat.Prime 1068226111 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 17, 33247] }]) [cert33247]

theorem cert3999999999999871603 : Nat.Prime 3999999999999871603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 79, 376183, 1068226111] }]) [cert376183, cert1068226111]

theorem cert4027 : Nat.Prime 4027 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 61] }])

theorem cert499349 : Nat.Prime 499349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 4027] }]) [cert4027]

theorem cert1084598698481527 : Nat.Prime 1084598698481527 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 43, 127, 151, 439, 499349] }]) [cert499349]

theorem cert3999999999999871577 : Nat.Prime 3999999999999871577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 461, 1084598698481527] }]) [cert1084598698481527]

theorem cert16651 : Nat.Prime 16651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert1427 : Nat.Prime 1427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31] }])

theorem cert642151 : Nat.Prime 642151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1427] }]) [cert1427]

theorem cert5039 : Nat.Prime 5039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 229] }])

theorem cert2338097 : Nat.Prime 2338097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 5039] }]) [cert5039]

theorem cert499999999999983941 : Nat.Prime 499999999999983941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 16651, 642151, 2338097] }]) [cert16651, cert642151, cert2338097]

theorem cert3999999999999871529 : Nat.Prime 3999999999999871529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999999983941] }]) [cert499999999999983941]

theorem cert37003 : Nat.Prime 37003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 881] }])

theorem cert697013 : Nat.Prime 697013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 271, 643] }])

theorem cert3999999999999871459 : Nat.Prime 3999999999999871459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 337, 691, 37003, 697013] }]) [cert37003, cert697013]

theorem cert1571137 : Nat.Prime 1571137 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 167] }])

theorem cert7451 : Nat.Prime 7451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 149] }])

theorem cert268237 : Nat.Prime 268237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7451] }]) [cert7451]

theorem cert1609423 : Nat.Prime 1609423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 268237] }]) [cert268237]

theorem cert55629728526923 : Nat.Prime 55629728526923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1571137, 1609423] }]) [cert1571137, cert1609423]

theorem cert249999999999991963 : Nat.Prime 249999999999991963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 107, 55629728526923] }]) [cert55629728526923]

theorem cert3999999999999871409 : Nat.Prime 3999999999999871409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 249999999999991963] }]) [cert249999999999991963]

theorem cert6089 : Nat.Prime 6089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 761] }])

theorem cert33721 : Nat.Prime 33721 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 281] }])

theorem cert4106543381 : Nat.Prime 4106543381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 6089, 33721] }]) [cert6089, cert33721]

theorem cert763817068867 : Nat.Prime 763817068867 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31, 4106543381] }]) [cert4106543381]

theorem cert3055268275469 : Nat.Prime 3055268275469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 763817068867] }]) [cert763817068867]

theorem cert3999999999999871367 : Nat.Prime 3999999999999871367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 131, 263, 3055268275469] }]) [cert3055268275469]

theorem cert1777 : Nat.Prime 1777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37] }])

theorem cert5101 : Nat.Prime 5101 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert726521 : Nat.Prime 726521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 41, 443] }])

theorem cert967725973 : Nat.Prime 967725973 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 37, 726521] }]) [cert726521]

theorem cert3999999999999871177 : Nat.Prime 3999999999999871177 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 1777, 5101, 967725973] }]) [cert1777, cert5101, cert967725973]

theorem cert28621 : Nat.Prime 28621 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 53] }])

theorem cert5477 : Nat.Prime 5477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37] }])

theorem cert76679 : Nat.Prime 76679 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 5477] }]) [cert5477]

theorem cert5674247 : Nat.Prime 5674247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 76679] }]) [cert76679]

theorem cert13641820364509 : Nat.Prime 13641820364509 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 28621, 5674247] }]) [cert28621, cert5674247]

theorem cert58823529411762809 : Nat.Prime 58823529411762809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 13641820364509] }]) [cert13641820364509]

theorem cert3999999999999871013 : Nat.Prime 3999999999999871013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 58823529411762809] }]) [cert58823529411762809]

theorem cert8929 : Nat.Prime 8929 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 31] }])

theorem cert22721 : Nat.Prime 22721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 71] }])

theorem cert136327 : Nat.Prime 136327 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 22721] }]) [cert22721]

theorem cert1000094873 : Nat.Prime 1000094873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 131, 136327] }]) [cert136327]

theorem cert3999999999999870913 : Nat.Prime 3999999999999870913 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 2333, 8929, 1000094873] }]) [cert2333, cert8929, cert1000094873]

theorem cert89083 : Nat.Prime 89083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 101] }])

theorem cert2399 : Nat.Prime 2399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 109] }])

theorem cert705307 : Nat.Prime 705307 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 2399] }]) [cert2399]

theorem cert16927369 : Nat.Prime 16927369 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 705307] }]) [cert705307]

theorem cert406256857 : Nat.Prime 406256857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 16927369] }]) [cert16927369]

theorem cert3999999999999870907 : Nat.Prime 3999999999999870907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 109, 89083, 406256857] }]) [cert89083, cert406256857]

theorem cert301997 : Nat.Prime 301997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 733] }])

theorem cert1820431 : Nat.Prime 1820431 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 113, 179] }])

theorem cert509429411041 : Nat.Prime 509429411041 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 11, 53, 1820431] }]) [cert1820431]

theorem cert3999999999999870803 : Nat.Prime 3999999999999870803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 301997, 509429411041] }]) [cert301997, cert509429411041]

theorem cert1399 : Nat.Prime 1399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 233] }])

theorem cert40087 : Nat.Prime 40087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 131] }])

theorem cert400871 : Nat.Prime 400871 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 40087] }]) [cert40087]

theorem cert2081 : Nat.Prime 2081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])

theorem cert16649 : Nat.Prime 16649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2081] }]) [cert2081]

theorem cert19812311 : Nat.Prime 19812311 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7, 17, 16649] }]) [cert16649]

theorem cert47653085537287 : Nat.Prime 47653085537287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 400871, 19812311] }]) [cert400871, cert19812311]

theorem cert3999999999999870781 : Nat.Prime 3999999999999870781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1399, 47653085537287] }]) [cert1399, cert47653085537287]

theorem cert44129 : Nat.Prime 44129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 197] }])

theorem cert88259 : Nat.Prime 88259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 44129] }]) [cert44129]

theorem cert1141705891 : Nat.Prime 1141705891 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 17, 61, 941] }])

theorem cert22660578524569 : Nat.Prime 22660578524569 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 827, 1141705891] }]) [cert1141705891]

theorem cert3999999999999870743 : Nat.Prime 3999999999999870743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 88259, 22660578524569] }]) [cert88259, cert22660578524569]

theorem cert108877 : Nat.Prime 108877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 211] }])

end Rolled17Anchors
