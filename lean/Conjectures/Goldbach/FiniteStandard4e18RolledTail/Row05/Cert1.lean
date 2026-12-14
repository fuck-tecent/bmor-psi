import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row05.Cert0
namespace Rolled05Anchors
theorem cert3999999999899207929 : Nat.Prime 3999999999899207929 := by
  primality (cert := .witnesses [.lucas { root := 34, primeFactors := [2, 3, 13, 29, 1166021, 379141241] }]) [cert1166021, cert379141241]

theorem cert16981 : Nat.Prime 16981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 283] }])

theorem cert203773 : Nat.Prime 203773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 16981] }]) [cert16981]

theorem cert5022389 : Nat.Prime 5022389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 181, 991] }])

theorem cert3999999999899207893 : Nat.Prime 3999999999899207893 := by
  primality (cert := .witnesses [.lucas { root := 34, primeFactors := [2, 3, 7, 17, 23, 203773, 5022389] }]) [cert203773, cert5022389]

theorem cert1637 : Nat.Prime 1637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 409] }])

theorem cert3389 : Nat.Prime 3389 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11] }])

theorem cert66573517 : Nat.Prime 66573517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1637, 3389] }]) [cert1637, cert3389]

theorem cert167785234895101 : Nat.Prime 167785234895101 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 31, 271, 66573517] }]) [cert66573517]

theorem cert199999999994960393 : Nat.Prime 199999999994960393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149, 167785234895101] }]) [cert167785234895101]

theorem cert3999999999899207861 : Nat.Prime 3999999999899207861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199999999994960393] }]) [cert199999999994960393]

theorem cert3999999999899207809 : Nat.Prime 3999999999899207809 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 19, 31, 29063, 39749] }]) [cert29063, cert39749]

theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])

theorem cert1123 : Nat.Prime 1123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

theorem cert40429 : Nat.Prime 40429 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 1123] }]) [cert1123]

theorem cert6833 : Nat.Prime 6833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])

theorem cert245989 : Nat.Prime 245989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6833] }]) [cert6833]

theorem cert8363627 : Nat.Prime 8363627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 245989] }]) [cert245989]

theorem cert3999999999899207747 : Nat.Prime 3999999999899207747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 31, 1129, 40429, 8363627] }]) [cert1129, cert40429, cert8363627]

theorem cert111919 : Nat.Prime 111919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 811] }])

theorem cert1709 : Nat.Prime 1709 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])

theorem cert13903 : Nat.Prime 13903 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 331] }])

theorem cert1188011351 : Nat.Prime 1188011351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 1709, 13903] }]) [cert1709, cert13903]

theorem cert7128068107 : Nat.Prime 7128068107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1188011351] }]) [cert1188011351]

theorem cert3999999999899207663 : Nat.Prime 3999999999899207663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 109, 111919, 7128068107] }]) [cert111919, cert7128068107]

theorem cert1627 : Nat.Prime 1627 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 271] }])

theorem cert813083489 : Nat.Prime 813083489 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 23, 97, 1627] }]) [cert1627]

theorem cert48785009341 : Nat.Prime 48785009341 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 813083489] }]) [cert813083489]

theorem cert487850093411 : Nat.Prime 487850093411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 48785009341] }]) [cert48785009341]

theorem cert3999999999899207641 : Nat.Prime 3999999999899207641 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 43, 227, 487850093411] }]) [cert487850093411]

theorem cert14389 : Nat.Prime 14389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 109] }])

theorem cert2605905457 : Nat.Prime 2605905457 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 11, 14389] }]) [cert14389]

theorem cert151142516507 : Nat.Prime 151142516507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 2605905457] }]) [cert2605905457]

theorem cert3999999999899207617 : Nat.Prime 3999999999899207617 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 23, 461, 151142516507] }]) [cert151142516507]

theorem cert4271 : Nat.Prime 4271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61] }])

theorem cert8543 : Nat.Prime 8543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4271] }]) [cert4271]

theorem cert2731 : Nat.Prime 2731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] }])

theorem cert376891 : Nat.Prime 376891 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 739] }])

theorem cert37054415557 : Nat.Prime 37054415557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2731, 376891] }]) [cert2731, cert376891]

theorem cert5698005697862119 : Nat.Prime 5698005697862119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 8543, 37054415557] }]) [cert8543, cert37054415557]

theorem cert3999999999899207539 : Nat.Prime 3999999999899207539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 5698005697862119] }]) [cert5698005697862119]

theorem cert1997 : Nat.Prime 1997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 499] }])

theorem cert3846223 : Nat.Prime 3846223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 107, 1997] }]) [cert1997]

theorem cert1741 : Nat.Prime 1741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])

theorem cert103998130111 : Nat.Prime 103998130111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 53, 1741, 1789] }]) [cert1741, cert1789]

theorem cert3999999999899207531 : Nat.Prime 3999999999899207531 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 3846223, 103998130111] }]) [cert3846223, cert103998130111]

theorem cert60757 : Nat.Prime 60757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 83] }])

theorem cert4739047 : Nat.Prime 4739047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 60757] }]) [cert60757]

theorem cert39901 : Nat.Prime 39901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 19] }])

theorem cert478813 : Nat.Prime 478813 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 39901] }]) [cert39901]

theorem cert1082117381 : Nat.Prime 1082117381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 113, 478813] }]) [cert478813]

theorem cert399999999989920747 : Nat.Prime 399999999989920747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 4739047, 1082117381] }]) [cert4739047, cert1082117381]

theorem cert3999999999899207471 : Nat.Prime 3999999999899207471 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 399999999989920747] }]) [cert399999999989920747]

theorem cert28429 : Nat.Prime 28429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 103] }])

theorem cert5913233 : Nat.Prime 5913233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 28429] }]) [cert28429]

theorem cert8503657 : Nat.Prime 8503657 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 1033] }]) [cert1033]

theorem cert3999999999899207389 : Nat.Prime 3999999999899207389 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 947, 5913233, 8503657] }]) [cert5913233, cert8503657]

theorem cert8581 : Nat.Prime 8581 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 13] }])

theorem cert154459 : Nat.Prime 154459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 8581] }]) [cert8581]

theorem cert1523 : Nat.Prime 1523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 761] }])

theorem cert19447 : Nat.Prime 19447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 463] }])

theorem cert562974781249 : Nat.Prime 562974781249 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 1523, 19447] }]) [cert1523, cert19447]

theorem cert3999999999899207387 : Nat.Prime 3999999999899207387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 154459, 562974781249] }]) [cert154459, cert562974781249]

theorem cert2141 : Nat.Prime 2141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 107] }])

theorem cert131759 : Nat.Prime 131759 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 53, 113] }])

theorem cert336870870481 : Nat.Prime 336870870481 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 53, 67, 131759] }]) [cert131759]

theorem cert3999999999899207267 : Nat.Prime 3999999999899207267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 59, 2141, 336870870481] }]) [cert2141, cert336870870481]

theorem cert4943 : Nat.Prime 4943 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 353] }])

theorem cert9887 : Nat.Prime 9887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4943] }]) [cert4943]

theorem cert2269 : Nat.Prime 2269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7] }])

theorem cert707929 : Nat.Prime 707929 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 2269] }]) [cert2269]

theorem cert223977408737 : Nat.Prime 223977408737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 9887, 707929] }]) [cert9887, cert707929]

theorem cert297441998802737 : Nat.Prime 297441998802737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 83, 223977408737] }]) [cert223977408737]

theorem cert3999999999899207177 : Nat.Prime 3999999999899207177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 297441998802737] }]) [cert297441998802737]

theorem cert179710133 : Nat.Prime 179710133 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19, 23, 773] }])

theorem cert2515941863 : Nat.Prime 2515941863 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 179710133] }]) [cert179710133]

theorem cert2073136095113 : Nat.Prime 2073136095113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 103, 2515941863] }]) [cert2515941863]

theorem cert3999999999899207173 : Nat.Prime 3999999999899207173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 47, 311, 2073136095113] }]) [cert2073136095113]

theorem cert40993 : Nat.Prime 40993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 61] }])

theorem cert42013 : Nat.Prime 42013 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 389] }])

theorem cert252079 : Nat.Prime 252079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 42013] }]) [cert42013]

theorem cert576029 : Nat.Prime 576029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 43, 197] }])

theorem cert3999999999899207137 : Nat.Prime 3999999999899207137 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 40993, 252079, 576029] }]) [cert40993, cert252079, cert576029]

theorem cert159839 : Nat.Prime 159839 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 233] }])

theorem cert319679 : Nat.Prime 319679 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 159839] }]) [cert159839]

theorem cert407177 : Nat.Prime 407177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 661] }])

theorem cert15365003 : Nat.Prime 15365003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 167, 179, 257] }])

theorem cert3999999999899207099 : Nat.Prime 3999999999899207099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 319679, 407177, 15365003] }]) [cert319679, cert407177, cert15365003]

theorem cert159721 : Nat.Prime 159721 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 11] }])

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert8287 : Nat.Prime 8287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1381] }]) [cert1381]

theorem cert1147318577 : Nat.Prime 1147318577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 509, 8287] }]) [cert8287]

theorem cert3999999999899207077 : Nat.Prime 3999999999899207077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 107, 159721, 1147318577] }]) [cert159721, cert1147318577]

theorem cert2843 : Nat.Prime 2843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29] }])

theorem cert17148977 : Nat.Prime 17148977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 29, 2843] }]) [cert2843]

theorem cert38875010833 : Nat.Prime 38875010833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 167, 1571] }]) [cert1571]

theorem cert3999999999899207047 : Nat.Prime 3999999999899207047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17148977, 38875010833] }]) [cert17148977, cert38875010833]

theorem cert287783 : Nat.Prime 287783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 103, 127] }])

theorem cert79428109 : Nat.Prime 79428109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 287783] }]) [cert287783]

theorem cert1721 : Nat.Prime 1721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43] }])

theorem cert310864231 : Nat.Prime 310864231 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 223, 1721] }]) [cert1721]

theorem cert3999999999899206999 : Nat.Prime 3999999999899206999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79428109, 310864231] }]) [cert79428109, cert310864231]

theorem cert67751 : Nat.Prime 67751 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 271] }])

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert146221 : Nat.Prime 146221 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 2437] }]) [cert2437]

theorem cert2691803 : Nat.Prime 2691803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 103, 179] }])

theorem cert3999999999899206951 : Nat.Prime 3999999999899206951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 67751, 146221, 2691803] }]) [cert67751, cert146221, cert2691803]

theorem cert3067 : Nat.Prime 3067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 73] }])

theorem cert1208399 : Nat.Prime 1208399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 197, 3067] }]) [cert3067]

theorem cert2003 : Nat.Prime 2003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13] }])

theorem cert38241277 : Nat.Prime 38241277 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 43, 2003] }]) [cert2003]

theorem cert82754123429 : Nat.Prime 82754123429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 541, 38241277] }]) [cert38241277]

theorem cert3999999999899206841 : Nat.Prime 3999999999899206841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1208399, 82754123429] }]) [cert1208399, cert82754123429]

theorem cert2111 : Nat.Prime 2111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 211] }])

theorem cert1993 : Nat.Prime 1993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert32369 : Nat.Prime 32369 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 17] }])

theorem cert387068503 : Nat.Prime 387068503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1993, 32369] }]) [cert1993, cert32369]

theorem cert377500943742847 : Nat.Prime 377500943742847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 2111, 387068503] }]) [cert2111, cert387068503]

theorem cert3999999999899206813 : Nat.Prime 3999999999899206813 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 883, 377500943742847] }]) [cert377500943742847]

theorem cert528013 : Nat.Prime 528013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4889] }]) [cert4889]

theorem cert158403901 : Nat.Prime 158403901 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 528013] }]) [cert528013]

theorem cert20729684908267 : Nat.Prime 20729684908267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 1283, 158403901] }]) [cert1283, cert158403901]

theorem cert621890547248011 : Nat.Prime 621890547248011 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 20729684908267] }]) [cert20729684908267]

theorem cert999999999974801689 : Nat.Prime 999999999974801689 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67, 621890547248011] }]) [cert621890547248011]

theorem cert3999999999899206757 : Nat.Prime 3999999999899206757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999974801689] }]) [cert999999999974801689]

theorem cert1607 : Nat.Prime 1607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 73] }])

theorem cert8447 : Nat.Prime 8447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 103] }])

theorem cert78155529501743 : Nat.Prime 78155529501743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 109, 1607, 8447] }]) [cert1607, cert8447]

theorem cert3999999999899206741 : Nat.Prime 3999999999899206741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 853, 78155529501743] }]) [cert78155529501743]

theorem cert51749 : Nat.Prime 51749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 761] }])

theorem cert2483953 : Nat.Prime 2483953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 51749] }]) [cert51749]

theorem cert2484857 : Nat.Prime 2484857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 17, 151] }])

theorem cert259235255988283 : Nat.Prime 259235255988283 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 2483953, 2484857] }]) [cert2483953, cert2484857]

theorem cert3999999999899206691 : Nat.Prime 3999999999899206691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1543, 259235255988283] }]) [cert1543, cert259235255988283]

theorem cert2939 : Nat.Prime 2939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 113] }])

theorem cert5879 : Nat.Prime 5879 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2939] }]) [cert2939]

theorem cert82307 : Nat.Prime 82307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 5879] }]) [cert5879]

theorem cert95083 : Nat.Prime 95083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 23, 53] }])

theorem cert946513 : Nat.Prime 946513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 313] }])

theorem cert3999999999899206621 : Nat.Prime 3999999999899206621 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 82307, 95083, 946513] }]) [cert82307, cert95083, cert946513]

theorem cert31147 : Nat.Prime 31147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 179] }])

theorem cert1136565118333 : Nat.Prime 1136565118333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 89, 1627, 31147] }]) [cert1627, cert31147]

theorem cert4546260473333 : Nat.Prime 4546260473333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1136565118333] }]) [cert1136565118333]

theorem cert609198903426623 : Nat.Prime 609198903426623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 4546260473333] }]) [cert4546260473333]

theorem cert3999999999899206619 : Nat.Prime 3999999999899206619 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 67, 609198903426623] }]) [cert609198903426623]

theorem cert74821 : Nat.Prime 74821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 29, 43] }])

theorem cert1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])

theorem cert8539 : Nat.Prime 8539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1423] }]) [cert1423]

theorem cert2049361 : Nat.Prime 2049361 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 8539] }]) [cert8539]

theorem cert106566773 : Nat.Prime 106566773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 2049361] }]) [cert2049361]

theorem cert3999999999899206579 : Nat.Prime 3999999999899206579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 691, 74821, 106566773] }]) [cert74821, cert106566773]

theorem cert1653181 : Nat.Prime 1653181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 59, 467] }])

theorem cert3462079 : Nat.Prime 3462079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 101, 197] }])

theorem cert2747252747183521 : Nat.Prime 2747252747183521 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 1653181, 3462079] }]) [cert1653181, cert3462079]

theorem cert3999999999899206577 : Nat.Prime 3999999999899206577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 2747252747183521] }]) [cert2747252747183521]

theorem cert773153 : Nat.Prime 773153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 653] }])

theorem cert14034343 : Nat.Prime 14034343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 389, 859] }])

theorem cert224549489 : Nat.Prime 224549489 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 14034343] }]) [cert14034343]

theorem cert5389187737 : Nat.Prime 5389187737 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 224549489] }]) [cert224549489]

theorem cert32335126423 : Nat.Prime 32335126423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 5389187737] }]) [cert5389187737]

theorem cert517362022769 : Nat.Prime 517362022769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 32335126423] }]) [cert32335126423]

theorem cert3999999999899206571 : Nat.Prime 3999999999899206571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 773153, 517362022769] }]) [cert773153, cert517362022769]

theorem cert2791 : Nat.Prime 2791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 31] }])

theorem cert7603 : Nat.Prime 7603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 181] }])

theorem cert1231687 : Nat.Prime 1231687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7603] }]) [cert7603]

theorem cert206923417 : Nat.Prime 206923417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1231687] }]) [cert1231687]

theorem cert736919675736773 : Nat.Prime 736919675736773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 2791, 206923417] }]) [cert2791, cert206923417]

theorem cert1473839351473547 : Nat.Prime 1473839351473547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 736919675736773] }]) [cert736919675736773]

theorem cert3999999999899206559 : Nat.Prime 3999999999899206559 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 23, 59, 1473839351473547] }]) [cert1473839351473547]

theorem cert3361 : Nat.Prime 3361 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 7] }])

theorem cert43019 : Nat.Prime 43019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 157] }])

theorem cert1290571 : Nat.Prime 1290571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43019] }]) [cert43019]

theorem cert10195510901 : Nat.Prime 10195510901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 79, 1290571] }]) [cert1290571]

theorem cert3999999999899206531 : Nat.Prime 3999999999899206531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1297, 3361, 10195510901] }]) [cert1297, cert3361, cert10195510901]

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert3617 : Nat.Prime 3617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113] }])

theorem cert10243 : Nat.Prime 10243 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 569] }])

theorem cert1331591 : Nat.Prime 1331591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 10243] }]) [cert10243]

theorem cert10652729 : Nat.Prime 10652729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1331591] }]) [cert1331591]

theorem cert154123683173 : Nat.Prime 154123683173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3617, 10652729] }]) [cert3617, cert10652729]

theorem cert3999999999899206487 : Nat.Prime 3999999999899206487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 61, 199, 1069, 154123683173] }]) [cert1069, cert154123683173]

theorem cert5107 : Nat.Prime 5107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 37] }])

theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])

theorem cert39043 : Nat.Prime 39043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 241] }])

theorem cert101141360017 : Nat.Prime 101141360017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 1861, 39043] }]) [cert1861, cert39043]

theorem cert45454545453400073 : Nat.Prime 45454545453400073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 5107, 101141360017] }]) [cert5107, cert101141360017]

theorem cert90909090906800147 : Nat.Prime 90909090906800147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 45454545453400073] }]) [cert45454545453400073]

theorem cert3999999999899206469 : Nat.Prime 3999999999899206469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 90909090906800147] }]) [cert90909090906800147]

theorem cert3037 : Nat.Prime 3037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23] }])

theorem cert394811 : Nat.Prime 394811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 3037] }]) [cert3037]

theorem cert1108229 : Nat.Prime 1108229 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 89, 283] }])

theorem cert22164581 : Nat.Prime 22164581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1108229] }]) [cert1108229]

theorem cert11428571428283447 : Nat.Prime 11428571428283447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 653, 394811, 22164581] }]) [cert394811, cert22164581]

theorem cert3999999999899206451 : Nat.Prime 3999999999899206451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11428571428283447] }]) [cert11428571428283447]

theorem cert3571 : Nat.Prime 3571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17] }])

theorem cert44269 : Nat.Prime 44269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 31] }])

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert10211 : Nat.Prime 10211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 1021] }]) [cert1021]

theorem cert510551 : Nat.Prime 510551 := by
  primality (cert := .witnesses [.lucas { root := 41, primeFactors := [2, 5, 10211] }]) [cert10211]

theorem cert843430253 : Nat.Prime 843430253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 59, 510551] }]) [cert510551]

theorem cert3999999999899206411 : Nat.Prime 3999999999899206411 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 3571, 44269, 843430253] }]) [cert3571, cert44269, cert843430253]

theorem cert22349 : Nat.Prime 22349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 151] }])

theorem cert208877 : Nat.Prime 208877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 661] }])

theorem cert3999999999899206357 : Nat.Prime 3999999999899206357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 173, 10067, 22349, 208877] }]) [cert10067, cert22349, cert208877]

theorem cert3691 : Nat.Prime 3691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 41] }])

theorem cert1889 : Nat.Prime 1889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59] }])

theorem cert3779 : Nat.Prime 3779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1889] }]) [cert1889]

theorem cert7559 : Nat.Prime 7559 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3779] }]) [cert3779]

theorem cert1877 : Nat.Prime 1877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67] }])

theorem cert13469353 : Nat.Prime 13469353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 23, 1877] }]) [cert1877]

theorem cert3999999999899206309 : Nat.Prime 3999999999899206309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 887, 3691, 7559, 13469353] }]) [cert3691, cert7559, cert13469353]

theorem cert774071 : Nat.Prime 774071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 31, 227] }])

theorem cert1548143 : Nat.Prime 1548143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 774071] }]) [cert774071]

theorem cert418751 : Nat.Prime 418751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 67] }])

theorem cert32662579 : Nat.Prime 32662579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 418751] }]) [cert418751]

theorem cert10416666666404183 : Nat.Prime 10416666666404183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 103, 1548143, 32662579] }]) [cert1548143, cert32662579]

theorem cert3999999999899206273 : Nat.Prime 3999999999899206273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 10416666666404183] }]) [cert10416666666404183]

theorem cert1802923 : Nat.Prime 1802923 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 59, 463] }])

theorem cert5261 : Nat.Prime 5261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 263] }])

theorem cert24968707 : Nat.Prime 24968707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 113, 5261] }]) [cert5261]

theorem cert1448185007 : Nat.Prime 1448185007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 29, 24968707] }]) [cert24968707]

theorem cert3999999999899206253 : Nat.Prime 3999999999899206253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 383, 1802923, 1448185007] }]) [cert1802923, cert1448185007]

theorem cert1277 : Nat.Prime 1277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29] }])

theorem cert48527 : Nat.Prime 48527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 1277] }]) [cert1277]

theorem cert137606239 : Nat.Prime 137606239 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 7, 11, 101, 983] }])

theorem cert3999999999899206249 : Nat.Prime 3999999999899206249 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 11, 2269, 48527, 137606239] }]) [cert2269, cert48527, cert137606239]

theorem cert5237 : Nat.Prime 5237 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 17] }])

theorem cert1801529 : Nat.Prime 1801529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 5237] }]) [cert5237]

theorem cert25221407 : Nat.Prime 25221407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 1801529] }]) [cert1801529]

theorem cert605313769 : Nat.Prime 605313769 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 25221407] }]) [cert25221407]

theorem cert660814309 : Nat.Prime 660814309 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 11, 229, 347] }])

theorem cert3999999999899206211 : Nat.Prime 3999999999899206211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 605313769, 660814309] }]) [cert605313769, cert660814309]

theorem cert11093 : Nat.Prime 11093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 59] }])

theorem cert54557401 : Nat.Prime 54557401 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 79, 1151] }]) [cert1151]

theorem cert3868471953480857 : Nat.Prime 3868471953480857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 47, 11093, 54557401] }]) [cert11093, cert54557401]

theorem cert3999999999899206139 : Nat.Prime 3999999999899206139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47, 3868471953480857] }]) [cert3868471953480857]

theorem cert237073 : Nat.Prime 237073 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 11, 449] }])

theorem cert5689753 : Nat.Prime 5689753 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 237073] }]) [cert237073]

theorem cert1231 : Nat.Prime 1231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert22159 : Nat.Prime 22159 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1231] }]) [cert1231]

theorem cert81367849 : Nat.Prime 81367849 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 17, 22159] }]) [cert22159]

theorem cert3999999999899206081 : Nat.Prime 3999999999899206081 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 5689753, 81367849] }]) [cert5689753, cert81367849]

theorem cert976849 : Nat.Prime 976849 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 47, 433] }])

theorem cert227488815791 : Nat.Prime 227488815791 := by
  primality (cert := .witnesses [.lucas { root := 61, primeFactors := [2, 5, 47, 89, 881, 6173] }]) [cert6173]

theorem cert3999999999899206063 : Nat.Prime 3999999999899206063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 976849, 227488815791] }]) [cert976849, cert227488815791]

theorem cert6221 : Nat.Prime 6221 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 311] }])

theorem cert4993 : Nat.Prime 4993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13] }])

theorem cert8747737 : Nat.Prime 8747737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 73, 4993] }]) [cert4993]

theorem cert9325087643 : Nat.Prime 9325087643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 41, 8747737] }]) [cert8747737]

theorem cert3999999999899206057 : Nat.Prime 3999999999899206057 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 17, 6221, 9325087643] }]) [cert6221, cert9325087643]

theorem cert45833 : Nat.Prime 45833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 337] }])

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert290113 : Nat.Prime 290113 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 1511] }]) [cert1511]

theorem cert221066107 : Nat.Prime 221066107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 127, 290113] }]) [cert290113]

end Rolled05Anchors
