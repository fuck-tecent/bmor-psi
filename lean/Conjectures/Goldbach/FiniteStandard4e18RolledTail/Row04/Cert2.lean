import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row04.Cert1
namespace Rolled04Anchors
theorem cert65141 : Nat.Prime 65141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3257] }]) [cert3257]

theorem cert255222439 : Nat.Prime 255222439 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 653, 65141] }]) [cert65141]

theorem cert57726721697899 : Nat.Prime 57726721697899 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 23, 149, 255222439] }]) [cert255222439]

theorem cert3999999999890817509 : Nat.Prime 3999999999890817509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1019, 57726721697899] }]) [cert1019, cert57726721697899]

theorem cert36353 : Nat.Prime 36353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71] }])

theorem cert149159994301 : Nat.Prime 149159994301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 47, 97, 36353] }]) [cert36353]

theorem cert3999999999890817443 : Nat.Prime 3999999999890817443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 71, 73, 199, 149159994301] }]) [cert149159994301]

theorem cert19463 : Nat.Prime 19463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 263] }])

theorem cert598657 : Nat.Prime 598657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1559] }]) [cert1559]

theorem cert3999999999890817409 : Nat.Prime 3999999999890817409 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 19, 211, 223, 19463, 598657] }]) [cert19463, cert598657]

theorem cert973561 : Nat.Prime 973561 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 19, 61] }])

theorem cert8263 : Nat.Prime 8263 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17] }])

theorem cert684771336001 : Nat.Prime 684771336001 := by
  primality (cert := .witnesses [.lucas { root := 34, primeFactors := [2, 3, 5, 1151, 8263] }]) [cert1151, cert8263]

theorem cert3999999999890817367 : Nat.Prime 3999999999890817367 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 973561, 684771336001] }]) [cert973561, cert684771336001]

theorem cert288649 : Nat.Prime 288649 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 19, 211] }])

theorem cert733489 : Nat.Prime 733489 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 37, 59] }])

theorem cert293395601 : Nat.Prime 293395601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 733489] }]) [cert733489]

theorem cert1760373607 : Nat.Prime 1760373607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 293395601] }]) [cert293395601]

theorem cert2032520325147773 : Nat.Prime 2032520325147773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 288649, 1760373607] }]) [cert288649, cert1760373607]

theorem cert333333333324234773 : Nat.Prime 333333333324234773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 2032520325147773] }]) [cert2032520325147773]

theorem cert3999999999890817277 : Nat.Prime 3999999999890817277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 333333333324234773] }]) [cert333333333324234773]

theorem cert999999999972704317 : Nat.Prime 999999999972704317 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 41, 2032520325147773] }]) [cert2032520325147773]

theorem cert3999999999890817269 : Nat.Prime 3999999999890817269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999972704317] }]) [cert999999999972704317]

theorem cert1867 : Nat.Prime 1867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert29873 : Nat.Prime 29873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1867] }]) [cert1867]

theorem cert37223 : Nat.Prime 37223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 503] }])

theorem cert23524937 : Nat.Prime 23524937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 79, 37223] }]) [cert37223]

theorem cert757575757555079 : Nat.Prime 757575757555079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 11, 29873, 23524937] }]) [cert29873, cert23524937]

theorem cert3999999999890817121 : Nat.Prime 3999999999890817121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 757575757555079] }]) [cert757575757555079]

theorem cert240131 : Nat.Prime 240131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 37, 59] }])

theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])

theorem cert6317 : Nat.Prime 6317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1579] }]) [cert1579]

theorem cert1377107 : Nat.Prime 1377107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 6317] }]) [cert6317]

theorem cert3999999999890817089 : Nat.Prime 3999999999890817089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 331, 571, 240131, 1377107] }]) [cert240131, cert1377107]

theorem cert567979 : Nat.Prime 567979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181, 523] }])

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert72139 : Nat.Prime 72139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 1093] }]) [cert1093]

theorem cert16302115499 : Nat.Prime 16302115499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 1097, 72139] }]) [cert1097, cert72139]

theorem cert3999999999890817073 : Nat.Prime 3999999999890817073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 567979, 16302115499] }]) [cert567979, cert16302115499]

theorem cert5167 : Nat.Prime 5167 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 41] }])

theorem cert22469 : Nat.Prime 22469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 137] }])

theorem cert44939 : Nat.Prime 44939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 22469] }]) [cert22469]

theorem cert7100363 : Nat.Prime 7100363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 44939] }]) [cert44939]

theorem cert1320667519 : Nat.Prime 1320667519 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 7100363] }]) [cert7100363]

theorem cert7042253520934537 : Nat.Prime 7042253520934537 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 43, 5167, 1320667519] }]) [cert5167, cert1320667519]

theorem cert3999999999890817017 : Nat.Prime 3999999999890817017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 7042253520934537] }]) [cert7042253520934537]

theorem cert3999999999890816993 : Nat.Prime 3999999999890816993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 37, 107, 191, 23615280257] }]) [cert23615280257]

theorem cert12694207 : Nat.Prime 12694207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17, 23, 773] }])

theorem cert126942071 : Nat.Prime 126942071 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 12694207] }]) [cert12694207]

theorem cert561167227818577 : Nat.Prime 561167227818577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 379, 126942071] }]) [cert126942071]

theorem cert30303030302203159 : Nat.Prime 30303030302203159 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 561167227818577] }]) [cert561167227818577]

theorem cert3999999999890816989 : Nat.Prime 3999999999890816989 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 30303030302203159] }]) [cert30303030302203159]

theorem cert205111 : Nat.Prime 205111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 43, 53] }])

theorem cert56747549 : Nat.Prime 56747549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 29, 311] }])

theorem cert1083424205509 : Nat.Prime 1083424205509 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 37, 43, 56747549] }]) [cert56747549]

theorem cert3999999999890816983 : Nat.Prime 3999999999890816983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 205111, 1083424205509] }]) [cert205111, cert1083424205509]

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert3583 : Nat.Prime 3583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 199] }])

theorem cert127647959 : Nat.Prime 127647959 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 47, 379, 3583] }]) [cert3583]

theorem cert2146272782627 : Nat.Prime 2146272782627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1201, 127647959] }]) [cert1201, cert127647959]

theorem cert527983104526243 : Nat.Prime 527983104526243 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 2146272782627] }]) [cert2146272782627]

theorem cert3999999999890816969 : Nat.Prime 3999999999890816969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 947, 527983104526243] }]) [cert527983104526243]

theorem cert3259 : Nat.Prime 3259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert2423 : Nat.Prime 2423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 173] }])

theorem cert58153 : Nat.Prime 58153 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 2423] }]) [cert2423]

theorem cert348919 : Nat.Prime 348919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 58153] }]) [cert58153]

theorem cert113049757 : Nat.Prime 113049757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 348919] }]) [cert348919]

theorem cert666666666648469493 : Nat.Prime 666666666648469493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 29, 821, 3259, 113049757] }]) [cert3259, cert113049757]

theorem cert3999999999890816959 : Nat.Prime 3999999999890816959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666648469493] }]) [cert666666666648469493]

theorem cert86689 : Nat.Prime 86689 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 43] }])

theorem cert3049 : Nat.Prime 3049 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 127] }])

theorem cert144829 : Nat.Prime 144829 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert23070977862767 : Nat.Prime 23070977862767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 151, 173, 3049, 144829] }]) [cert3049, cert144829]

theorem cert3999999999890816927 : Nat.Prime 3999999999890816927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 86689, 23070977862767] }]) [cert86689, cert23070977862767]

theorem cert2207 : Nat.Prime 2207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1103] }]) [cert1103]

theorem cert4129 : Nat.Prime 4129 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 43] }])

theorem cert43457 : Nat.Prime 43457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 97] }])

theorem cert33374977 : Nat.Prime 33374977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43457] }]) [cert43457]

theorem cert1653663360397 : Nat.Prime 1653663360397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4129, 33374977] }]) [cert4129, cert33374977]

theorem cert6614653441589 : Nat.Prime 6614653441589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1653663360397] }]) [cert1653663360397]

theorem cert3999999999890816903 : Nat.Prime 3999999999890816903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 137, 2207, 6614653441589] }]) [cert2207, cert6614653441589]

theorem cert3571 : Nat.Prime 3571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17] }])

theorem cert65011 : Nat.Prime 65011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 197] }])

theorem cert297490337 : Nat.Prime 297490337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13, 65011] }]) [cert65011]

theorem cert1716738197378033 : Nat.Prime 1716738197378033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101, 3571, 297490337] }]) [cert3571, cert297490337]

theorem cert3999999999890816891 : Nat.Prime 3999999999890816891 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 233, 1716738197378033] }]) [cert1716738197378033]

theorem cert2113 : Nat.Prime 2113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])

theorem cert8235893 : Nat.Prime 8235893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 113, 137] }])

theorem cert14824607401 : Nat.Prime 14824607401 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 8235893] }]) [cert8235893]

theorem cert3999999999890816849 : Nat.Prime 3999999999890816849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 347, 2113, 14824607401] }]) [cert2113, cert14824607401]

theorem cert556343 : Nat.Prime 556343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 16363] }]) [cert16363]

theorem cert2237 : Nat.Prime 2237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43] }])

theorem cert1449577 : Nat.Prime 1449577 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2237] }]) [cert2237]

theorem cert417478177 : Nat.Prime 417478177 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 1449577] }]) [cert1449577]

theorem cert3999999999890816843 : Nat.Prime 3999999999890816843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 109, 556343, 417478177] }]) [cert556343, cert417478177]

theorem cert9337 : Nat.Prime 9337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 389] }])

theorem cert9539 : Nat.Prime 9539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 251] }])

theorem cert23002745239 : Nat.Prime 23002745239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 19, 641, 9539] }]) [cert9539]

theorem cert3999999999890816833 : Nat.Prime 3999999999890816833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 97, 9337, 23002745239] }]) [cert9337, cert23002745239]

theorem cert6133 : Nat.Prime 6133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 73] }])

theorem cert4721 : Nat.Prime 4721 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 59] }])

theorem cert793129 : Nat.Prime 793129 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 4721] }]) [cert4721]

theorem cert3514207 : Nat.Prime 3514207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 131, 263] }])

theorem cert3999999999890816767 : Nat.Prime 3999999999890816767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 6133, 793129, 3514207] }]) [cert6133, cert793129, cert3514207]

theorem cert156577 : Nat.Prime 156577 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 233] }])

theorem cert9081467 : Nat.Prime 9081467 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 29, 156577] }]) [cert156577]

theorem cert1325894183 : Nat.Prime 1325894183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 73, 9081467] }]) [cert9081467]

theorem cert1569858712673 : Nat.Prime 1569858712673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 1325894183] }]) [cert1325894183]

theorem cert313971742534601 : Nat.Prime 313971742534601 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1569858712673] }]) [cert1569858712673]

theorem cert3999999999890816741 : Nat.Prime 3999999999890816741 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 13, 313971742534601] }]) [cert313971742534601]

theorem cert1217 : Nat.Prime 1217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19] }])

theorem cert14621 : Nat.Prime 14621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 43] }])

theorem cert175453 : Nat.Prime 175453 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 14621] }]) [cert14621]

theorem cert1754531 : Nat.Prime 1754531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 175453] }]) [cert175453]

theorem cert23086118899 : Nat.Prime 23086118899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 43, 1754531] }]) [cert1754531]

theorem cert3999999999890816711 : Nat.Prime 3999999999890816711 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 23, 619, 1217, 23086118899] }]) [cert1217, cert23086118899]

theorem cert2543 : Nat.Prime 2543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 41] }])

theorem cert5519 : Nat.Prime 5519 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 31, 89] }])

theorem cert36287103562403 : Nat.Prime 36287103562403 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 103, 163, 2543, 5519] }]) [cert2543, cert5519]

theorem cert435445242748837 : Nat.Prime 435445242748837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 36287103562403] }]) [cert36287103562403]

theorem cert3999999999890816683 : Nat.Prime 3999999999890816683 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1531, 435445242748837] }]) [cert1531, cert435445242748837]

theorem cert1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])

theorem cert2339 : Nat.Prime 2339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 167] }])

theorem cert122741 : Nat.Prime 122741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 19] }])

theorem cert5891077037 : Nat.Prime 5891077037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 71, 122741] }]) [cert122741]

theorem cert666666666648469427 : Nat.Prime 666666666648469427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1423, 2339, 5891077037] }]) [cert1423, cert2339, cert5891077037]

theorem cert3999999999890816563 : Nat.Prime 3999999999890816563 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666648469427] }]) [cert666666666648469427]

theorem cert4329581 : Nat.Prime 4329581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 71, 3049] }]) [cert3049]

theorem cert813536929063 : Nat.Prime 813536929063 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 11, 13, 73, 4329581] }]) [cert4329581]

theorem cert3999999999890816527 : Nat.Prime 3999999999890816527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 23, 41, 79, 813536929063] }]) [cert813536929063]

theorem cert1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])

theorem cert8501 : Nat.Prime 8501 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17] }])

theorem cert918109 : Nat.Prime 918109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 8501] }]) [cert8501]

theorem cert64625692511 : Nat.Prime 64625692511 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7039, 918109] }]) [cert7039, cert918109]

theorem cert122271810230813 : Nat.Prime 122271810230813 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 43, 64625692511] }]) [cert64625692511]

theorem cert3999999999890816483 : Nat.Prime 3999999999890816483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1487, 122271810230813] }]) [cert1487, cert122271810230813]

theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])

theorem cert4517 : Nat.Prime 4517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1129] }]) [cert1129]

theorem cert8689 : Nat.Prime 8689 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 181] }])

theorem cert19532873 : Nat.Prime 19532873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 281, 8689] }]) [cert8689]

theorem cert3999999999890816461 : Nat.Prime 3999999999890816461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 11, 3271, 4517, 19532873] }]) [cert3271, cert4517, cert19532873]

theorem cert2767 : Nat.Prime 2767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 461] }])

theorem cert1153 : Nat.Prime 1153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert4690537 : Nat.Prime 4690537 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 67, 2917] }]) [cert2917]

theorem cert1784702423131 : Nat.Prime 1784702423131 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 1153, 4690537] }]) [cert1153, cert4690537]

theorem cert3999999999890816371 : Nat.Prime 3999999999890816371 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 2767, 1784702423131] }]) [cert2767, cert1784702423131]

theorem cert1873 : Nat.Prime 1873 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13] }])

theorem cert2887 : Nat.Prime 2887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 37] }])

theorem cert6680519 : Nat.Prime 6680519 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 13, 89, 2887] }]) [cert2887]

theorem cert1051059415309 : Nat.Prime 1051059415309 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 1873, 6680519] }]) [cert1873, cert6680519]

theorem cert3999999999890816357 : Nat.Prime 3999999999890816357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 47, 653, 1051059415309] }]) [cert1051059415309]

theorem cert10133 : Nat.Prime 10133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 149] }])

theorem cert202661 : Nat.Prime 202661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 10133] }]) [cert10133]

theorem cert102837491 : Nat.Prime 102837491 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 53, 523] }])

theorem cert3999999999890816329 : Nat.Prime 3999999999890816329 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 11, 727, 202661, 102837491] }]) [cert202661, cert102837491]

theorem cert154733 : Nat.Prime 154733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 383] }])

theorem cert928399 : Nat.Prime 928399 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 154733] }]) [cert154733]

theorem cert559253941 : Nat.Prime 559253941 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 41, 47, 691] }])

theorem cert3999999999890816137 : Nat.Prime 3999999999890816137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 107, 928399, 559253941] }]) [cert928399, cert559253941]

theorem cert235211 : Nat.Prime 235211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 547] }])

theorem cert2927 : Nat.Prime 2927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 19] }])

theorem cert12837823 : Nat.Prime 12837823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 43, 2927] }]) [cert2927]

theorem cert3999999999890816041 : Nat.Prime 3999999999890816041 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 19, 83, 235211, 12837823] }]) [cert235211, cert12837823]

theorem cert2087 : Nat.Prime 2087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 149] }])

theorem cert17159 : Nat.Prime 17159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 23, 373] }])

theorem cert34319 : Nat.Prime 34319 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 17159] }]) [cert17159]

theorem cert2427314233 : Nat.Prime 2427314233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 421, 34319] }]) [cert34319]

theorem cert3999999999890815769 : Nat.Prime 3999999999890815769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89, 1109, 2087, 2427314233] }]) [cert1109, cert2087, cert2427314233]

theorem cert4871 : Nat.Prime 4871 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 487] }])

theorem cert6037 : Nat.Prime 6037 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 503] }])

theorem cert411687179 : Nat.Prime 411687179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 4871, 6037] }]) [cert4871, cert6037]

theorem cert3999999999890815741 : Nat.Prime 3999999999890815741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 769, 4129, 411687179] }]) [cert4129, cert411687179]

end Rolled04Anchors
