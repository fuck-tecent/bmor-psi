import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row13.Cert1
namespace Rolled13Anchors
theorem cert2381 : Nat.Prime 2381 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 17] }])

theorem cert5447311 : Nat.Prime 5447311 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 17, 971] }])

theorem cert778202849461 : Nat.Prime 778202849461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 2381, 5447311] }]) [cert2381, cert5447311]

theorem cert3999999999966314129 : Nat.Prime 3999999999966314129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 43, 241, 778202849461] }]) [cert778202849461]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert2099 : Nat.Prime 2099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1049] }]) [cert1049]

theorem cert25189 : Nat.Prime 25189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2099] }]) [cert2099]

theorem cert225349 : Nat.Prime 225349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89, 211] }])

theorem cert29361767 : Nat.Prime 29361767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 71, 109, 271] }])

theorem cert3999999999966314089 : Nat.Prime 3999999999966314089 := by
  primality (cert := .witnesses [.lucas { root := 47, primeFactors := [2, 3, 25189, 225349, 29361767] }]) [cert25189, cert225349, cert29361767]

theorem cert1663 : Nat.Prime 1663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 277] }])

theorem cert25865507 : Nat.Prime 25865507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 41, 73, 149] }])

theorem cert1548516173077 : Nat.Prime 1548516173077 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1663, 25865507] }]) [cert1663, cert25865507]

theorem cert3999999999966314087 : Nat.Prime 3999999999966314087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 67, 521, 1548516173077] }]) [cert1548516173077]

theorem cert2383 : Nat.Prime 2383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 397] }])

theorem cert3697 : Nat.Prime 3697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11] }])

theorem cert680249 : Nat.Prime 680249 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 3697] }]) [cert3697]

theorem cert10050251256196769 : Nat.Prime 10050251256196769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 313, 619, 2383, 680249] }]) [cert2383, cert680249]

theorem cert3999999999966314063 : Nat.Prime 3999999999966314063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 199, 10050251256196769] }]) [cert10050251256196769]

theorem cert2243 : Nat.Prime 2243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 59] }])

theorem cert6947 : Nat.Prime 6947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 151] }])

theorem cert9753209 : Nat.Prime 9753209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 653, 1867] }]) [cert1867]

theorem cert136544927 : Nat.Prime 136544927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 9753209] }]) [cert9753209]

theorem cert3999999999966313961 : Nat.Prime 3999999999966313961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47, 2243, 6947, 136544927] }]) [cert2243, cert6947, cert136544927]

theorem cert1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])

theorem cert124909 : Nat.Prime 124909 := by
  primality (cert := .witnesses [.lucas { root := 18, primeFactors := [2, 3, 7, 1487] }]) [cert1487]

theorem cert1249091 : Nat.Prime 1249091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 124909] }]) [cert124909]

theorem cert490241 : Nat.Prime 490241 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 383] }])

theorem cert667708243 : Nat.Prime 667708243 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 227, 490241] }]) [cert490241]

theorem cert3999999999966313949 : Nat.Prime 3999999999966313949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 109, 1249091, 667708243] }]) [cert1249091, cert667708243]

theorem cert2833 : Nat.Prime 2833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59] }])

theorem cert45329 : Nat.Prime 45329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2833] }]) [cert2833]

theorem cert4093 : Nat.Prime 4093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31] }])

theorem cert87881 : Nat.Prime 87881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])

theorem cert387033899909 : Nat.Prime 387033899909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 269, 4093, 87881] }]) [cert4093, cert87881]

theorem cert3999999999966313909 : Nat.Prime 3999999999966313909 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19, 45329, 387033899909] }]) [cert45329, cert387033899909]

theorem cert324689 : Nat.Prime 324689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 223] }])

theorem cert23377609 : Nat.Prime 23377609 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 324689] }]) [cert324689]

theorem cert2758557863 : Nat.Prime 2758557863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 23377609] }]) [cert23377609]

theorem cert2769592094453 : Nat.Prime 2769592094453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 251, 2758557863] }]) [cert2758557863]

theorem cert2066115702461939 : Nat.Prime 2066115702461939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373, 2769592094453] }]) [cert2769592094453]

theorem cert1999999999983156953 : Nat.Prime 1999999999983156953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 2066115702461939] }]) [cert2066115702461939]

theorem cert3999999999966313907 : Nat.Prime 3999999999966313907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999983156953] }]) [cert1999999999983156953]

theorem cert2003 : Nat.Prime 2003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13] }])

theorem cert917039 : Nat.Prime 917039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 29, 97, 163] }])

theorem cert3999999999966313877 : Nat.Prime 3999999999966313877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 151, 269, 1031, 2003, 917039] }]) [cert1031, cert2003, cert917039]

theorem cert8677 : Nat.Prime 8677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 241] }])

theorem cert12269321 : Nat.Prime 12269321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 29, 1511] }]) [cert1511]

theorem cert147231853 : Nat.Prime 147231853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 12269321] }]) [cert12269321]

theorem cert5238509329741 : Nat.Prime 5238509329741 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 593, 147231853] }]) [cert147231853]

theorem cert3999999999966313817 : Nat.Prime 3999999999966313817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 8677, 5238509329741] }]) [cert8677, cert5238509329741]

theorem cert6911 : Nat.Prime 6911 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 691] }])

theorem cert207331 : Nat.Prime 207331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 6911] }]) [cert6911]

theorem cert4969 : Nat.Prime 4969 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23] }])

theorem cert1831 : Nat.Prime 1831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])

theorem cert40283 : Nat.Prime 40283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1831] }]) [cert1831]

theorem cert301450337863 : Nat.Prime 301450337863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 251, 4969, 40283] }]) [cert4969, cert40283]

theorem cert3999999999966313793 : Nat.Prime 3999999999966313793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 207331, 301450337863] }]) [cert207331, cert301450337863]

theorem cert38459 : Nat.Prime 38459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41, 67] }])

theorem cert9539 : Nat.Prime 9539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 251] }])

theorem cert42961 : Nat.Prime 42961 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 179] }])

theorem cert54913867187 : Nat.Prime 54913867187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 9539, 42961] }]) [cert9539, cert42961]

theorem cert3999999999966313703 : Nat.Prime 3999999999966313703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 947, 38459, 54913867187] }]) [cert38459, cert54913867187]

theorem cert3769 : Nat.Prime 3769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 157] }])

theorem cert37691 : Nat.Prime 37691 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 3769] }]) [cert3769]

theorem cert452293 : Nat.Prime 452293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37691] }]) [cert37691]

theorem cert1809173 : Nat.Prime 1809173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 452293] }]) [cert452293]

theorem cert3618347 : Nat.Prime 3618347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1809173] }]) [cert1809173]

theorem cert9241 : Nat.Prime 9241 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert9592159 : Nat.Prime 9592159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173, 9241] }]) [cert9241]

theorem cert38368637 : Nat.Prime 38368637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9592159] }]) [cert9592159]

theorem cert3760126427 : Nat.Prime 3760126427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 38368637] }]) [cert38368637]

theorem cert3999999999966313687 : Nat.Prime 3999999999966313687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 3618347, 3760126427] }]) [cert3618347, cert3760126427]

theorem cert948593 : Nat.Prime 948593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101, 587] }])

theorem cert48733 : Nat.Prime 48733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 131] }])

theorem cert230702023 : Nat.Prime 230702023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 263, 48733] }]) [cert48733]

theorem cert3999999999966313643 : Nat.Prime 3999999999966313643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 19, 37, 948593, 230702023] }]) [cert948593, cert230702023]

theorem cert1344086021494057 : Nat.Prime 1344086021494057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 227, 246711824797] }]) [cert246711824797]

theorem cert3999999999966313633 : Nat.Prime 3999999999966313633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 1344086021494057] }]) [cert1344086021494057]

theorem cert52859 : Nat.Prime 52859 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 13, 19, 107] }])

theorem cert284910011 : Nat.Prime 284910011 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 11, 52859] }]) [cert52859]

theorem cert2279280089 : Nat.Prime 2279280089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 284910011] }]) [cert284910011]

theorem cert691323885234413 : Nat.Prime 691323885234413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 191, 397, 2279280089] }]) [cert2279280089]

theorem cert3999999999966313619 : Nat.Prime 3999999999966313619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 263, 691323885234413] }]) [cert691323885234413]

theorem cert2131 : Nat.Prime 2131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert4999 : Nat.Prime 4999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17] }])

theorem cert209959 : Nat.Prime 209959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 4999] }]) [cert4999]

theorem cert8053607323 : Nat.Prime 8053607323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2131, 209959] }]) [cert2131, cert209959]

theorem cert3999999999966313613 : Nat.Prime 3999999999966313613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43, 223, 563, 8053607323] }]) [cert8053607323]

theorem cert1759 : Nat.Prime 1759 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 293] }])

theorem cert31663 : Nat.Prime 31663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1759] }]) [cert1759]

theorem cert126653 : Nat.Prime 126653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31663] }]) [cert31663]

theorem cert3833 : Nat.Prime 3833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 479] }])

theorem cert122142379 : Nat.Prime 122142379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 113, 3833] }]) [cert3833]

theorem cert3999999999966313591 : Nat.Prime 3999999999966313591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 17, 126653, 122142379] }]) [cert126653, cert122142379]

theorem cert1783 : Nat.Prime 1783 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert145307 : Nat.Prime 145307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 97, 107] }])

theorem cert80627 : Nat.Prime 80627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 443] }])

theorem cert14190353 : Nat.Prime 14190353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 80627] }]) [cert80627]

theorem cert28380707 : Nat.Prime 28380707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 14190353] }]) [cert14190353]

theorem cert227045657 : Nat.Prime 227045657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 28380707] }]) [cert28380707]

theorem cert1999999999983156779 : Nat.Prime 1999999999983156779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1783, 145307, 227045657] }]) [cert1783, cert145307, cert227045657]

theorem cert3999999999966313559 : Nat.Prime 3999999999966313559 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 1999999999983156779] }]) [cert1999999999983156779]

theorem cert36583 : Nat.Prime 36583 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 13, 67] }])

theorem cert39047 : Nat.Prime 39047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 2789] }]) [cert2789]

theorem cert209347 : Nat.Prime 209347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 37, 41] }])

theorem cert16348744619 : Nat.Prime 16348744619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 39047, 209347] }]) [cert39047, cert209347]

theorem cert26315789473462589 : Nat.Prime 26315789473462589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 36583, 16348744619] }]) [cert36583, cert16348744619]

theorem cert3999999999966313529 : Nat.Prime 3999999999966313529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 26315789473462589] }]) [cert26315789473462589]

theorem cert328043 : Nat.Prime 328043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 31, 37] }])

theorem cert19682581 : Nat.Prime 19682581 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 328043] }]) [cert328043]

theorem cert421955171479 : Nat.Prime 421955171479 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 397, 19682581] }]) [cert19682581]

theorem cert16878206859161 : Nat.Prime 16878206859161 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 421955171479] }]) [cert421955171479]

theorem cert135025654873289 : Nat.Prime 135025654873289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 16878206859161] }]) [cert16878206859161]

theorem cert3999999999966313337 : Nat.Prime 3999999999966313337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 23, 135025654873289] }]) [cert135025654873289]

theorem cert576703 : Nat.Prime 576703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 23, 199] }])

theorem cert1694005085389 : Nat.Prime 1694005085389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 17, 576703] }]) [cert576703]

theorem cert3999999999966313253 : Nat.Prime 3999999999966313253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 499, 1694005085389] }]) [cert1694005085389]

theorem cert1723 : Nat.Prime 1723 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 41] }])

theorem cert42943 : Nat.Prime 42943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 421] }])

theorem cert7466959 : Nat.Prime 7466959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53, 2609] }]) [cert2609]

theorem cert3999999999966313241 : Nat.Prime 3999999999966313241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 181, 1723, 42943, 7466959] }]) [cert1723, cert42943, cert7466959]

theorem cert17333 : Nat.Prime 17333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 619] }])

theorem cert4003 : Nat.Prime 4003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 29] }])

theorem cert24019 : Nat.Prime 24019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4003] }]) [cert4003]

theorem cert78830359 : Nat.Prime 78830359 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 547, 24019] }]) [cert24019]

theorem cert32792798701129 : Nat.Prime 32792798701129 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 17333, 78830359] }]) [cert17333, cert78830359]

theorem cert3999999999966313163 : Nat.Prime 3999999999966313163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 859, 32792798701129] }]) [cert32792798701129]

theorem cert2749 : Nat.Prime 2749 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 229] }])

theorem cert194528686171 : Nat.Prime 194528686171 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 13, 29, 743, 3307] }]) [cert3307]

theorem cert4279631095763 : Nat.Prime 4279631095763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 194528686171] }]) [cert194528686171]

theorem cert8559262191527 : Nat.Prime 8559262191527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4279631095763] }]) [cert4279631095763]

theorem cert3999999999966312911 : Nat.Prime 3999999999966312911 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17, 2749, 8559262191527] }]) [cert2749, cert8559262191527]

theorem cert1697 : Nat.Prime 1697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53] }])

theorem cert766939 : Nat.Prime 766939 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 73, 103] }])

theorem cert918792923 : Nat.Prime 918792923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 599, 766939] }]) [cert766939]

theorem cert14550004728629 : Nat.Prime 14550004728629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 107, 918792923] }]) [cert918792923]

theorem cert3999999999966312907 : Nat.Prime 3999999999966312907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1697, 14550004728629] }]) [cert1697, cert14550004728629]

theorem cert161531 : Nat.Prime 161531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 557] }])

theorem cert12713 : Nat.Prime 12713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 227] }])

theorem cert305113 : Nat.Prime 305113 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 12713] }]) [cert12713]

theorem cert20129 : Nat.Prime 20129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 37] }])

theorem cert644129 : Nat.Prime 644129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 20129] }]) [cert20129]

theorem cert3999999999966312763 : Nat.Prime 3999999999966312763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 161531, 305113, 644129] }]) [cert161531, cert305113, cert644129]

theorem cert1933 : Nat.Prime 1933 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 23] }])

theorem cert158507 : Nat.Prime 158507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 1933] }]) [cert1933]

theorem cert10169 : Nat.Prime 10169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 41] }])

theorem cert81353 : Nat.Prime 81353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 10169] }]) [cert10169]

theorem cert1627061 : Nat.Prime 1627061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 81353] }]) [cert81353]

theorem cert2293 : Nat.Prime 2293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 191] }])

theorem cert7754927 : Nat.Prime 7754927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 89, 2293] }]) [cert2293]

theorem cert3999999999966312659 : Nat.Prime 3999999999966312659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 158507, 1627061, 7754927] }]) [cert158507, cert1627061, cert7754927]

theorem cert12689 : Nat.Prime 12689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 61] }])

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert3005521 : Nat.Prime 3005521 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 1789] }]) [cert1789]

theorem cert84154589 : Nat.Prime 84154589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 3005521] }]) [cert3005521]

theorem cert168309179 : Nat.Prime 168309179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 84154589] }]) [cert84154589]

theorem cert1999999999983156233 : Nat.Prime 1999999999983156233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 61, 101, 12689, 168309179] }]) [cert12689, cert168309179]

theorem cert3999999999966312467 : Nat.Prime 3999999999966312467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999983156233] }]) [cert1999999999983156233]

theorem cert1999 : Nat.Prime 1999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37] }])

theorem cert19991 : Nat.Prime 19991 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1999] }]) [cert1999]

theorem cert16187 : Nat.Prime 16187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8093] }]) [cert8093]

theorem cert28650991 : Nat.Prime 28650991 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 59, 16187] }]) [cert16187]

theorem cert3037005047 : Nat.Prime 3037005047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 28650991] }]) [cert28650991]

theorem cert3999999999966311069 : Nat.Prime 3999999999966311069 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 181, 19991, 3037005047] }]) [cert19991, cert3037005047]

end Rolled13Anchors
