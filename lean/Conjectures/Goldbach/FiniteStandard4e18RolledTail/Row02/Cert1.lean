import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row02.Cert0
namespace Rolled02Anchors
theorem cert111427 : Nat.Prime 111427 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 379] }])

theorem cert1114271 : Nat.Prime 1114271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 111427] }]) [cert111427]

theorem cert4240612344289 : Nat.Prime 4240612344289 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 29, 1367, 1114271] }]) [cert1367, cert1114271]

theorem cert3999999999874042141 : Nat.Prime 3999999999874042141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79, 199, 4240612344289] }]) [cert4240612344289]

theorem cert65407 : Nat.Prime 65407 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 991] }])

theorem cert136987 : Nat.Prime 136987 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 79] }])

theorem cert3999999999874042081 : Nat.Prime 3999999999874042081 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 19, 37, 65407, 136987] }]) [cert65407, cert136987]

theorem cert2939 : Nat.Prime 2939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 113] }])

theorem cert5879 : Nat.Prime 5879 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2939] }]) [cert2939]

theorem cert648433 : Nat.Prime 648433 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 79] }])

theorem cert37657 : Nat.Prime 37657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 523] }])

theorem cert225943 : Nat.Prime 225943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37657] }]) [cert37657]

theorem cert1355659 : Nat.Prime 1355659 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 225943] }]) [cert225943]

theorem cert3999999999874042063 : Nat.Prime 3999999999874042063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 5879, 648433, 1355659] }]) [cert5879, cert648433, cert1355659]

theorem cert35323 : Nat.Prime 35323 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 29] }])

theorem cert293221 : Nat.Prime 293221 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 181] }])

theorem cert3546099290668477 : Nat.Prime 3546099290668477 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103, 277, 35323, 293221] }]) [cert35323, cert293221]

theorem cert3999999999874042057 : Nat.Prime 3999999999874042057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 3546099290668477] }]) [cert3546099290668477]

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert51647 : Nat.Prime 51647 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 17, 31] }])

theorem cert10845871 : Nat.Prime 10845871 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 51647] }]) [cert51647]

theorem cert184774575012659 : Nat.Prime 184774575012659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 239, 1229, 10845871] }]) [cert1229, cert10845871]

theorem cert3999999999874042033 : Nat.Prime 3999999999874042033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 41, 184774575012659] }]) [cert184774575012659]

theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])

theorem cert91433 : Nat.Prime 91433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1039] }]) [cert1039]

theorem cert10271 : Nat.Prime 10271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 79] }])

theorem cert205421 : Nat.Prime 205421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 10271] }]) [cert10271]

theorem cert75129033173 : Nat.Prime 75129033173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 91433, 205421] }]) [cert91433, cert205421]

theorem cert3999999999874041983 : Nat.Prime 3999999999874041983 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 7, 13, 23, 79, 75129033173] }]) [cert75129033173]

theorem cert8821 : Nat.Prime 8821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7] }])

theorem cert3583 : Nat.Prime 3583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 199] }])

theorem cert18313 : Nat.Prime 18313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 109] }])

theorem cert53148537991 : Nat.Prime 53148537991 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 3583, 18313] }]) [cert3583, cert18313]

theorem cert75577221023203 : Nat.Prime 75577221023203 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79, 53148537991] }]) [cert53148537991]

theorem cert3999999999874041979 : Nat.Prime 3999999999874041979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 8821, 75577221023203] }]) [cert8821, cert75577221023203]

theorem cert1087 : Nat.Prime 1087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert4349 : Nat.Prime 4349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1087] }]) [cert1087]

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert18358387 : Nat.Prime 18358387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 89, 1109] }]) [cert1109]

theorem cert293734193 : Nat.Prime 293734193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 18358387] }]) [cert18358387]

theorem cert3999999999874041967 : Nat.Prime 3999999999874041967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 19, 227, 4349, 293734193] }]) [cert4349, cert293734193]

theorem cert3617 : Nat.Prime 3617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113] }])

theorem cert6329 : Nat.Prime 6329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 113] }])

theorem cert151897 : Nat.Prime 151897 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 6329] }]) [cert6329]

theorem cert6987263 : Nat.Prime 6987263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 151897] }]) [cert151897]

theorem cert3999999999874041811 : Nat.Prime 3999999999874041811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 619, 947, 3617, 6987263] }]) [cert3617, cert6987263]

theorem cert45053 : Nat.Prime 45053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1609] }]) [cert1609]

theorem cert90107 : Nat.Prime 90107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 45053] }]) [cert45053]

theorem cert12074339 : Nat.Prime 12074339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 90107] }]) [cert90107]

theorem cert1063 : Nat.Prime 1063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59] }])

theorem cert542131 : Nat.Prime 542131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 1063] }]) [cert1063]

theorem cert1478933369 : Nat.Prime 1478933369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31, 542131] }]) [cert542131]

theorem cert20705067167 : Nat.Prime 20705067167 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 1478933369] }]) [cert1478933369]

theorem cert3999999999874041809 : Nat.Prime 3999999999874041809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 12074339, 20705067167] }]) [cert12074339, cert20705067167]

theorem cert7919 : Nat.Prime 7919 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 37, 107] }])

theorem cert2755813 : Nat.Prime 2755813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 7919] }]) [cert7919]

theorem cert11023253 : Nat.Prime 11023253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2755813] }]) [cert2755813]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert181439 : Nat.Prime 181439 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 83, 1093] }]) [cert1093]

theorem cert90717322733 : Nat.Prime 90717322733 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239, 523, 181439] }]) [cert181439]

theorem cert3999999999874041797 : Nat.Prime 3999999999874041797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11023253, 90717322733] }]) [cert11023253, cert90717322733]

theorem cert2591 : Nat.Prime 2591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 37] }])

theorem cert7459 : Nat.Prime 7459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 113] }])

theorem cert31249 : Nat.Prime 31249 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 7, 31] }])

theorem cert374989 : Nat.Prime 374989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31249] }]) [cert31249]

theorem cert3999999999874041623 : Nat.Prime 3999999999874041623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 53, 127, 2591, 7459, 374989] }]) [cert2591, cert7459, cert374989]

theorem cert324293 : Nat.Prime 324293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 19, 251] }])

theorem cert4540103 : Nat.Prime 4540103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 324293] }]) [cert324293]

theorem cert21193 : Nat.Prime 21193 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 883] }])

theorem cert4662461 : Nat.Prime 4662461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 21193] }]) [cert21193]

theorem cert3999999999874041613 : Nat.Prime 3999999999874041613 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 29, 181, 4540103, 4662461] }]) [cert4540103, cert4662461]

theorem cert354121 : Nat.Prime 354121 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 13, 227] }])

theorem cert4721 : Nat.Prime 4721 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 59] }])

theorem cert859223 : Nat.Prime 859223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13, 4721] }]) [cert4721]

theorem cert8237 : Nat.Prime 8237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 71] }])

theorem cert939019 : Nat.Prime 939019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 8237] }]) [cert8237]

theorem cert3999999999874041479 : Nat.Prime 3999999999874041479 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 354121, 859223, 939019] }]) [cert354121, cert859223, cert939019]

theorem cert5107 : Nat.Prime 5107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 37] }])

theorem cert6911 : Nat.Prime 6911 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 691] }])

theorem cert17222213 : Nat.Prime 17222213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 89, 6911] }]) [cert6911]

theorem cert2927776211 : Nat.Prime 2927776211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 17, 17222213] }]) [cert17222213]

theorem cert1644736842053471 : Nat.Prime 1644736842053471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 5107, 2927776211] }]) [cert5107, cert2927776211]

theorem cert3999999999874041473 : Nat.Prime 3999999999874041473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 1644736842053471] }]) [cert1644736842053471]

theorem cert4019 : Nat.Prime 4019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41] }])

theorem cert14771 : Nat.Prime 14771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 211] }])

theorem cert118169 : Nat.Prime 118169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 14771] }]) [cert14771]

theorem cert1940571319 : Nat.Prime 1940571319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17, 23, 118169] }]) [cert118169]

theorem cert3999999999874041437 : Nat.Prime 3999999999874041437 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 1409, 4019, 1940571319] }]) [cert1409, cert4019, cert1940571319]

theorem cert8933 : Nat.Prime 8933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 29] }])

theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])

theorem cert15671 : Nat.Prime 15671 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 1567] }]) [cert1567]

theorem cert1574827 : Nat.Prime 1574827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 107, 223] }])

theorem cert9448963 : Nat.Prime 9448963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1574827] }]) [cert1574827]

theorem cert37795853 : Nat.Prime 37795853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9448963] }]) [cert9448963]

theorem cert95238095235096223 : Nat.Prime 95238095235096223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 8933, 15671, 37795853] }]) [cert8933, cert15671, cert37795853]

theorem cert3999999999874041367 : Nat.Prime 3999999999874041367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 95238095235096223] }]) [cert95238095235096223]

theorem cert1637 : Nat.Prime 1637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 409] }])

theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])

theorem cert8803 : Nat.Prime 8803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163] }])

theorem cert395870911 : Nat.Prime 395870911 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1499, 8803] }]) [cert1499, cert8803]

theorem cert8709160043 : Nat.Prime 8709160043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 395870911] }]) [cert395870911]

theorem cert3999999999874041307 : Nat.Prime 3999999999874041307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 109, 1637, 8709160043] }]) [cert1637, cert8709160043]

theorem cert4643 : Nat.Prime 4643 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 211] }])

theorem cert128453239 : Nat.Prime 128453239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 53, 4643] }]) [cert4643]

theorem cert227231 : Nat.Prime 227231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 31, 733] }])

theorem cert259497803 : Nat.Prime 259497803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 571, 227231] }]) [cert227231]

theorem cert1556986819 : Nat.Prime 1556986819 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 259497803] }]) [cert259497803]

theorem cert15569868191 : Nat.Prime 15569868191 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1556986819] }]) [cert1556986819]

theorem cert3999999999874041299 : Nat.Prime 3999999999874041299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 128453239, 15569868191] }]) [cert128453239, cert15569868191]

theorem cert4022341 : Nat.Prime 4022341 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 61, 157] }])

theorem cert1753 : Nat.Prime 1753 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 73] }])

theorem cert7173277 : Nat.Prime 7173277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 1753] }]) [cert1753]

theorem cert28693109 : Nat.Prime 28693109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7173277] }]) [cert7173277]

theorem cert3999999999874041203 : Nat.Prime 3999999999874041203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 31, 43, 4022341, 28693109] }]) [cert4022341, cert28693109]

theorem cert3637 : Nat.Prime 3637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert14549 : Nat.Prime 14549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3637] }]) [cert3637]

theorem cert255961 : Nat.Prime 255961 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 79] }])

theorem cert2131131287 : Nat.Prime 2131131287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 181, 255961] }]) [cert255961]

theorem cert93769776629 : Nat.Prime 93769776629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2131131287] }]) [cert2131131287]

theorem cert3999999999874041173 : Nat.Prime 3999999999874041173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 733, 14549, 93769776629] }]) [cert14549, cert93769776629]

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert12073 : Nat.Prime 12073 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 503] }])

theorem cert73959199 : Nat.Prime 73959199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1021, 12073] }]) [cert1021, cert12073]

theorem cert233711068841 : Nat.Prime 233711068841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 79, 73959199] }]) [cert73959199]

theorem cert3999999999874041151 : Nat.Prime 3999999999874041151 := by
  primality (cert := .witnesses [.lucas { root := 30, primeFactors := [2, 3, 5, 13, 67, 131, 233711068841] }]) [cert233711068841]

theorem cert26251 : Nat.Prime 26251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7] }])

theorem cert112481 : Nat.Prime 112481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 37] }])

theorem cert4427041 : Nat.Prime 4427041 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23, 401] }])

theorem cert3999999999874041127 : Nat.Prime 3999999999874041127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 26251, 112481, 4427041] }]) [cert26251, cert112481, cert4427041]

theorem cert3797 : Nat.Prime 3797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 73] }])

theorem cert22783 : Nat.Prime 22783 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3797] }]) [cert3797]

theorem cert121609 : Nat.Prime 121609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 563] }])

theorem cert3999999999874041101 : Nat.Prime 3999999999874041101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 859, 22783, 121609] }]) [cert22783, cert121609]

theorem cert53089 : Nat.Prime 53089 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 7, 79] }])

theorem cert2522881 : Nat.Prime 2522881 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 5, 73] }])

theorem cert1332081169 : Nat.Prime 1332081169 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 11, 2522881] }]) [cert2522881]

theorem cert3999999999874041043 : Nat.Prime 3999999999874041043 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 857, 53089, 1332081169] }]) [cert53089, cert1332081169]

theorem cert1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])

theorem cert46771 : Nat.Prime 46771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1559] }]) [cert1559]

theorem cert11593 : Nat.Prime 11593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 23] }])

theorem cert115931 : Nat.Prime 115931 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11593] }]) [cert11593]

theorem cert21893 : Nat.Prime 21893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 421] }])

theorem cert3415309 : Nat.Prime 3415309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 21893] }]) [cert21893]

theorem cert21380770134667 : Nat.Prime 21380770134667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 115931, 3415309] }]) [cert115931, cert3415309]

theorem cert3999999999874041029 : Nat.Prime 3999999999874041029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 46771, 21380770134667] }]) [cert46771, cert21380770134667]

theorem cert5741 : Nat.Prime 5741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 41] }])

theorem cert11483 : Nat.Prime 11483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5741] }]) [cert5741]

theorem cert1151 : Nat.Prime 1151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 23] }])

theorem cert29927 : Nat.Prime 29927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 1151] }]) [cert1151]

theorem cert3999999999874041017 : Nat.Prime 3999999999874041017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 23, 31, 67, 229, 11483, 29927] }]) [cert11483, cert29927]

theorem cert5801 : Nat.Prime 5801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29] }])

theorem cert2297 : Nat.Prime 2297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 41] }])

theorem cert32159 : Nat.Prime 32159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 2297] }]) [cert2297]

theorem cert64319 : Nat.Prime 64319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 32159] }]) [cert32159]

theorem cert114616459 : Nat.Prime 114616459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 64319] }]) [cert64319]

theorem cert458465837 : Nat.Prime 458465837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 114616459] }]) [cert114616459]

theorem cert2750795023 : Nat.Prime 2750795023 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 458465837] }]) [cert458465837]

theorem cert38307571490299 : Nat.Prime 38307571490299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 211, 2750795023] }]) [cert2750795023]

theorem cert3999999999874040983 : Nat.Prime 3999999999874040983 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5801, 38307571490299] }]) [cert5801, cert38307571490299]

theorem cert1979 : Nat.Prime 1979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43] }])

theorem cert609533 : Nat.Prime 609533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 1979] }]) [cert1979]

theorem cert446261 : Nat.Prime 446261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53, 421] }])

theorem cert892523 : Nat.Prime 892523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 446261] }]) [cert446261]

theorem cert10710277 : Nat.Prime 10710277 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 892523] }]) [cert892523]

theorem cert64261663 : Nat.Prime 64261663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 10710277] }]) [cert10710277]

theorem cert257046653 : Nat.Prime 257046653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 64261663] }]) [cert64261663]

theorem cert3999999999874040971 : Nat.Prime 3999999999874040971 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 23, 37, 609533, 257046653] }]) [cert609533, cert257046653]

theorem cert19237 : Nat.Prime 19237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 229] }])

theorem cert223837 : Nat.Prime 223837 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 811] }])

theorem cert299493907 : Nat.Prime 299493907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223, 223837] }]) [cert223837]

theorem cert2994939071 : Nat.Prime 2994939071 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 299493907] }]) [cert299493907]

theorem cert3999999999874040957 : Nat.Prime 3999999999874040957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1021, 19237, 2994939071] }]) [cert1021, cert19237, cert2994939071]

theorem cert339679 : Nat.Prime 339679 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 113, 167] }])

theorem cert5623046167 : Nat.Prime 5623046167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 89, 339679] }]) [cert339679]

theorem cert186741363206071 : Nat.Prime 186741363206071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41, 5623046167] }]) [cert5623046167]

theorem cert3999999999874040821 : Nat.Prime 3999999999874040821 := by
  primality (cert := .witnesses [.lucas { root := 18, primeFactors := [2, 3, 5, 7, 17, 186741363206071] }]) [cert186741363206071]

theorem cert1123 : Nat.Prime 1123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

theorem cert9001 : Nat.Prime 9001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert161881 : Nat.Prime 161881 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 5, 19, 71] }])

theorem cert133333333329134693 : Nat.Prime 133333333329134693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 1123, 1567, 9001, 161881] }]) [cert1123, cert1567, cert9001, cert161881]

theorem cert3999999999874040791 : Nat.Prime 3999999999874040791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 133333333329134693] }]) [cert133333333329134693]

theorem cert85933 : Nat.Prime 85933 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 31] }])

theorem cert10827559 : Nat.Prime 10827559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 85933] }]) [cert85933]

theorem cert44820940341917 : Nat.Prime 44820940341917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 43, 587, 10827559] }]) [cert10827559]

theorem cert3999999999874040749 : Nat.Prime 3999999999874040749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 67, 44820940341917] }]) [cert44820940341917]

theorem cert4271 : Nat.Prime 4271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61] }])

theorem cert21851 : Nat.Prime 21851 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 19, 23] }])

theorem cert2503 : Nat.Prime 2503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 139] }])

theorem cert25031 : Nat.Prime 25031 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 2503] }]) [cert2503]

theorem cert13817113 : Nat.Prime 13817113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 25031] }]) [cert25031]

theorem cert3999999999874040647 : Nat.Prime 3999999999874040647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 47, 4271, 21851, 13817113] }]) [cert4271, cert21851, cert13817113]

theorem cert1361 : Nat.Prime 1361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert24499 : Nat.Prime 24499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1361] }]) [cert1361]

theorem cert61469 : Nat.Prime 61469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 127] }])

theorem cert122939 : Nat.Prime 122939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61469] }]) [cert61469]

theorem cert983513 : Nat.Prime 983513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 122939] }]) [cert122939]

theorem cert56691656347 : Nat.Prime 56691656347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 739, 983513] }]) [cert983513]

theorem cert3999999999874040641 : Nat.Prime 3999999999874040641 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 24499, 56691656347] }]) [cert24499, cert56691656347]

theorem cert1583 : Nat.Prime 1583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 113] }])

theorem cert137002319 : Nat.Prime 137002319 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 109, 397, 1583] }]) [cert1583]

theorem cert133166254069 : Nat.Prime 133166254069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 137002319] }]) [cert137002319]

theorem cert4527652638347 : Nat.Prime 4527652638347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 133166254069] }]) [cert133166254069]

theorem cert3999999999874040621 : Nat.Prime 3999999999874040621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 163, 271, 4527652638347] }]) [cert4527652638347]

theorem cert3511 : Nat.Prime 3511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert910086311 : Nat.Prime 910086311 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7, 23, 3511] }]) [cert3511]

theorem cert1093923745823 : Nat.Prime 1093923745823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 601, 910086311] }]) [cert910086311]

theorem cert3999999999874040527 : Nat.Prime 3999999999874040527 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 13, 37, 181, 1093923745823] }]) [cert1093923745823]

theorem cert9337 : Nat.Prime 9337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 389] }])

theorem cert93371 : Nat.Prime 93371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 9337] }]) [cert9337]

theorem cert186743 : Nat.Prime 186743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 93371] }]) [cert93371]

theorem cert373487 : Nat.Prime 373487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 186743] }]) [cert186743]

theorem cert8378809 : Nat.Prime 8378809 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 23, 43, 353] }])

theorem cert3999999999874040431 : Nat.Prime 3999999999874040431 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 137, 311, 373487, 8378809] }]) [cert373487, cert8378809]

theorem cert10889 : Nat.Prime 10889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1361] }]) [cert1361]

theorem cert77369 : Nat.Prime 77369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 509] }])

theorem cert3081759067979 : Nat.Prime 3081759067979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 59, 10889, 77369] }]) [cert10889, cert77369]

theorem cert228050171030447 : Nat.Prime 228050171030447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 3081759067979] }]) [cert3081759067979]

theorem cert3999999999874040381 : Nat.Prime 3999999999874040381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 877, 228050171030447] }]) [cert228050171030447]

theorem cert1439 : Nat.Prime 1439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 719] }])

theorem cert2879 : Nat.Prime 2879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1439] }]) [cert1439]

theorem cert1069597 : Nat.Prime 1069597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 37, 73] }])

theorem cert62036627 : Nat.Prime 62036627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 1069597] }]) [cert1069597]

theorem cert372219763 : Nat.Prime 372219763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 62036627] }]) [cert62036627]

theorem cert18281201439983 : Nat.Prime 18281201439983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 1889, 372219763] }]) [cert1889, cert372219763]

theorem cert3999999999874040333 : Nat.Prime 3999999999874040333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 2879, 18281201439983] }]) [cert2879, cert18281201439983]

theorem cert28409 : Nat.Prime 28409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53, 67] }])

theorem cert11393 : Nat.Prime 11393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89] }])

theorem cert1367161 : Nat.Prime 1367161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11393] }]) [cert11393]

theorem cert8202967 : Nat.Prime 8202967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1367161] }]) [cert1367161]

theorem cert2346048563 : Nat.Prime 2346048563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 8202967] }]) [cert8202967]

theorem cert3999999999874040273 : Nat.Prime 3999999999874040273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31, 28409, 2346048563] }]) [cert28409, cert2346048563]

theorem cert8039 : Nat.Prime 8039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 4019] }]) [cert4019]

theorem cert3254016676733 : Nat.Prime 3254016676733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 337, 467, 643, 8039] }]) [cert8039]

theorem cert3999999999874040251 : Nat.Prime 3999999999874040251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 149, 3254016676733] }]) [cert3254016676733]

theorem cert1231 : Nat.Prime 1231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert1951 : Nat.Prime 1951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])

theorem cert68543 : Nat.Prime 68543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 797] }])

theorem cert137087 : Nat.Prime 137087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 68543] }]) [cert68543]

theorem cert3873256099 : Nat.Prime 3873256099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 277, 137087] }]) [cert137087]

theorem cert3999999999874040171 : Nat.Prime 3999999999874040171 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 43, 1231, 1951, 3873256099] }]) [cert1231, cert1951, cert3873256099]

theorem cert1571 : Nat.Prime 1571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 157] }])

theorem cert34231 : Nat.Prime 34231 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 163] }])

theorem cert153067 : Nat.Prime 153067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97, 263] }])

theorem cert30769230768261847 : Nat.Prime 30769230768261847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 89, 1571, 34231, 153067] }]) [cert1571, cert34231, cert153067]

theorem cert3999999999874040111 : Nat.Prime 3999999999874040111 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 13, 30769230768261847] }]) [cert30769230768261847]

theorem cert160343 : Nat.Prime 160343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13, 881] }])

theorem cert2575297 : Nat.Prime 2575297 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 263] }])

theorem cert3999999999874040093 : Nat.Prime 3999999999874040093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 347, 997, 160343, 2575297] }]) [cert160343, cert2575297]

theorem cert345749 : Nat.Prime 345749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 61, 109] }])

theorem cert691499 : Nat.Prime 691499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 345749] }]) [cert345749]

theorem cert3999999999874040083 : Nat.Prime 3999999999874040083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 47, 61, 929, 1087, 691499] }]) [cert1087, cert691499]

theorem cert129643 : Nat.Prime 129643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 31, 41] }])

theorem cert2131 : Nat.Prime 2131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert35016593 : Nat.Prime 35016593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 79, 2131] }]) [cert2131]

theorem cert3999999999874040077 : Nat.Prime 3999999999874040077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 727, 129643, 35016593] }]) [cert129643, cert35016593]

theorem cert52511 : Nat.Prime 52511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59, 89] }])

theorem cert315067 : Nat.Prime 315067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 52511] }]) [cert52511]

theorem cert136973 : Nat.Prime 136973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 283] }])

end Rolled02Anchors
