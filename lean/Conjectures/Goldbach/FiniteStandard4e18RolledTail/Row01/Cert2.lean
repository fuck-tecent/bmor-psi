import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row01.Cert1
namespace Rolled01Anchors
theorem cert1597 : Nat.Prime 1597 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 19] }])

theorem cert182059 : Nat.Prime 182059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 1597] }]) [cert1597]

theorem cert7282361 : Nat.Prime 7282361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 182059] }]) [cert182059]

theorem cert14564723 : Nat.Prime 14564723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7282361] }]) [cert7282361]

theorem cert1398213409 : Nat.Prime 1398213409 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 14564723] }]) [cert14564723]

theorem cert3999999999865650581 : Nat.Prime 3999999999865650581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 143039681, 1398213409] }]) [cert143039681, cert1398213409]

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert153889 : Nat.Prime 153889 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 229] }])

theorem cert2011 : Nat.Prime 2011 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 67] }])

theorem cert3422723 : Nat.Prime 3422723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 37, 2011] }]) [cert2011]

theorem cert253281503 : Nat.Prime 253281503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 3422723] }]) [cert3422723]

theorem cert506563007 : Nat.Prime 506563007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 253281503] }]) [cert253281503]

theorem cert3999999999865650577 : Nat.Prime 3999999999865650577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1069, 153889, 506563007] }]) [cert1069, cert153889, cert506563007]

theorem cert2237 : Nat.Prime 2237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43] }])

theorem cert262387 : Nat.Prime 262387 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 113] }])

theorem cert1049549 : Nat.Prime 1049549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 262387] }]) [cert262387]

theorem cert38623403201 : Nat.Prime 38623403201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 23, 1049549] }]) [cert1049549]

theorem cert3999999999865650553 : Nat.Prime 3999999999865650553 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 643, 2237, 38623403201] }]) [cert2237, cert38623403201]

theorem cert89669 : Nat.Prime 89669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 773] }])

theorem cert7583657218439 : Nat.Prime 7583657218439 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 19, 53, 857, 89669] }]) [cert89669]

theorem cert3999999999865650551 : Nat.Prime 3999999999865650551 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7, 11, 137, 7583657218439] }]) [cert7583657218439]

theorem cert62501 : Nat.Prime 62501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5] }])

theorem cert125003 : Nat.Prime 125003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 62501] }]) [cert62501]

theorem cert250007 : Nat.Prime 250007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 125003] }]) [cert125003]

theorem cert549015373 : Nat.Prime 549015373 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 61, 250007] }]) [cert250007]

theorem cert1993 : Nat.Prime 1993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert30357377 : Nat.Prime 30357377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 1993] }]) [cert1993]

theorem cert1821442621 : Nat.Prime 1821442621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 30357377] }]) [cert30357377]

theorem cert3999999999865650533 : Nat.Prime 3999999999865650533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 549015373, 1821442621] }]) [cert549015373, cert1821442621]

theorem cert147397 : Nat.Prime 147397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71, 173] }])

theorem cert2543 : Nat.Prime 2543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 41] }])

theorem cert15259 : Nat.Prime 15259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2543] }]) [cert2543]

theorem cert10617212201 : Nat.Prime 10617212201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 71, 15259] }]) [cert15259]

theorem cert21234424403 : Nat.Prime 21234424403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10617212201] }]) [cert10617212201]

theorem cert3999999999865650499 : Nat.Prime 3999999999865650499 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 71, 147397, 21234424403] }]) [cert147397, cert21234424403]

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])

theorem cert476419 : Nat.Prime 476419 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 271, 293] }])

theorem cert5717029 : Nat.Prime 5717029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 476419] }]) [cert476419]

theorem cert469413817133 : Nat.Prime 469413817133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 1579, 5717029] }]) [cert1579, cert5717029]

theorem cert3999999999865650379 : Nat.Prime 3999999999865650379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 107, 1021, 469413817133] }]) [cert1021, cert469413817133]

theorem cert8513 : Nat.Prime 8513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19] }])

theorem cert17027 : Nat.Prime 17027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8513] }]) [cert8513]

theorem cert340541 : Nat.Prime 340541 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17027] }]) [cert17027]

theorem cert4139 : Nat.Prime 4139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2069] }]) [cert2069]

theorem cert241816937 : Nat.Prime 241816937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 67, 109, 4139] }]) [cert4139]

theorem cert3999999999865650359 : Nat.Prime 3999999999865650359 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 149, 163, 340541, 241816937] }]) [cert340541, cert241816937]

theorem cert31151 : Nat.Prime 31151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 89] }])

theorem cert6871 : Nat.Prime 6871 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 229] }])

theorem cert41227 : Nat.Prime 41227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6871] }]) [cert6871]

theorem cert9323 : Nat.Prime 9323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 79] }])

theorem cert4325873 : Nat.Prime 4325873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 9323] }]) [cert9323]

theorem cert129776191 : Nat.Prime 129776191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 4325873] }]) [cert4325873]

theorem cert1557314293 : Nat.Prime 1557314293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 129776191] }]) [cert129776191]

theorem cert3999999999865650323 : Nat.Prime 3999999999865650323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31151, 41227, 1557314293] }]) [cert31151, cert41227, cert1557314293]

theorem cert28663 : Nat.Prime 28663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 281] }])

theorem cert68209 : Nat.Prime 68209 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 29] }])

theorem cert220587907 : Nat.Prime 220587907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 68209] }]) [cert68209]

theorem cert99999999996641257 : Nat.Prime 99999999996641257 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 659, 28663, 220587907] }]) [cert28663, cert220587907]

theorem cert3999999999865650281 : Nat.Prime 3999999999865650281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 99999999996641257] }]) [cert99999999996641257]

theorem cert1799983 : Nat.Prime 1799983 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 271] }])

theorem cert18161180476121 : Nat.Prime 18161180476121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 23, 997, 1799983] }]) [cert1799983]

theorem cert3999999999865650251 : Nat.Prime 3999999999865650251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 881, 18161180476121] }]) [cert18161180476121]

theorem cert3999999999865650241 : Nat.Prime 3999999999865650241 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 659, 28663, 220587907] }]) [cert28663, cert220587907]

theorem cert10099 : Nat.Prime 10099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

theorem cert3855331 : Nat.Prime 3855331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 109, 131] }])

theorem cert269873171 : Nat.Prime 269873171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 3855331] }]) [cert3855331]

theorem cert65410779694297 : Nat.Prime 65410779694297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 10099, 269873171] }]) [cert10099, cert269873171]

theorem cert76923076920493273 : Nat.Prime 76923076920493273 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 65410779694297] }]) [cert65410779694297]

theorem cert3999999999865650197 : Nat.Prime 3999999999865650197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 76923076920493273] }]) [cert76923076920493273]

theorem cert4597 : Nat.Prime 4597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 383] }])

theorem cert2004293 : Nat.Prime 2004293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 4597] }]) [cert4597]

theorem cert4111 : Nat.Prime 4111 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 137] }])

theorem cert5323 : Nat.Prime 5323 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 887] }])

theorem cert1312971181 : Nat.Prime 1312971181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 4111, 5323] }]) [cert4111, cert5323]

theorem cert3999999999865650161 : Nat.Prime 3999999999865650161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 2004293, 1312971181] }]) [cert2004293, cert1312971181]

theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])

theorem cert6361 : Nat.Prime 6361 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 53] }])

theorem cert16927 : Nat.Prime 16927 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 13, 31] }])

theorem cert69313 : Nat.Prime 69313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19] }])

theorem cert415879 : Nat.Prime 415879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 69313] }]) [cert69313]

theorem cert84475005997 : Nat.Prime 84475005997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 16927, 415879] }]) [cert16927, cert415879]

theorem cert3999999999865650149 : Nat.Prime 3999999999865650149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1861, 6361, 84475005997] }]) [cert1861, cert6361, cert84475005997]

theorem cert71443 : Nat.Prime 71443 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7] }])

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert12011 : Nat.Prime 12011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1201] }]) [cert1201]

theorem cert24023 : Nat.Prime 24023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 12011] }]) [cert12011]

theorem cert39043717073 : Nat.Prime 39043717073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 157, 647, 24023] }]) [cert24023]

theorem cert3999999999865650127 : Nat.Prime 3999999999865650127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 239, 71443, 39043717073] }]) [cert71443, cert39043717073]

theorem cert26597 : Nat.Prime 26597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 109] }])

theorem cert3301 : Nat.Prime 3301 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11] }])

theorem cert91147213 : Nat.Prime 91147213 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 59, 3301] }]) [cert3301]

theorem cert39999999998656501 : Nat.Prime 39999999998656501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 26597, 91147213] }]) [cert26597, cert91147213]

theorem cert3999999999865650101 : Nat.Prime 3999999999865650101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 39999999998656501] }]) [cert39999999998656501]

theorem cert2287 : Nat.Prime 2287 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 127] }])

theorem cert914801 : Nat.Prime 914801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 2287] }]) [cert2287]

theorem cert3041 : Nat.Prime 3041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19] }])

theorem cert3671 : Nat.Prime 3671 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 367] }])

theorem cert374443 : Nat.Prime 374443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 3671] }]) [cert3671]

theorem cert27328347913 : Nat.Prime 27328347913 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 3041, 374443] }]) [cert3041, cert374443]

theorem cert1999999999932825041 : Nat.Prime 1999999999932825041 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 914801, 27328347913] }]) [cert914801, cert27328347913]

theorem cert3999999999865650083 : Nat.Prime 3999999999865650083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999932825041] }]) [cert1999999999932825041]

theorem cert64217 : Nat.Prime 64217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 349] }])

theorem cert17852327 : Nat.Prime 17852327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 139, 64217] }]) [cert64217]

theorem cert298133860901 : Nat.Prime 298133860901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 167, 17852327] }]) [cert17852327]

theorem cert9009009008706419 : Nat.Prime 9009009008706419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 521, 298133860901] }]) [cert298133860901]

theorem cert3999999999865650037 : Nat.Prime 3999999999865650037 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 37, 9009009008706419] }]) [cert9009009008706419]

theorem cert3996961 : Nat.Prime 3996961 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 757] }])

theorem cert107310408929 : Nat.Prime 107310408929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 839, 3996961] }]) [cert3996961]

theorem cert3999999999865650019 : Nat.Prime 3999999999865650019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 47, 821, 107310408929] }]) [cert107310408929]

theorem cert47251 : Nat.Prime 47251 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7] }])

theorem cert6043 : Nat.Prime 6043 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 53] }])

theorem cert10581786628499 : Nat.Prime 10581786628499 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 19, 31, 1033, 1439, 6043] }]) [cert1033, cert1439, cert6043]

theorem cert3999999999865649993 : Nat.Prime 3999999999865649993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47251, 10581786628499] }]) [cert47251, cert10581786628499]

theorem cert2887 : Nat.Prime 2887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 37] }])

theorem cert12037 : Nat.Prime 12037 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 59] }])

theorem cert62881289 : Nat.Prime 62881289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 653, 12037] }]) [cert12037]

theorem cert125762579 : Nat.Prime 125762579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 62881289] }]) [cert62881289]

theorem cert379802988581 : Nat.Prime 379802988581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 151, 125762579] }]) [cert125762579]

theorem cert41666666665267187 : Nat.Prime 41666666665267187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 2887, 379802988581] }]) [cert2887, cert379802988581]

theorem cert3999999999865649953 : Nat.Prime 3999999999865649953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41666666665267187] }]) [cert41666666665267187]

theorem cert2851 : Nat.Prime 2851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert2663 : Nat.Prime 2663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11] }])

theorem cert1085438801 : Nat.Prime 1085438801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1019, 2663] }]) [cert1019, cert2663]

theorem cert15503875968471511 : Nat.Prime 15503875968471511 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 167, 2851, 1085438801] }]) [cert2851, cert1085438801]

theorem cert3999999999865649839 : Nat.Prime 3999999999865649839 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 15503875968471511] }]) [cert15503875968471511]

theorem cert146581 : Nat.Prime 146581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 349] }])

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert243892699 : Nat.Prime 243892699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 197, 4211] }]) [cert4211]

theorem cert975570797 : Nat.Prime 975570797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 243892699] }]) [cert243892699]

theorem cert505345672847 : Nat.Prime 505345672847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 37, 975570797] }]) [cert975570797]

theorem cert3999999999865649779 : Nat.Prime 3999999999865649779 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 146581, 505345672847] }]) [cert146581, cert505345672847]

theorem cert5787371 : Nat.Prime 5787371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 313] }])

theorem cert6337 : Nat.Prime 6337 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert4430513551 : Nat.Prime 4430513551 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 59, 79, 6337] }]) [cert6337]

theorem cert3999999999865649677 : Nat.Prime 3999999999865649677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 5787371, 4430513551] }]) [cert5787371, cert4430513551]

theorem cert14077253 : Nat.Prime 14077253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 47, 563] }])

theorem cert7433 : Nat.Prime 7433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 929] }])

theorem cert8849 : Nat.Prime 8849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 79] }])

theorem cert657746171 : Nat.Prime 657746171 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7433, 8849] }]) [cert7433, cert8849]

theorem cert111111111107379157 : Nat.Prime 111111111107379157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 14077253, 657746171] }]) [cert14077253, cert657746171]

theorem cert3999999999865649653 : Nat.Prime 3999999999865649653 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 111111111107379157] }]) [cert111111111107379157]

theorem cert3999999999865649617 : Nat.Prime 3999999999865649617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 14077253, 657746171] }]) [cert14077253, cert657746171]

theorem cert3457 : Nat.Prime 3457 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3] }])

theorem cert1025207921 : Nat.Prime 1025207921 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 337, 3457] }]) [cert3457]

theorem cert3999999999865649497 : Nat.Prime 3999999999865649497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 53, 79, 947, 1025207921] }]) [cert1025207921]

theorem cert2767 : Nat.Prime 2767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 461] }])

theorem cert16603 : Nat.Prime 16603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2767] }]) [cert2767]

theorem cert1290581 : Nat.Prime 1290581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173, 373] }])

theorem cert10324649 : Nat.Prime 10324649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1290581] }]) [cert1290581]

theorem cert160449257916793 : Nat.Prime 160449257916793 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 16603, 10324649] }]) [cert16603, cert10324649]

theorem cert3999999999865649491 : Nat.Prime 3999999999865649491 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 277, 160449257916793] }]) [cert160449257916793]

theorem cert6221 : Nat.Prime 6221 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 311] }])

theorem cert933151 : Nat.Prime 933151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 6221] }]) [cert6221]

theorem cert11633 : Nat.Prime 11633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 727] }])

theorem cert144435329 : Nat.Prime 144435329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97, 11633] }]) [cert11633]

theorem cert3999999999865649363 : Nat.Prime 3999999999865649363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 71, 933151, 144435329] }]) [cert933151, cert144435329]

theorem cert2179 : Nat.Prime 2179 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert22153 : Nat.Prime 22153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 71] }])

theorem cert11783 : Nat.Prime 11783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 137] }])

theorem cert23567 : Nat.Prime 23567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11783] }]) [cert11783]

theorem cert9767 : Nat.Prime 9767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 257] }])

theorem cert195341 : Nat.Prime 195341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 9767] }]) [cert9767]

theorem cert3999999999865649203 : Nat.Prime 3999999999865649203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2179, 22153, 23567, 195341] }]) [cert2179, cert22153, cert23567, cert195341]

theorem cert7061563 : Nat.Prime 7061563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 47, 491] }])

theorem cert1367 : Nat.Prime 1367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 683] }])

theorem cert66067 : Nat.Prime 66067 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 13] }])

theorem cert180627179 : Nat.Prime 180627179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1367, 66067] }]) [cert1367, cert66067]

theorem cert70805854169 : Nat.Prime 70805854169 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 180627179] }]) [cert180627179]

theorem cert3999999999865649177 : Nat.Prime 3999999999865649177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7061563, 70805854169] }]) [cert7061563, cert70805854169]

theorem cert5351 : Nat.Prime 5351 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 107] }])

theorem cert35701873 : Nat.Prime 35701873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 139, 5351] }]) [cert5351]

theorem cert19483 : Nat.Prime 19483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 191] }])

theorem cert28753 : Nat.Prime 28753 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 599] }])

theorem cert56019469901 : Nat.Prime 56019469901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19483, 28753] }]) [cert19483, cert28753]

theorem cert3999999999865649147 : Nat.Prime 3999999999865649147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 35701873, 56019469901] }]) [cert35701873, cert56019469901]

theorem cert3081037 : Nat.Prime 3081037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 43, 853] }])

theorem cert304391 : Nat.Prime 304391 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 61, 499] }])

theorem cert28003973 : Nat.Prime 28003973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 304391] }]) [cert304391]

theorem cert1725625539200021 : Nat.Prime 1725625539200021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3081037, 28003973] }]) [cert3081037, cert28003973]

theorem cert3999999999865648679 : Nat.Prime 3999999999865648679 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 19, 61, 1725625539200021] }]) [cert1725625539200021]

theorem cert1291 : Nat.Prime 1291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43] }])

theorem cert5857 : Nat.Prime 5857 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 61] }])

theorem cert7669 : Nat.Prime 7669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71] }])

theorem cert19540613 : Nat.Prime 19540613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 7669] }]) [cert7669]

theorem cert228898740683 : Nat.Prime 228898740683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5857, 19540613] }]) [cert5857, cert19540613]

theorem cert3999999999865648609 : Nat.Prime 3999999999865648609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 47, 1291, 228898740683] }]) [cert1291, cert228898740683]

end Rolled01Anchors
