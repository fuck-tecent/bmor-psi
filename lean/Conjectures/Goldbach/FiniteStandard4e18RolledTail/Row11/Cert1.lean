import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row11.Cert0
namespace Rolled11Anchors
theorem cert3999999999949540007 : Nat.Prime 3999999999949540007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 41, 995520159270667] }]) [cert995520159270667]

theorem cert6569 : Nat.Prime 6569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 821] }])

theorem cert52553 : Nat.Prime 52553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6569] }]) [cert6569]

theorem cert105107 : Nat.Prime 105107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 52553] }]) [cert52553]

theorem cert3783853 : Nat.Prime 3783853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 105107] }]) [cert105107]

theorem cert1607 : Nat.Prime 1607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 73] }])

theorem cert9643 : Nat.Prime 9643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1607] }]) [cert1607]

theorem cert800851151 : Nat.Prime 800851151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 151, 9643] }]) [cert9643]

theorem cert3999999999949539961 : Nat.Prime 3999999999949539961 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 11, 3783853, 800851151] }]) [cert3783853, cert800851151]

theorem cert243101 : Nat.Prime 243101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 13, 17] }])

theorem cert1458607 : Nat.Prime 1458607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 243101] }]) [cert243101]

theorem cert1823 : Nat.Prime 1823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 911] }])

theorem cert6621137 : Nat.Prime 6621137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 227, 1823] }]) [cert1823]

theorem cert753295668540403 : Nat.Prime 753295668540403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 1458607, 6621137] }]) [cert1458607, cert6621137]

theorem cert3999999999949539931 : Nat.Prime 3999999999949539931 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 59, 753295668540403] }]) [cert753295668540403]

theorem cert3659 : Nat.Prime 3659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 59] }])

theorem cert1317761 : Nat.Prime 1317761 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 29, 71] }])

theorem cert42569 : Nat.Prime 42569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 313] }])

theorem cert2043313 : Nat.Prime 2043313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 42569] }]) [cert42569]

theorem cert3999999999949539923 : Nat.Prime 3999999999949539923 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 29, 3659, 1317761, 2043313] }]) [cert3659, cert1317761, cert2043313]

theorem cert5323 : Nat.Prime 5323 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 887] }])

theorem cert1549 : Nat.Prime 1549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert99137 : Nat.Prime 99137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1549] }]) [cert1549]

theorem cert61312078478687 : Nat.Prime 61312078478687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 43, 193, 5323, 99137] }]) [cert5323, cert99137]

theorem cert3999999999949539881 : Nat.Prime 3999999999949539881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 233, 61312078478687] }]) [cert61312078478687]

theorem cert208513 : Nat.Prime 208513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 181] }])

theorem cert5393 : Nat.Prime 5393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 337] }])

theorem cert194149 : Nat.Prime 194149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5393] }]) [cert5393]

theorem cert44265973 : Nat.Prime 44265973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 194149] }]) [cert194149]

theorem cert245941745989 : Nat.Prime 245941745989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 463, 44265973] }]) [cert44265973]

theorem cert3999999999949539847 : Nat.Prime 3999999999949539847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 208513, 245941745989] }]) [cert208513, cert245941745989]

theorem cert5701 : Nat.Prime 5701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert5171 : Nat.Prime 5171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 47] }])

theorem cert10343 : Nat.Prime 10343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5171] }]) [cert5171]

theorem cert1241161 : Nat.Prime 1241161 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 10343] }]) [cert10343]

theorem cert1062433817 : Nat.Prime 1062433817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 107, 1241161] }]) [cert1241161]

theorem cert121138703814341 : Nat.Prime 121138703814341 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 5701, 1062433817] }]) [cert5701, cert1062433817]

theorem cert3999999999949539821 : Nat.Prime 3999999999949539821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 127, 121138703814341] }]) [cert121138703814341]

theorem cert26357 : Nat.Prime 26357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 599] }])

theorem cert207376877 : Nat.Prime 207376877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 281, 26357] }]) [cert26357]

theorem cert5857 : Nat.Prime 5857 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 61] }])

theorem cert7351 : Nat.Prime 7351 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7] }])

theorem cert688876913 : Nat.Prime 688876913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5857, 7351] }]) [cert5857, cert7351]

theorem cert3999999999949539629 : Nat.Prime 3999999999949539629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 207376877, 688876913] }]) [cert207376877, cert688876913]

theorem cert4919 : Nat.Prime 4919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 2459] }]) [cert2459]

theorem cert9839 : Nat.Prime 9839 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 4919] }]) [cert4919]

theorem cert4597 : Nat.Prime 4597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 383] }])

theorem cert287108319649 : Nat.Prime 287108319649 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 19, 97, 353, 4597] }]) [cert4597]

theorem cert666666666658256597 : Nat.Prime 666666666658256597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 9839, 287108319649] }]) [cert9839, cert287108319649]

theorem cert3999999999949539583 : Nat.Prime 3999999999949539583 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 666666666658256597] }]) [cert666666666658256597]

theorem cert3999999999949539577 : Nat.Prime 3999999999949539577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 9839, 287108319649] }]) [cert9839, cert287108319649]

theorem cert1979 : Nat.Prime 1979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43] }])

theorem cert2473 : Nat.Prime 2473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103] }])

theorem cert39569 : Nat.Prime 39569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2473] }]) [cert2473]

theorem cert79139 : Nat.Prime 79139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 39569] }]) [cert39569]

theorem cert76606553 : Nat.Prime 76606553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 79139] }]) [cert79139]

theorem cert3999999999949539569 : Nat.Prime 3999999999949539569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 229, 379, 1979, 76606553] }]) [cert1979, cert76606553]

theorem cert36599 : Nat.Prime 36599 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 29, 631] }])

theorem cert292793 : Nat.Prime 292793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 36599] }]) [cert36599]

theorem cert585587 : Nat.Prime 585587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 292793] }]) [cert292793]

theorem cert20051 : Nat.Prime 20051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 401] }])

theorem cert9784889 : Nat.Prime 9784889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 61, 20051] }]) [cert20051]

theorem cert3999999999949539557 : Nat.Prime 3999999999949539557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 199, 877, 585587, 9784889] }]) [cert585587, cert9784889]

theorem cert50527 : Nat.Prime 50527 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 401] }])

theorem cert54089047 : Nat.Prime 54089047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 127, 239] }])

theorem cert4543479949 : Nat.Prime 4543479949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 54089047] }]) [cert54089047]

theorem cert399826235513 : Nat.Prime 399826235513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 4543479949] }]) [cert4543479949]

theorem cert3999999999949539499 : Nat.Prime 3999999999949539499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 50527, 399826235513] }]) [cert50527, cert399826235513]

theorem cert1481 : Nat.Prime 1481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37] }])

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert4519 : Nat.Prime 4519 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 251] }])

theorem cert3917313227 : Nat.Prime 3917313227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 367, 1181, 4519] }]) [cert1181, cert4519]

theorem cert17543859648901489 : Nat.Prime 17543859648901489 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 1481, 3917313227] }]) [cert1481, cert3917313227]

theorem cert3999999999949539493 : Nat.Prime 3999999999949539493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 17543859648901489] }]) [cert17543859648901489]

theorem cert130201 : Nat.Prime 130201 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 31] }])

theorem cert1699 : Nat.Prime 1699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 283] }])

theorem cert2671 : Nat.Prime 2671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 89] }])

theorem cert15674352167 : Nat.Prime 15674352167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 157, 1699, 2671] }]) [cert1699, cert2671]

theorem cert219440930339 : Nat.Prime 219440930339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 15674352167] }]) [cert15674352167]

theorem cert3999999999949539461 : Nat.Prime 3999999999949539461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 130201, 219440930339] }]) [cert130201, cert219440930339]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert3023 : Nat.Prime 3023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1511] }]) [cert1511]

theorem cert45841 : Nat.Prime 45841 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 191] }])

theorem cert5782201 : Nat.Prime 5782201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 23, 419] }])

theorem cert3999999999949539457 : Nat.Prime 3999999999949539457 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 13, 3023, 45841, 5782201] }]) [cert3023, cert45841, cert5782201]

theorem cert459242250281233 : Nat.Prime 459242250281233 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 67, 1180158737] }]) [cert1180158737]

theorem cert3999999999949539431 : Nat.Prime 3999999999949539431 := by
  primality (cert := .witnesses [.lucas { root := 37, primeFactors := [2, 5, 13, 67, 459242250281233] }]) [cert459242250281233]

theorem cert2753 : Nat.Prime 2753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43] }])

theorem cert5347 : Nat.Prime 5347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11] }])

theorem cert17516773 : Nat.Prime 17516773 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 13, 5347] }]) [cert5347]

theorem cert2400960384123373 : Nat.Prime 2400960384123373 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 461, 2753, 17516773] }]) [cert2753, cert17516773]

theorem cert3999999999949539419 : Nat.Prime 3999999999949539419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 2400960384123373] }]) [cert2400960384123373]

theorem cert1831 : Nat.Prime 1831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])

theorem cert10987 : Nat.Prime 10987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1831] }]) [cert1831]

theorem cert1955687 : Nat.Prime 1955687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 89, 10987] }]) [cert10987]

theorem cert35358820961 : Nat.Prime 35358820961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 113, 1955687] }]) [cert1955687]

theorem cert424305851533 : Nat.Prime 424305851533 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 35358820961] }]) [cert35358820961]

theorem cert3999999999949539347 : Nat.Prime 3999999999949539347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 383, 397, 424305851533] }]) [cert424305851533]

theorem cert12281 : Nat.Prime 12281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 307] }])

theorem cert2210581 : Nat.Prime 2210581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 12281] }]) [cert12281]

theorem cert338231 : Nat.Prime 338231 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 5, 149, 227] }])

theorem cert94028219 : Nat.Prime 94028219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 338231] }]) [cert338231]

theorem cert3999999999949539317 : Nat.Prime 3999999999949539317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 283, 2210581, 94028219] }]) [cert2210581, cert94028219]

theorem cert1279 : Nat.Prime 1279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71] }])

theorem cert12791 : Nat.Prime 12791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 1279] }]) [cert1279]

theorem cert16301 : Nat.Prime 16301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 163] }])

theorem cert32603 : Nat.Prime 32603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 16301] }]) [cert16301]

theorem cert5672923 : Nat.Prime 5672923 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 32603] }]) [cert32603]

theorem cert397104611 : Nat.Prime 397104611 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 5672923] }]) [cert5672923]

theorem cert2285714285685451 : Nat.Prime 2285714285685451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 12791, 397104611] }]) [cert12791, cert397104611]

theorem cert3999999999949539251 : Nat.Prime 3999999999949539251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 2285714285685451] }]) [cert2285714285685451]

theorem cert1741 : Nat.Prime 1741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])

theorem cert104711 : Nat.Prime 104711 := by
  primality (cert := .witnesses [.lucas { root := 43, primeFactors := [2, 5, 37, 283] }])

theorem cert3849409 : Nat.Prime 3849409 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 41, 163] }])

theorem cert1403508771912119 : Nat.Prime 1403508771912119 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 1741, 104711, 3849409] }]) [cert1741, cert104711, cert3849409]

theorem cert3999999999949539151 : Nat.Prime 3999999999949539151 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 19, 1403508771912119] }]) [cert1403508771912119]

theorem cert1409531 : Nat.Prime 1409531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 2999] }]) [cert2999]

theorem cert1213 : Nat.Prime 1213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert4801 : Nat.Prime 4801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert69883357 : Nat.Prime 69883357 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1213, 4801] }]) [cert1213, cert4801]

theorem cert236485280089 : Nat.Prime 236485280089 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 47, 69883357] }]) [cert69883357]

theorem cert3999999999949539109 : Nat.Prime 3999999999949539109 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1409531, 236485280089] }]) [cert1409531, cert236485280089]

theorem cert5844149 : Nat.Prime 5844149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 547, 2671] }]) [cert2671]

theorem cert923375543 : Nat.Prime 923375543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 79, 5844149] }]) [cert5844149]

theorem cert1697 : Nat.Prime 1697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53] }])

theorem cert13577 : Nat.Prime 13577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1697] }]) [cert1697]

theorem cert39883 : Nat.Prime 39883 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])

theorem cert1082982983 : Nat.Prime 1082982983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13577, 39883] }]) [cert13577, cert39883]

theorem cert3999999999949539077 : Nat.Prime 3999999999949539077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 923375543, 1082982983] }]) [cert923375543, cert1082982983]

theorem cert7841 : Nat.Prime 7841 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 5, 7] }])

theorem cert15683 : Nat.Prime 15683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7841] }]) [cert7841]

theorem cert64849 : Nat.Prime 64849 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 193] }])

theorem cert1407671 : Nat.Prime 1407671 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 67, 191] }])

theorem cert3999999999949539059 : Nat.Prime 3999999999949539059 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 127, 15683, 64849, 1407671] }]) [cert15683, cert64849, cert1407671]

theorem cert2148960727 : Nat.Prime 2148960727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 29, 1031] }]) [cert1031]

theorem cert3999999999949539037 : Nat.Prime 3999999999949539037 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 11, 19, 31, 89, 269, 2148960727] }]) [cert2148960727]

theorem cert1187 : Nat.Prime 1187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 593] }])

theorem cert3079 : Nat.Prime 3079 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19] }])

theorem cert2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert868618427 : Nat.Prime 868618427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 881, 2917] }]) [cert2917]

theorem cert12160657979 : Nat.Prime 12160657979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 868618427] }]) [cert868618427]

theorem cert3999999999949539031 : Nat.Prime 3999999999949539031 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 1187, 3079, 12160657979] }]) [cert1187, cert3079, cert12160657979]

theorem cert12497 : Nat.Prime 12497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 71] }])

theorem cert3001 : Nat.Prime 3001 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5] }])

theorem cert648217 : Nat.Prime 648217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3001] }]) [cert3001]

theorem cert111806797851899 : Nat.Prime 111806797851899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 103, 12497, 648217] }]) [cert12497, cert648217]

theorem cert11627906976597497 : Nat.Prime 11627906976597497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 111806797851899] }]) [cert111806797851899]

theorem cert3999999999949538969 : Nat.Prime 3999999999949538969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 11627906976597497] }]) [cert11627906976597497]

theorem cert50111 : Nat.Prime 50111 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 5011] }]) [cert5011]

theorem cert1067879 : Nat.Prime 1067879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 83, 919] }])

theorem cert999999999987384733 : Nat.Prime 999999999987384733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 61, 521, 50111, 1067879] }]) [cert50111, cert1067879]

theorem cert3999999999949538933 : Nat.Prime 3999999999949538933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999987384733] }]) [cert999999999987384733]

theorem cert5441 : Nat.Prime 5441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert10883 : Nat.Prime 10883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5441] }]) [cert5441]

theorem cert3069007 : Nat.Prime 3069007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 10883] }]) [cert10883]

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert8287 : Nat.Prime 8287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1381] }]) [cert1381]

theorem cert3977761 : Nat.Prime 3977761 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 8287] }]) [cert8287]

theorem cert217225528211 : Nat.Prime 217225528211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 127, 3977761] }]) [cert3977761]

theorem cert3999999999949538863 : Nat.Prime 3999999999949538863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3069007, 217225528211] }]) [cert3069007, cert217225528211]

theorem cert2081 : Nat.Prime 2081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])

theorem cert1311031 : Nat.Prime 1311031 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 2081] }]) [cert2081]

theorem cert6113 : Nat.Prime 6113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 191] }])

theorem cert12227 : Nat.Prime 12227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6113] }]) [cert6113]

theorem cert889514251 : Nat.Prime 889514251 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 97, 12227] }]) [cert12227]

theorem cert3999999999949538831 : Nat.Prime 3999999999949538831 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7, 1311031, 889514251] }]) [cert1311031, cert889514251]

theorem cert57601 : Nat.Prime 57601 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert75342109 : Nat.Prime 75342109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 109, 57601] }]) [cert57601]

theorem cert31040948909 : Nat.Prime 31040948909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 75342109] }]) [cert75342109]

theorem cert163585800750431 : Nat.Prime 163585800750431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 17, 31, 31040948909] }]) [cert31040948909]

theorem cert3999999999949538813 : Nat.Prime 3999999999949538813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6113, 163585800750431] }]) [cert6113, cert163585800750431]

theorem cert2467 : Nat.Prime 2467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137] }])

theorem cert191953 : Nat.Prime 191953 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 31, 43] }])

theorem cert429211 : Nat.Prime 429211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 251] }])

theorem cert2032520325177611 : Nat.Prime 2032520325177611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2467, 191953, 429211] }]) [cert2467, cert191953, cert429211]

theorem cert12195121951065667 : Nat.Prime 12195121951065667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2032520325177611] }]) [cert2032520325177611]

theorem cert3999999999949538777 : Nat.Prime 3999999999949538777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 12195121951065667] }]) [cert12195121951065667]

theorem cert12671 : Nat.Prime 12671 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7, 181] }])

theorem cert191585521 : Nat.Prime 191585521 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 7, 12671] }]) [cert12671]

theorem cert871459694978113 : Nat.Prime 871459694978113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 149, 191585521] }]) [cert191585521]

theorem cert3999999999949538671 : Nat.Prime 3999999999949538671 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17, 871459694978113] }]) [cert871459694978113]

theorem cert15391 : Nat.Prime 15391 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 19] }])

theorem cert363439 : Nat.Prime 363439 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 61, 331] }])

theorem cert12041 : Nat.Prime 12041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 43] }])

theorem cert1180019 : Nat.Prime 1180019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 12041] }]) [cert12041]

theorem cert3999999999949538587 : Nat.Prime 3999999999949538587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 15391, 363439, 1180019] }]) [cert15391, cert363439, cert1180019]

theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])

theorem cert4691 : Nat.Prime 4691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 67] }])

theorem cert37529 : Nat.Prime 37529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4691] }]) [cert4691]

theorem cert17563573 : Nat.Prime 17563573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 37529] }]) [cert37529]

theorem cert112933774391 : Nat.Prime 112933774391 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 643, 17563573] }]) [cert17563573]

theorem cert1771479185097227 : Nat.Prime 1771479185097227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 23, 31, 112933774391] }]) [cert112933774391]

theorem cert3999999999949538567 : Nat.Prime 3999999999949538567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1129, 1771479185097227] }]) [cert1129, cert1771479185097227]

theorem cert8447 : Nat.Prime 8447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 103] }])

theorem cert302520859 : Nat.Prime 302520859 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 127, 8447] }]) [cert8447]

theorem cert7490636704025353 : Nat.Prime 7490636704025353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 271, 302520859] }]) [cert302520859]

theorem cert3999999999949538503 : Nat.Prime 3999999999949538503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 89, 7490636704025353] }]) [cert7490636704025353]

theorem cert26893 : Nat.Prime 26893 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert7906543 : Nat.Prime 7906543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 26893] }]) [cert26893]

theorem cert190921 : Nat.Prime 190921 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 37, 43] }])

theorem cert207340207 : Nat.Prime 207340207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181, 190921] }]) [cert190921]

theorem cert3999999999949538441 : Nat.Prime 3999999999949538441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 61, 7906543, 207340207] }]) [cert7906543, cert207340207]

theorem cert17923 : Nat.Prime 17923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 103] }])

theorem cert2503 : Nat.Prime 2503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 139] }])

theorem cert25031 : Nat.Prime 25031 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 2503] }]) [cert2503]

theorem cert5843 : Nat.Prime 5843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 127] }])

theorem cert22402063 : Nat.Prime 22402063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71, 5843] }]) [cert5843]

theorem cert3999999999949538363 : Nat.Prime 3999999999949538363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 199, 17923, 25031, 22402063] }]) [cert17923, cert25031, cert22402063]

theorem cert410561 : Nat.Prime 410561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1283] }]) [cert1283]

theorem cert13487 : Nat.Prime 13487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 613] }])

theorem cert4450711 : Nat.Prime 4450711 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 13487] }]) [cert13487]

theorem cert3999999999949538357 : Nat.Prime 3999999999949538357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 113, 167, 410561, 4450711] }]) [cert410561, cert4450711]

theorem cert351851 : Nat.Prime 351851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31, 227] }])

theorem cert1783 : Nat.Prime 1783 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert916463 : Nat.Prime 916463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 257, 1783] }]) [cert1783]

theorem cert22572089610911 : Nat.Prime 22572089610911 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 351851, 916463] }]) [cert351851, cert916463]

theorem cert3999999999949538311 : Nat.Prime 3999999999949538311 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 179, 22572089610911] }]) [cert22572089610911]

theorem cert2851 : Nat.Prime 2851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert632923 : Nat.Prime 632923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 2851] }]) [cert2851]

theorem cert2957 : Nat.Prime 2957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 739] }])

theorem cert41399 : Nat.Prime 41399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 2957] }]) [cert2957]

theorem cert282920767 : Nat.Prime 282920767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 67, 41399] }]) [cert41399]

theorem cert3999999999949538059 : Nat.Prime 3999999999949538059 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 73, 632923, 282920767] }]) [cert632923, cert282920767]

theorem cert2341 : Nat.Prime 2341 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert7477 : Nat.Prime 7477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 89] }])

theorem cert20269 : Nat.Prime 20269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 563] }])

theorem cert81077 : Nat.Prime 81077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 20269] }]) [cert20269]

theorem cert5513237 : Nat.Prime 5513237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 81077] }]) [cert81077]

theorem cert3999999999949538051 : Nat.Prime 3999999999949538051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 829, 2341, 7477, 5513237] }]) [cert2341, cert7477, cert5513237]

theorem cert2153 : Nat.Prime 2153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 269] }])

theorem cert25439 : Nat.Prime 25439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 23, 79] }])

theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])

theorem cert1582159 : Nat.Prime 1582159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 167, 1579] }]) [cert1579]

theorem cert346620450602213 : Nat.Prime 346620450602213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2153, 25439, 1582159] }]) [cert2153, cert25439, cert1582159]

theorem cert3999999999949538021 : Nat.Prime 3999999999949538021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 577, 346620450602213] }]) [cert346620450602213]

theorem cert1867 : Nat.Prime 1867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert1621 : Nat.Prime 1621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5] }])

theorem cert45389 : Nat.Prime 45389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1621] }]) [cert1621]

theorem cert42433 : Nat.Prime 42433 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 17] }])

theorem cert1272991 : Nat.Prime 1272991 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 42433] }]) [cert42433]

theorem cert3933542191 : Nat.Prime 3933542191 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 103, 1272991] }]) [cert1272991]

theorem cert357079093014599 : Nat.Prime 357079093014599 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 45389, 3933542191] }]) [cert45389, cert3933542191]

theorem cert3999999999949537999 : Nat.Prime 3999999999949537999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1867, 357079093014599] }]) [cert1867, cert357079093014599]

theorem cert19249 : Nat.Prime 19249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 401] }])

theorem cert461977 : Nat.Prime 461977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19249] }]) [cert19249]

theorem cert238380133 : Nat.Prime 238380133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 461977] }]) [cert461977]

theorem cert5455090963573 : Nat.Prime 5455090963573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1907, 238380133] }]) [cert1907, cert238380133]

theorem cert3999999999949537981 : Nat.Prime 3999999999949537981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 101, 5455090963573] }]) [cert5455090963573]

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert3803 : Nat.Prime 3803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901] }]) [cert1901]

theorem cert1231 : Nat.Prime 1231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert22159 : Nat.Prime 22159 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1231] }]) [cert1231]

theorem cert109952959 : Nat.Prime 109952959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 827, 22159] }]) [cert22159]

theorem cert1252144297093 : Nat.Prime 1252144297093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 73, 109952959] }]) [cert109952959]

theorem cert525900604779061 : Nat.Prime 525900604779061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 1252144297093] }]) [cert1252144297093]

theorem cert3999999999949537967 : Nat.Prime 3999999999949537967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3803, 525900604779061] }]) [cert3803, cert525900604779061]

theorem cert327311 : Nat.Prime 327311 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 71, 461] }])

end Rolled11Anchors
