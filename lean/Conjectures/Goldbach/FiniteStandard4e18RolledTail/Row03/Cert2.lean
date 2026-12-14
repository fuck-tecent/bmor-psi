import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row03.Cert1
namespace Rolled03Anchors
theorem cert14173 : Nat.Prime 14173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1181] }]) [cert1181]

theorem cert226769 : Nat.Prime 226769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 14173] }]) [cert14173]

theorem cert114743 : Nat.Prime 114743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 103, 557] }])

theorem cert1606403 : Nat.Prime 1606403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 114743] }]) [cert114743]

theorem cert2185694411443 : Nat.Prime 2185694411443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 226769, 1606403] }]) [cert226769, cert1606403]

theorem cert3999999999882428327 : Nat.Prime 3999999999882428327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 915041, 2185694411443] }]) [cert915041, cert2185694411443]

theorem cert16189 : Nat.Prime 16189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 71] }])

theorem cert11558947 : Nat.Prime 11558947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 16189] }]) [cert16189]

theorem cert5737 : Nat.Prime 5737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 239] }])

theorem cert91393 : Nat.Prime 91393 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 7, 17] }])

theorem cert5243216411 : Nat.Prime 5243216411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 5737, 91393] }]) [cert5737, cert91393]

theorem cert3999999999882428323 : Nat.Prime 3999999999882428323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 11558947, 5243216411] }]) [cert11558947, cert5243216411]

theorem cert2731 : Nat.Prime 2731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] }])

theorem cert67477549 : Nat.Prime 67477549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 71, 2731] }]) [cert2731]

theorem cert2237 : Nat.Prime 2237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43] }])

theorem cert3977387 : Nat.Prime 3977387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 127, 2237] }]) [cert2237]

theorem cert1646638219 : Nat.Prime 1646638219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 3977387] }]) [cert3977387]

theorem cert3999999999882428317 : Nat.Prime 3999999999882428317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67477549, 1646638219] }]) [cert67477549, cert1646638219]

theorem cert2113 : Nat.Prime 2113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])

theorem cert38903 : Nat.Prime 38903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 367] }])

theorem cert49201 : Nat.Prime 49201 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 41] }])

theorem cert2853659 : Nat.Prime 2853659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 49201] }]) [cert49201]

theorem cert279658583 : Nat.Prime 279658583 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 2853659] }]) [cert2853659]

theorem cert3999999999882428239 : Nat.Prime 3999999999882428239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 2113, 38903, 279658583] }]) [cert2113, cert38903, cert279658583]

theorem cert1601 : Nat.Prime 1601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert5009 : Nat.Prime 5009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 313] }])

theorem cert202650465431 : Nat.Prime 202650465431 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 19, 1601, 5009] }]) [cert1601, cert5009]

theorem cert405300930863 : Nat.Prime 405300930863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 202650465431] }]) [cert202650465431]

theorem cert3999999999882428231 : Nat.Prime 3999999999882428231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 89, 853, 405300930863] }]) [cert405300930863]

theorem cert1997 : Nat.Prime 1997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 499] }])

theorem cert34297 : Nat.Prime 34297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1429] }]) [cert1429]

theorem cert205783 : Nat.Prime 205783 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 34297] }]) [cert34297]

theorem cert4212789577 : Nat.Prime 4212789577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 853, 205783] }]) [cert205783]

theorem cert3999999999882428203 : Nat.Prime 3999999999882428203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 109, 727, 1997, 4212789577] }]) [cert1997, cert4212789577]

theorem cert7177 : Nat.Prime 7177 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 23] }])

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert2647 : Nat.Prime 2647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7] }])

theorem cert95096123 : Nat.Prime 95096123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 23, 71, 2647] }]) [cert2647]

theorem cert92889322369663 : Nat.Prime 92889322369663 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 13, 1789, 95096123] }]) [cert1789, cert95096123]

theorem cert3999999999882428107 : Nat.Prime 3999999999882428107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7177, 92889322369663] }]) [cert7177, cert92889322369663]

theorem cert5303 : Nat.Prime 5303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 241] }])

theorem cert10607 : Nat.Prime 10607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5303] }]) [cert5303]

theorem cert3776093 : Nat.Prime 3776093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 89, 10607] }]) [cert10607]

theorem cert586433 : Nat.Prime 586433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 17] }])

theorem cert1172867 : Nat.Prime 1172867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 586433] }]) [cert586433]

theorem cert689645797 : Nat.Prime 689645797 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 1172867] }]) [cert1172867]

theorem cert44137331009 : Nat.Prime 44137331009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 689645797] }]) [cert689645797]

theorem cert3999999999882428089 : Nat.Prime 3999999999882428089 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 3776093, 44137331009] }]) [cert3776093, cert44137331009]

theorem cert32377 : Nat.Prime 32377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 71] }])

theorem cert129509 : Nat.Prime 129509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 32377] }]) [cert32377]

theorem cert53093 : Nat.Prime 53093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 1021] }]) [cert1021]

theorem cert700296671 : Nat.Prime 700296671 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 1319, 53093] }]) [cert1319, cert53093]

theorem cert3999999999882428057 : Nat.Prime 3999999999882428057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 149, 129509, 700296671] }]) [cert129509, cert700296671]

theorem cert93053 : Nat.Prime 93053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 541] }])

theorem cert16749541 : Nat.Prime 16749541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 93053] }]) [cert93053]

theorem cert52609 : Nat.Prime 52609 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 137] }])

theorem cert210437 : Nat.Prime 210437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 52609] }]) [cert52609]

theorem cert1262623 : Nat.Prime 1262623 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 210437] }]) [cert210437]

theorem cert2436862391 : Nat.Prime 2436862391 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 193, 1262623] }]) [cert1262623]

theorem cert3999999999882428039 : Nat.Prime 3999999999882428039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 16749541, 2436862391] }]) [cert16749541, cert2436862391]

theorem cert16339 : Nat.Prime 16339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 389] }])

theorem cert6437567 : Nat.Prime 6437567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 197, 16339] }]) [cert16339]

theorem cert2393 : Nat.Prime 2393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23] }])

theorem cert89842793 : Nat.Prime 89842793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 19, 2393] }]) [cert2393]

theorem cert3999999999882427997 : Nat.Prime 3999999999882427997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 19, 6437567, 89842793] }]) [cert6437567, cert89842793]

theorem cert4463 : Nat.Prime 4463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 97] }])

theorem cert401671 : Nat.Prime 401671 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 4463] }]) [cert4463]

theorem cert321449 : Nat.Prime 321449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 1747] }]) [cert1747]

theorem cert642899 : Nat.Prime 642899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 321449] }]) [cert321449]

theorem cert2581639 : Nat.Prime 2581639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 37, 401] }])

theorem cert3999999999882427987 : Nat.Prime 3999999999882427987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 401671, 642899, 2581639] }]) [cert401671, cert642899, cert2581639]

theorem cert3547 : Nat.Prime 3547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 197] }])

theorem cert21283 : Nat.Prime 21283 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 3547] }]) [cert3547]

theorem cert211169927 : Nat.Prime 211169927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 41, 21283] }]) [cert21283]

theorem cert3999999999882427949 : Nat.Prime 3999999999882427949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 61, 163, 1493, 211169927] }]) [cert1493, cert211169927]

theorem cert357583 : Nat.Prime 357583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 61, 977] }])

theorem cert1589098853 : Nat.Prime 1589098853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 101, 357583] }]) [cert357583]

theorem cert184335466949 : Nat.Prime 184335466949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 1589098853] }]) [cert1589098853]

theorem cert368670933899 : Nat.Prime 368670933899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 184335466949] }]) [cert184335466949]

theorem cert3999999999882427817 : Nat.Prime 3999999999882427817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 139, 887, 368670933899] }]) [cert368670933899]

theorem cert10163 : Nat.Prime 10163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5081] }]) [cert5081]

theorem cert7134427 : Nat.Prime 7134427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 10163] }]) [cert10163]

theorem cert4691 : Nat.Prime 4691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 67] }])

theorem cert4700383 : Nat.Prime 4700383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 167, 4691] }]) [cert4691]

theorem cert28202299 : Nat.Prime 28202299 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4700383] }]) [cert4700383]

theorem cert28033085207 : Nat.Prime 28033085207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 71, 28202299] }]) [cert28202299]

theorem cert3999999999882427781 : Nat.Prime 3999999999882427781 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7134427, 28033085207] }]) [cert7134427, cert28033085207]

theorem cert5651 : Nat.Prime 5651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 113] }])

theorem cert12183557 : Nat.Prime 12183557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 5651] }]) [cert5651]

theorem cert10006404098329 : Nat.Prime 10006404098329 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 17, 61, 12183557] }]) [cert12183557]

theorem cert3999999999882427777 : Nat.Prime 3999999999882427777 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 347, 10006404098329] }]) [cert10006404098329]

theorem cert6997 : Nat.Prime 6997 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 53] }])

theorem cert251893 : Nat.Prime 251893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6997] }]) [cert6997]

theorem cert236779421 : Nat.Prime 236779421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 251893] }]) [cert251893]

theorem cert11838971051 : Nat.Prime 11838971051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 236779421] }]) [cert236779421]

theorem cert7407407407189681 : Nat.Prime 7407407407189681 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 79, 11838971051] }]) [cert11838971051]

theorem cert666666666647071291 : Nat.Prime 666666666647071291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7407407407189681] }]) [cert7407407407189681]

theorem cert3999999999882427747 : Nat.Prime 3999999999882427747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 666666666647071291] }]) [cert666666666647071291]

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert8423 : Nat.Prime 8423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4211] }]) [cert4211]

theorem cert345193 : Nat.Prime 345193 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 757] }])

theorem cert2071159 : Nat.Prime 2071159 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 345193] }]) [cert345193]

theorem cert10836303889 : Nat.Prime 10836303889 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 109, 2071159] }]) [cert2071159]

theorem cert3999999999882427729 : Nat.Prime 3999999999882427729 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 83, 8423, 10836303889] }]) [cert8423, cert10836303889]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert12157 : Nat.Prime 12157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert121571 : Nat.Prime 121571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 12157] }]) [cert12157]

theorem cert55066717 : Nat.Prime 55066717 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 181, 313] }])

theorem cert685470493217 : Nat.Prime 685470493217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 389, 55066717] }]) [cert55066717]

theorem cert3999999999882427537 : Nat.Prime 3999999999882427537 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 121571, 685470493217] }]) [cert121571, cert685470493217]

theorem cert50123 : Nat.Prime 50123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 1319] }]) [cert1319]

theorem cert4603 : Nat.Prime 4603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 59] }])

theorem cert4733 : Nat.Prime 4733 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13] }])

theorem cert13768751369 : Nat.Prime 13768751369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 79, 4603, 4733] }]) [cert4603, cert4733]

theorem cert27537502739 : Nat.Prime 27537502739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13768751369] }]) [cert13768751369]

theorem cert3999999999882427507 : Nat.Prime 3999999999882427507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 50123, 27537502739] }]) [cert50123, cert27537502739]

theorem cert1759 : Nat.Prime 1759 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 293] }])

theorem cert28631 : Nat.Prime 28631 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7, 409] }])

theorem cert100723859 : Nat.Prime 100723859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1759, 28631] }]) [cert1759, cert28631]

theorem cert18899 : Nat.Prime 18899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 859] }])

theorem cert37799 : Nat.Prime 37799 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 18899] }]) [cert18899]

theorem cert91927169 : Nat.Prime 91927169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 37799] }]) [cert37799]

theorem cert183854339 : Nat.Prime 183854339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 91927169] }]) [cert91927169]

theorem cert3999999999882427417 : Nat.Prime 3999999999882427417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 100723859, 183854339] }]) [cert100723859, cert183854339]

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]

theorem cert4079 : Nat.Prime 4079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2039] }]) [cert2039]

theorem cert844083787 : Nat.Prime 844083787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 13, 379, 4079] }]) [cert4079]

theorem cert4632331823057 : Nat.Prime 4632331823057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 844083787] }]) [cert844083787]

theorem cert3999999999882427273 : Nat.Prime 3999999999882427273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 179, 4632331823057] }]) [cert4632331823057]

theorem cert19333 : Nat.Prime 19333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 179] }])

theorem cert80850607 : Nat.Prime 80850607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 41, 19333] }]) [cert19333]

theorem cert485103643 : Nat.Prime 485103643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 80850607] }]) [cert80850607]

theorem cert123823675083037 : Nat.Prime 123823675083037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89, 239, 485103643] }]) [cert485103643]

theorem cert3999999999882427249 : Nat.Prime 3999999999882427249 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 673, 123823675083037] }]) [cert123823675083037]

theorem cert1399 : Nat.Prime 1399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 233] }])

theorem cert131507 : Nat.Prime 131507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 1399] }]) [cert1399]

theorem cert8076633913 : Nat.Prime 8076633913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 853, 131507] }]) [cert131507]

theorem cert3999999999882427139 : Nat.Prime 3999999999882427139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 23, 47, 67, 263, 8076633913] }]) [cert8076633913]

theorem cert16699 : Nat.Prime 16699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 23] }])

theorem cert66797 : Nat.Prime 66797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 16699] }]) [cert16699]

theorem cert1335941 : Nat.Prime 1335941 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 66797] }]) [cert66797]

theorem cert15101 : Nat.Prime 15101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 151] }])

theorem cert30203 : Nat.Prime 30203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 15101] }]) [cert15101]

theorem cert7716866501 : Nat.Prime 7716866501 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 73, 30203] }]) [cert30203]

theorem cert3999999999882427109 : Nat.Prime 3999999999882427109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 97, 1335941, 7716866501] }]) [cert1335941, cert7716866501]

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert3173069 : Nat.Prime 3173069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 563, 1409] }]) [cert1409]

theorem cert1279 : Nat.Prime 1279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71] }])

theorem cert2918076871 : Nat.Prime 2918076871 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 59, 1279, 1289] }]) [cert1279, cert1289]

theorem cert3999999999882426769 : Nat.Prime 3999999999882426769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 3173069, 2918076871] }]) [cert3173069, cert2918076871]

end Rolled03Anchors
