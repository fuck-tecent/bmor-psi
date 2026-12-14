import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row10.Cert1
namespace Rolled10Anchors
theorem cert74771 : Nat.Prime 74771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7477] }]) [cert7477]

theorem cert149543 : Nat.Prime 149543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 74771] }]) [cert74771]

theorem cert96098404765067 : Nat.Prime 96098404765067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1399, 20879, 149543] }]) [cert1399, cert20879, cert149543]

theorem cert3999999999941148809 : Nat.Prime 3999999999941148809 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 43, 96098404765067] }]) [cert96098404765067]

theorem cert3643 : Nat.Prime 3643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 607] }])

theorem cert808747 : Nat.Prime 808747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 3643] }]) [cert3643]

theorem cert184627 : Nat.Prime 184627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 263] }])

theorem cert1107763 : Nat.Prime 1107763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 184627] }]) [cert184627]

theorem cert3573643439 : Nat.Prime 3573643439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1613, 1107763] }]) [cert1613, cert1107763]

theorem cert2472961259789 : Nat.Prime 2472961259789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 173, 3573643439] }]) [cert3573643439]

theorem cert3999999999941148767 : Nat.Prime 3999999999941148767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 808747, 2472961259789] }]) [cert808747, cert2472961259789]

theorem cert36451 : Nat.Prime 36451 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert3257 : Nat.Prime 3257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37] }])

theorem cert1042241 : Nat.Prime 1042241 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 3257] }]) [cert3257]

theorem cert292469 : Nat.Prime 292469 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 17, 23] }])

theorem cert8774071 : Nat.Prime 8774071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 292469] }]) [cert292469]

theorem cert3999999999941148733 : Nat.Prime 3999999999941148733 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 36451, 1042241, 8774071] }]) [cert36451, cert1042241, cert8774071]

theorem cert462643 : Nat.Prime 462643 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 83, 929] }])

theorem cert1850573 : Nat.Prime 1850573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 462643] }]) [cert462643]

theorem cert37011461 : Nat.Prime 37011461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1850573] }]) [cert1850573]

theorem cert1184366753 : Nat.Prime 1184366753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37011461] }]) [cert37011461]

theorem cert3999999999941148673 : Nat.Prime 3999999999941148673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 409, 1184366753] }]) [cert1184366753]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert2099 : Nat.Prime 2099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1049] }]) [cert1049]

theorem cert50377 : Nat.Prime 50377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2099] }]) [cert2099]

theorem cert10247 : Nat.Prime 10247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 47, 109] }])

theorem cert61483 : Nat.Prime 61483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 10247] }]) [cert10247]

theorem cert1266113 : Nat.Prime 1266113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 73, 271] }])

theorem cert3999999999941148661 : Nat.Prime 3999999999941148661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 50377, 61483, 1266113] }]) [cert50377, cert61483, cert1266113]

theorem cert2440649 : Nat.Prime 2440649 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 41, 1063] }]) [cert1063]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert16453 : Nat.Prime 16453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 457] }])

theorem cert1707196187 : Nat.Prime 1707196187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 1789, 16453] }]) [cert1789, cert16453]

theorem cert24999999999632179 : Nat.Prime 24999999999632179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2440649, 1707196187] }]) [cert2440649, cert1707196187]

theorem cert3999999999941148641 : Nat.Prime 3999999999941148641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 24999999999632179] }]) [cert24999999999632179]

theorem cert28663 : Nat.Prime 28663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 281] }])

theorem cert3001577 : Nat.Prime 3001577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 457, 821] }])

theorem cert24012617 : Nat.Prime 24012617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3001577] }]) [cert3001577]

theorem cert3999999999941148583 : Nat.Prime 3999999999941148583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 281, 383, 28663, 24012617] }]) [cert28663, cert24012617]

theorem cert13397 : Nat.Prime 13397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 197] }])

theorem cert29660959 : Nat.Prime 29660959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 13397] }]) [cert13397]

theorem cert4057 : Nat.Prime 4057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13] }])

theorem cert5619058597 : Nat.Prime 5619058597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 79, 487, 4057] }]) [cert4057]

theorem cert999999999985287139 : Nat.Prime 999999999985287139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29660959, 5619058597] }]) [cert29660959, cert5619058597]

theorem cert3999999999941148557 : Nat.Prime 3999999999941148557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999985287139] }]) [cert999999999985287139]

theorem cert2309 : Nat.Prime 2309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 577] }])

theorem cert20759 : Nat.Prime 20759 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 97, 107] }])

theorem cert7829 : Nat.Prime 7829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 103] }])

theorem cert14859443 : Nat.Prime 14859443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 73, 7829] }]) [cert7829]

theorem cert3999999999941148529 : Nat.Prime 3999999999941148529 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 2309, 20759, 14859443] }]) [cert2309, cert20759, cert14859443]

theorem cert29179 : Nat.Prime 29179 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 1621] }]) [cert1621]

theorem cert10243 : Nat.Prime 10243 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 569] }])

theorem cert225347 : Nat.Prime 225347 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 10243] }]) [cert10243]

theorem cert47342880813601 : Nat.Prime 47342880813601 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 29179, 225347] }]) [cert29179, cert225347]

theorem cert3999999999941148491 : Nat.Prime 3999999999941148491 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 17, 71, 47342880813601] }]) [cert47342880813601]

theorem cert51517 : Nat.Prime 51517 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 53] }])

theorem cert206069 : Nat.Prime 206069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 51517] }]) [cert51517]

theorem cert2621 : Nat.Prime 2621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 131] }])

theorem cert15727 : Nat.Prime 15727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2621] }]) [cert2621]

theorem cert629081 : Nat.Prime 629081 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 15727] }]) [cert15727]

theorem cert1258163 : Nat.Prime 1258163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 629081] }]) [cert629081]

theorem cert14954525419 : Nat.Prime 14954525419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 283, 1258163] }]) [cert1258163]

theorem cert3999999999941148479 : Nat.Prime 3999999999941148479 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 59, 206069, 14954525419] }]) [cert206069, cert14954525419]

theorem cert1993 : Nat.Prime 1993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert13337 : Nat.Prime 13337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1667] }]) [cert1667]

theorem cert77172031 : Nat.Prime 77172031 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 13, 71, 929] }])

theorem cert3999999999941148451 : Nat.Prime 3999999999941148451 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 13, 1993, 13337, 77172031] }]) [cert1993, cert13337, cert77172031]

theorem cert17191 : Nat.Prime 17191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 191] }])

theorem cert38593 : Nat.Prime 38593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67] }])

theorem cert3999999999941148349 : Nat.Prime 3999999999941148349 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 71, 617, 3823, 17191, 38593] }]) [cert3823, cert17191, cert38593]

theorem cert258721 : Nat.Prime 258721 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert9313957 : Nat.Prime 9313957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 258721] }]) [cert258721]

theorem cert159571 : Nat.Prime 159571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 197] }])

theorem cert170421829 : Nat.Prime 170421829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89, 159571] }]) [cert159571]

theorem cert14315433637 : Nat.Prime 14315433637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 170421829] }]) [cert170421829]

theorem cert3999999999941148271 : Nat.Prime 3999999999941148271 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 9313957, 14315433637] }]) [cert9313957, cert14315433637]

theorem cert1009 : Nat.Prime 1009 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7] }])

theorem cert2389 : Nat.Prime 2389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 199] }])

theorem cert43003 : Nat.Prime 43003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2389] }]) [cert2389]

theorem cert35509 : Nat.Prime 35509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 269] }])

theorem cert2485631 : Nat.Prime 2485631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 35509] }]) [cert35509]

theorem cert3999999999941148257 : Nat.Prime 3999999999941148257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 61, 1009, 43003, 2485631] }]) [cert1009, cert43003, cert2485631]

theorem cert40973 : Nat.Prime 40973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10243] }]) [cert10243]

theorem cert2339 : Nat.Prime 2339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 167] }])

theorem cert18713 : Nat.Prime 18713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2339] }]) [cert2339]

theorem cert136530049 : Nat.Prime 136530049 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19, 18713] }]) [cert18713]

theorem cert3999999999941148143 : Nat.Prime 3999999999941148143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 31, 607, 40973, 136530049] }]) [cert40973, cert136530049]

theorem cert14300709601 : Nat.Prime 14300709601 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 1237, 4817] }]) [cert1237, cert4817]

theorem cert2312138728289681 : Nat.Prime 2312138728289681 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 43, 47, 14300709601] }]) [cert14300709601]

theorem cert3999999999941148131 : Nat.Prime 3999999999941148131 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 173, 2312138728289681] }]) [cert2312138728289681]

theorem cert9437 : Nat.Prime 9437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 337] }])

theorem cert1094693 : Nat.Prime 1094693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 9437] }]) [cert9437]

theorem cert33622400803 : Nat.Prime 33622400803 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5119, 1094693] }]) [cert5119, cert1094693]

theorem cert3999999999941148113 : Nat.Prime 3999999999941148113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 101, 809, 33622400803] }]) [cert33622400803]

theorem cert13171 : Nat.Prime 13171 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 439] }])

theorem cert1387109 : Nat.Prime 1387109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 577, 601] }])

theorem cert3999999999941148089 : Nat.Prime 3999999999941148089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 139, 401, 491, 13171, 1387109] }]) [cert13171, cert1387109]

theorem cert1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])

theorem cert12945697717 : Nat.Prime 12945697717 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 167, 733, 1259] }]) [cert1259]

theorem cert51782790869 : Nat.Prime 51782790869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 12945697717] }]) [cert12945697717]

theorem cert3999999999941148061 : Nat.Prime 3999999999941148061 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 11, 13, 3001, 51782790869] }]) [cert3001, cert51782790869]

theorem cert860753 : Nat.Prime 860753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 2339] }]) [cert2339]

theorem cert1289713 : Nat.Prime 1289713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 97, 277] }])

theorem cert58088673521 : Nat.Prime 58088673521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 563, 1289713] }]) [cert1289713]

theorem cert1161773470421 : Nat.Prime 1161773470421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 58088673521] }]) [cert58088673521]

theorem cert3999999999941148053 : Nat.Prime 3999999999941148053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 860753, 1161773470421] }]) [cert860753, cert1161773470421]

theorem cert11731 : Nat.Prime 11731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 23] }])

theorem cert2293 : Nat.Prime 2293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 191] }])

theorem cert3315679 : Nat.Prime 3315679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241, 2293] }]) [cert2293]

theorem cert92839013 : Nat.Prime 92839013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 3315679] }]) [cert3315679]

theorem cert720980533514987 : Nat.Prime 720980533514987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 331, 11731, 92839013] }]) [cert11731, cert92839013]

theorem cert27397260273569507 : Nat.Prime 27397260273569507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 720980533514987] }]) [cert720980533514987]

theorem cert3999999999941148023 : Nat.Prime 3999999999941148023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 73, 27397260273569507] }]) [cert27397260273569507]

theorem cert1427 : Nat.Prime 1427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31] }])

theorem cert8563 : Nat.Prime 8563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1427] }]) [cert1427]

theorem cert34253 : Nat.Prime 34253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8563] }]) [cert8563]

theorem cert2579 : Nat.Prime 2579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1289] }]) [cert1289]

theorem cert3329 : Nat.Prime 3329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13] }])

theorem cert3941537 : Nat.Prime 3941537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 3329] }]) [cert3329]

theorem cert162643582769 : Nat.Prime 162643582769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2579, 3941537] }]) [cert2579, cert3941537]

theorem cert3999999999941147927 : Nat.Prime 3999999999941147927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 359, 34253, 162643582769] }]) [cert34253, cert162643582769]

theorem cert89977 : Nat.Prime 89977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 163] }])

theorem cert2081 : Nat.Prime 2081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])

theorem cert26199791 : Nat.Prime 26199791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 1259, 2081] }]) [cert1259, cert2081]

theorem cert14671882961 : Nat.Prime 14671882961 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 26199791] }]) [cert26199791]

theorem cert3999999999941147911 : Nat.Prime 3999999999941147911 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 101, 89977, 14671882961] }]) [cert89977, cert14671882961]

theorem cert4639 : Nat.Prime 4639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 773] }])

theorem cert8999 : Nat.Prime 8999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 409] }])

theorem cert179981 : Nat.Prime 179981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 8999] }]) [cert8999]

theorem cert1079887 : Nat.Prime 1079887 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 179981] }]) [cert179981]

theorem cert1966669 : Nat.Prime 1966669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 47, 317] }])

theorem cert3999999999941147903 : Nat.Prime 3999999999941147903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 29, 4639, 1079887, 1966669] }]) [cert4639, cert1079887, cert1966669]

theorem cert4339 : Nat.Prime 4339 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 241] }])

theorem cert52069 : Nat.Prime 52069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4339] }]) [cert4339]

theorem cert208277 : Nat.Prime 208277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 52069] }]) [cert52069]

theorem cert252848279 : Nat.Prime 252848279 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 607, 208277] }]) [cert208277]

theorem cert5279 : Nat.Prime 5279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 13, 29] }])

theorem cert10559 : Nat.Prime 10559 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 5279] }]) [cert5279]

theorem cert1034783 : Nat.Prime 1034783 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 10559] }]) [cert10559]

theorem cert14486963 : Nat.Prime 14486963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1034783] }]) [cert1034783]

theorem cert7909881799 : Nat.Prime 7909881799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 14486963] }]) [cert14486963]

theorem cert3999999999941147843 : Nat.Prime 3999999999941147843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 252848279, 7909881799] }]) [cert252848279, cert7909881799]

theorem cert1205549 : Nat.Prime 1205549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 163] }])

theorem cert16880293 : Nat.Prime 16880293 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 13, 1093] }]) [cert1093]

theorem cert5266651417 : Nat.Prime 5266651417 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 16880293] }]) [cert16880293]

theorem cert3999999999941147791 : Nat.Prime 3999999999941147791 := by
  primality (cert := .witnesses [.lucas { root := 30, primeFactors := [2, 3, 5, 7, 1205549, 5266651417] }]) [cert1205549, cert5266651417]

theorem cert33797 : Nat.Prime 33797 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 71] }])

theorem cert54787 : Nat.Prime 54787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 397] }])

theorem cert25922907347 : Nat.Prime 25922907347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 33797, 54787] }]) [cert33797, cert54787]

theorem cert373134328352719 : Nat.Prime 373134328352719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2399, 25922907347] }]) [cert2399, cert25922907347]

theorem cert3999999999941147681 : Nat.Prime 3999999999941147681 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 67, 373134328352719] }]) [cert373134328352719]

theorem cert10771 : Nat.Prime 10771 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 359] }])

theorem cert18332243 : Nat.Prime 18332243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 37, 10771] }]) [cert10771]

theorem cert36664487 : Nat.Prime 36664487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 18332243] }]) [cert18332243]

theorem cert72449026313 : Nat.Prime 72449026313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 19, 36664487] }]) [cert36664487]

theorem cert3999999999941147617 : Nat.Prime 3999999999941147617 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 223, 2579, 72449026313] }]) [cert2579, cert72449026313]

theorem cert923141 : Nat.Prime 923141 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 101, 457] }])

theorem cert2898286098473 : Nat.Prime 2898286098473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 113, 151, 923141] }]) [cert923141]

theorem cert3999999999941147599 : Nat.Prime 3999999999941147599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 1901, 2898286098473] }]) [cert1901, cert2898286098473]

theorem cert3313 : Nat.Prime 3313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23] }])

theorem cert2716661 : Nat.Prime 2716661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 3313] }]) [cert3313]

theorem cert21124759 : Nat.Prime 21124759 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 79, 1087] }]) [cert1087]

theorem cert211247591 : Nat.Prime 211247591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 21124759] }]) [cert21124759]

theorem cert3999999999941147471 : Nat.Prime 3999999999941147471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 17, 41, 2716661, 211247591] }]) [cert2716661, cert211247591]

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert88785127 : Nat.Prime 88785127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 1201] }]) [cert1201]

theorem cert1753 : Nat.Prime 1753 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 73] }])

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert7508765141 : Nat.Prime 7508765141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 79, 1753, 2711] }]) [cert1753, cert2711]

theorem cert3999999999941147443 : Nat.Prime 3999999999941147443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 88785127, 7508765141] }]) [cert88785127, cert7508765141]

theorem cert4651162790629241 : Nat.Prime 4651162790629241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47, 173, 14300709601] }]) [cert14300709601]

theorem cert3999999999941147261 : Nat.Prime 3999999999941147261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 4651162790629241] }]) [cert4651162790629241]

theorem cert2857 : Nat.Prime 2857 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 17] }])

theorem cert28571 : Nat.Prime 28571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2857] }]) [cert2857]

theorem cert826957 : Nat.Prime 826957 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 19, 31] }])

theorem cert252525252521537 : Nat.Prime 252525252521537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 167, 28571, 826957] }]) [cert28571, cert826957]

theorem cert11111111110947629 : Nat.Prime 11111111110947629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 252525252521537] }]) [cert252525252521537]

theorem cert3999999999941146441 : Nat.Prime 3999999999941146441 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11111111110947629] }]) [cert11111111110947629]

theorem cert6037 : Nat.Prime 6037 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 503] }])

theorem cert25621 : Nat.Prime 25621 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 61] }])

theorem cert12992614069 : Nat.Prime 12992614069 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 6037, 25621] }]) [cert6037, cert25621]

theorem cert3999999999941146319 : Nat.Prime 3999999999941146319 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 13, 19, 137, 4549, 12992614069] }]) [cert4549, cert12992614069]

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert3701 : Nat.Prime 3701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37] }])

theorem cert336561539 : Nat.Prime 336561539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 1109, 3701] }]) [cert1109, cert3701]

theorem cert19477 : Nat.Prime 19477 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 541] }])

theorem cert350587 : Nat.Prime 350587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19477] }]) [cert19477]

theorem cert5942449651 : Nat.Prime 5942449651 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 113, 350587] }]) [cert350587]

theorem cert3999999999941145779 : Nat.Prime 3999999999941145779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 336561539, 5942449651] }]) [cert336561539, cert5942449651]

end Rolled10Anchors
