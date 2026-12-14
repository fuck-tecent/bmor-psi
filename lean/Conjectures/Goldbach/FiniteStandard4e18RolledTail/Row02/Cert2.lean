import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row02.Cert1
namespace Rolled02Anchors
theorem cert1577107123 : Nat.Prime 1577107123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 101, 136973] }]) [cert136973]

theorem cert3999999999874040051 : Nat.Prime 3999999999874040051 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 5, 7, 23, 315067, 1577107123] }]) [cert315067, cert1577107123]

theorem cert3769 : Nat.Prime 3769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 157] }])

theorem cert10711 : Nat.Prime 10711 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 17] }])

theorem cert294016951 : Nat.Prime 294016951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61, 10711] }]) [cert10711]

theorem cert356824264038719 : Nat.Prime 356824264038719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 23, 3769, 294016951] }]) [cert3769, cert294016951]

theorem cert3999999999874039991 : Nat.Prime 3999999999874039991 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 19, 59, 356824264038719] }]) [cert356824264038719]

theorem cert3167 : Nat.Prime 3167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1583] }]) [cert1583]

theorem cert6269 : Nat.Prime 6269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1567] }]) [cert1567]

theorem cert12539 : Nat.Prime 12539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6269] }]) [cert6269]

theorem cert35423 : Nat.Prime 35423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 89, 199] }])

theorem cert6446987 : Nat.Prime 6446987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 35423] }]) [cert35423]

theorem cert541546909 : Nat.Prime 541546909 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 6446987] }]) [cert6446987]

theorem cert3999999999874039963 : Nat.Prime 3999999999874039963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 3167, 12539, 541546909] }]) [cert3167, cert12539, cert541546909]

theorem cert54521 : Nat.Prime 54521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29, 47] }])

theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])

theorem cert63697 : Nat.Prime 63697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1327] }]) [cert1327]

theorem cert84080041 : Nat.Prime 84080041 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 11, 63697] }]) [cert63697]

theorem cert3999999999874039937 : Nat.Prime 3999999999874039937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 401, 54521, 84080041] }]) [cert54521, cert84080041]

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert49199 : Nat.Prime 49199 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 17, 1447] }]) [cert1447]

theorem cert74782481 : Nat.Prime 74782481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 49199] }]) [cert49199]

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert10331 : Nat.Prime 10331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1033] }]) [cert1033]

theorem cert275713729 : Nat.Prime 275713729 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 139, 10331] }]) [cert10331]

theorem cert3999999999874039907 : Nat.Prime 3999999999874039907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 97, 74782481, 275713729] }]) [cert74782481, cert275713729]

theorem cert14197 : Nat.Prime 14197 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 13] }])

theorem cert4289 : Nat.Prime 4289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 67] }])

theorem cert30932269 : Nat.Prime 30932269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 601, 4289] }]) [cert4289]

theorem cert3999999999874039801 : Nat.Prime 3999999999874039801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 19, 47, 14197, 30932269] }]) [cert14197, cert30932269]

theorem cert1747 : Nat.Prime 1747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97] }])

theorem cert13693 : Nat.Prime 13693 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 163] }])

theorem cert18869 : Nat.Prime 18869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 89] }])

theorem cert248089613 : Nat.Prime 248089613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 173, 18869] }]) [cert18869]

theorem cert3999999999874039703 : Nat.Prime 3999999999874039703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 337, 1747, 13693, 248089613] }]) [cert1747, cert13693, cert248089613]

theorem cert11071 : Nat.Prime 11071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert372286001 : Nat.Prime 372286001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 97, 101] }])

theorem cert3999999999874039643 : Nat.Prime 3999999999874039643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 163, 229, 11071, 372286001] }]) [cert11071, cert372286001]

theorem cert62533 : Nat.Prime 62533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 193] }])

theorem cert159589 : Nat.Prime 159589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 31] }])

theorem cert35993 : Nat.Prime 35993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 409] }])

theorem cert863833 : Nat.Prime 863833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 35993] }]) [cert35993]

theorem cert200409257 : Nat.Prime 200409257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 863833] }]) [cert863833]

theorem cert3999999999874039619 : Nat.Prime 3999999999874039619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 62533, 159589, 200409257] }]) [cert62533, cert159589, cert200409257]

theorem cert5051 : Nat.Prime 5051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 101] }])

theorem cert10103 : Nat.Prime 10103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5051] }]) [cert5051]

theorem cert10861169533 : Nat.Prime 10861169533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 887, 10103] }]) [cert10103]

theorem cert948766603385683 : Nat.Prime 948766603385683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 211, 10861169533] }]) [cert10861169533]

theorem cert3999999999874039529 : Nat.Prime 3999999999874039529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 31, 948766603385683] }]) [cert948766603385683]

theorem cert1699 : Nat.Prime 1699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 283] }])

theorem cert76561 : Nat.Prime 76561 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 11, 29] }])

theorem cert354069972359 : Nat.Prime 354069972359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 1361, 1699, 76561] }]) [cert1361, cert1699, cert76561]

theorem cert3999999999874039519 : Nat.Prime 3999999999874039519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 47, 59, 97, 354069972359] }]) [cert354069972359]

theorem cert4253 : Nat.Prime 4253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1063] }]) [cert1063]

theorem cert95813 : Nat.Prime 95813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1409] }]) [cert1409]

theorem cert103171630027 : Nat.Prime 103171630027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 197, 911, 95813] }]) [cert95813]

theorem cert3999999999874039397 : Nat.Prime 3999999999874039397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 53, 4253, 103171630027] }]) [cert4253, cert103171630027]

theorem cert22531 : Nat.Prime 22531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 751] }])

theorem cert62681243 : Nat.Prime 62681243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 107, 22531] }]) [cert22531]

theorem cert297485179279 : Nat.Prime 297485179279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 113, 62681243] }]) [cert62681243]

theorem cert3999999999874039393 : Nat.Prime 3999999999874039393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 17, 107, 297485179279] }]) [cert297485179279]

theorem cert1217 : Nat.Prime 1217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19] }])

theorem cert7369 : Nat.Prime 7369 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 307] }])

theorem cert471617 : Nat.Prime 471617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7369] }]) [cert7369]

theorem cert16070820893 : Nat.Prime 16070820893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1217, 471617] }]) [cert1217, cert471617]

theorem cert2153489999663 : Nat.Prime 2153489999663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 16070820893] }]) [cert16070820893]

theorem cert3999999999874039351 : Nat.Prime 3999999999874039351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 29, 61, 2153489999663] }]) [cert2153489999663]

theorem cert319391 : Nat.Prime 319391 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 19, 41] }])

theorem cert50463779 : Nat.Prime 50463779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 319391] }]) [cert319391]

theorem cert2467 : Nat.Prime 2467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137] }])

theorem cert1258171 : Nat.Prime 1258171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 2467] }]) [cert2467]

theorem cert314542751 : Nat.Prime 314542751 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 5, 1258171] }]) [cert1258171]

theorem cert3999999999874039309 : Nat.Prime 3999999999874039309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 50463779, 314542751] }]) [cert50463779, cert314542751]

theorem cert6781 : Nat.Prime 6781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 113] }])

theorem cert81373 : Nat.Prime 81373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6781] }]) [cert6781]

theorem cert6184349 : Nat.Prime 6184349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 81373] }]) [cert81373]

theorem cert1936678364143 : Nat.Prime 1936678364143 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 41, 67, 6184349] }]) [cert6184349]

theorem cert95238095235096169 : Nat.Prime 95238095235096169 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 683, 1936678364143] }]) [cert1936678364143]

theorem cert3999999999874039099 : Nat.Prime 3999999999874039099 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 95238095235096169] }]) [cert95238095235096169]

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert9419 : Nat.Prime 9419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 277] }])

theorem cert18839 : Nat.Prime 18839 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 9419] }]) [cert9419]

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert5189 : Nat.Prime 5189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1297] }]) [cert1297]

theorem cert41513 : Nat.Prime 41513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5189] }]) [cert5189]

theorem cert44946125101 : Nat.Prime 44946125101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 401, 41513] }]) [cert41513]

theorem cert3999999999874039037 : Nat.Prime 3999999999874039037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1181, 18839, 44946125101] }]) [cert1181, cert18839, cert44946125101]

theorem cert4861 : Nat.Prime 4861 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert5323 : Nat.Prime 5323 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 887] }])

theorem cert36909902925793 : Nat.Prime 36909902925793 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 127, 4861, 5323] }]) [cert4861, cert5323]

theorem cert3999999999874038997 : Nat.Prime 3999999999874038997 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 821, 36909902925793] }]) [cert36909902925793]

theorem cert10061 : Nat.Prime 10061 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 503] }])

theorem cert1301 : Nat.Prime 1301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13] }])

theorem cert33827 : Nat.Prime 33827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 1301] }]) [cert1301]

theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert602233 : Nat.Prime 602233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 1091] }]) [cert1091]

theorem cert3999999999874038917 : Nat.Prime 3999999999874038917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 41, 10061, 33827, 602233] }]) [cert10061, cert33827, cert602233]

theorem cert1249 : Nat.Prime 1249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13] }])

theorem cert22483 : Nat.Prime 22483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1249] }]) [cert1249]

theorem cert224831 : Nat.Prime 224831 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 22483] }]) [cert22483]

theorem cert1798649 : Nat.Prime 1798649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 224831] }]) [cert224831]

theorem cert43156784107 : Nat.Prime 43156784107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 43, 1798649] }]) [cert1798649]

theorem cert39013732832729 : Nat.Prime 39013732832729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113, 43156784107] }]) [cert43156784107]

theorem cert3999999999874038913 : Nat.Prime 3999999999874038913 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 89, 39013732832729] }]) [cert39013732832729]

theorem cert1709 : Nat.Prime 1709 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])

theorem cert526373 : Nat.Prime 526373 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 1709] }]) [cert1709]

theorem cert222129407 : Nat.Prime 222129407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 211, 526373] }]) [cert526373]

theorem cert3109811699 : Nat.Prime 3109811699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 222129407] }]) [cert222129407]

theorem cert999999999968509723 : Nat.Prime 999999999968509723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 13, 19, 139, 223, 3109811699] }]) [cert3109811699]

theorem cert3999999999874038893 : Nat.Prime 3999999999874038893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999968509723] }]) [cert999999999968509723]

theorem cert846949 : Nat.Prime 846949 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 163, 433] }])

theorem cert2203 : Nat.Prime 2203 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367] }])

theorem cert22031 : Nat.Prime 22031 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 2203] }]) [cert2203]

theorem cert7710851 : Nat.Prime 7710851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 22031] }]) [cert22031]

theorem cert3999999999874038709 : Nat.Prime 3999999999874038709 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 43, 1187, 846949, 7710851] }]) [cert1187, cert846949, cert7710851]

theorem cert72481 : Nat.Prime 72481 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 151] }])

theorem cert421891 : Nat.Prime 421891 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 41] }])

theorem cert13763 : Nat.Prime 13763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 983] }])

theorem cert27527 : Nat.Prime 27527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13763] }]) [cert13763]

theorem cert1816783 : Nat.Prime 1816783 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 27527] }]) [cert27527]

theorem cert3999999999874038697 : Nat.Prime 3999999999874038697 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 72481, 421891, 1816783] }]) [cert72481, cert421891, cert1816783]

theorem cert364762751 : Nat.Prime 364762751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 23, 73, 79] }])

theorem cert606060606041521 : Nat.Prime 606060606041521 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 7, 23, 43, 364762751] }]) [cert364762751]

theorem cert333333333322836551 : Nat.Prime 333333333322836551 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 606060606041521] }]) [cert606060606041521]

theorem cert3999999999874038613 : Nat.Prime 3999999999874038613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 333333333322836551] }]) [cert333333333322836551]

theorem cert62201 : Nat.Prime 62201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 311] }])

theorem cert12743 : Nat.Prime 12743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 277] }])

theorem cert178403 : Nat.Prime 178403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 12743] }]) [cert12743]

theorem cert3112061933 : Nat.Prime 3112061933 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 89, 178403] }]) [cert178403]

theorem cert43568867063 : Nat.Prime 43568867063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 3112061933] }]) [cert3112061933]

theorem cert222222222215224367 : Nat.Prime 222222222215224367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 62201, 43568867063] }]) [cert62201, cert43568867063]

theorem cert3999999999874038607 : Nat.Prime 3999999999874038607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 222222222215224367] }]) [cert222222222215224367]

theorem cert65699 : Nat.Prime 65699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 307] }])

theorem cert134025961 : Nat.Prime 134025961 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 65699] }]) [cert65699]

theorem cert497416069 : Nat.Prime 497416069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13817113] }]) [cert13817113]

theorem cert3999999999874038541 : Nat.Prime 3999999999874038541 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 134025961, 497416069] }]) [cert134025961, cert497416069]

theorem cert42227 : Nat.Prime 42227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 491] }])

theorem cert5827 : Nat.Prime 5827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 971] }])

theorem cert58271 : Nat.Prime 58271 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 5827] }]) [cert5827]

theorem cert177389743621 : Nat.Prime 177389743621 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 113, 449, 58271] }]) [cert58271]

theorem cert3999999999874038379 : Nat.Prime 3999999999874038379 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 89, 42227, 177389743621] }]) [cert42227, cert177389743621]

theorem cert7549 : Nat.Prime 7549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 37] }])

theorem cert8741743 : Nat.Prime 8741743 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 193, 7549] }]) [cert7549]

theorem cert3433 : Nat.Prime 3433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 13] }])

theorem cert20599 : Nat.Prime 20599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3433] }]) [cert3433]

theorem cert3177601741 : Nat.Prime 3177601741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 857, 20599] }]) [cert20599]

theorem cert38131220893 : Nat.Prime 38131220893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3177601741] }]) [cert3177601741]

theorem cert3999999999874037989 : Nat.Prime 3999999999874037989 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 8741743, 38131220893] }]) [cert8741743, cert38131220893]

theorem cert3643 : Nat.Prime 3643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 607] }])

theorem cert4649 : Nat.Prime 4649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 83] }])

theorem cert46489 : Nat.Prime 46489 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 13, 149] }])

theorem cert468609121 : Nat.Prime 468609121 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 46489] }]) [cert46489]

theorem cert4357127607059 : Nat.Prime 4357127607059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4649, 468609121] }]) [cert4649, cert468609121]

theorem cert182999359496479 : Nat.Prime 182999359496479 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 4357127607059] }]) [cert4357127607059]

theorem cert3999999999874037983 : Nat.Prime 3999999999874037983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3643, 182999359496479] }]) [cert3643, cert182999359496479]

theorem cert731851 : Nat.Prime 731851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17, 41] }])

theorem cert4489297 : Nat.Prime 4489297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 31, 431] }])

theorem cert610544393 : Nat.Prime 610544393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 4489297] }]) [cert4489297]

theorem cert3999999999874037737 : Nat.Prime 3999999999874037737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 373, 731851, 610544393] }]) [cert731851, cert610544393]

end Rolled02Anchors
