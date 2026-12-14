import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row11.Cert1
namespace Rolled11Anchors
theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert821897 : Nat.Prime 821897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 1447] }]) [cert1447]

theorem cert339466474117 : Nat.Prime 339466474117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 149, 821897] }]) [cert821897]

theorem cert3999999999949537933 : Nat.Prime 3999999999949537933 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 327311, 339466474117] }]) [cert327311, cert339466474117]

theorem cert5659 : Nat.Prime 5659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 41] }])

theorem cert22637 : Nat.Prime 22637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5659] }]) [cert5659]

theorem cert5206511 : Nat.Prime 5206511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 23, 22637] }]) [cert22637]

theorem cert3384232151 : Nat.Prime 3384232151 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 13, 5206511] }]) [cert5206511]

theorem cert3999999999949537813 : Nat.Prime 3999999999949537813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331, 337, 883, 3384232151] }]) [cert3384232151]

theorem cert1619 : Nat.Prime 1619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 809] }])

theorem cert3797 : Nat.Prime 3797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 73] }])

theorem cert117236173 : Nat.Prime 117236173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 83, 3797] }]) [cert3797]

theorem cert6872852233590271 : Nat.Prime 6872852233590271 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 71, 1619, 117236173] }]) [cert1619, cert117236173]

theorem cert3999999999949537723 : Nat.Prime 3999999999949537723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97, 6872852233590271] }]) [cert6872852233590271]

theorem cert1061 : Nat.Prime 1061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53] }])

theorem cert38197 : Nat.Prime 38197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1061] }]) [cert1061]

theorem cert1073297 : Nat.Prime 1073297 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 37] }])

theorem cert1803855922397 : Nat.Prime 1803855922397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 38197, 1073297] }]) [cert38197, cert1073297]

theorem cert230893558066817 : Nat.Prime 230893558066817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1803855922397] }]) [cert1803855922397]

theorem cert3999999999949537709 : Nat.Prime 3999999999949537709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 71, 230893558066817] }]) [cert230893558066817]

theorem cert1999 : Nat.Prime 1999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37] }])

theorem cert1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])

theorem cert2161 : Nat.Prime 2161 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5] }])

theorem cert25933 : Nat.Prime 25933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2161] }]) [cert2161]

theorem cert3649862287 : Nat.Prime 3649862287 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 1117, 25933] }]) [cert1117, cert25933]

theorem cert1605136436576861 : Nat.Prime 1605136436576861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 1999, 3649862287] }]) [cert1999, cert3649862287]

theorem cert3999999999949537613 : Nat.Prime 3999999999949537613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 89, 1605136436576861] }]) [cert1605136436576861]

theorem cert1811 : Nat.Prime 1811 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 181] }])

theorem cert3889 : Nat.Prime 3889 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3] }])

theorem cert38891 : Nat.Prime 38891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3889] }]) [cert3889]

theorem cert1011167 : Nat.Prime 1011167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 38891] }]) [cert38891]

theorem cert56625353 : Nat.Prime 56625353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1011167] }]) [cert1011167]

theorem cert113250707 : Nat.Prime 113250707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 56625353] }]) [cert56625353]

theorem cert22988505746836423 : Nat.Prime 22988505746836423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 479, 1811, 113250707] }]) [cert1811, cert113250707]

theorem cert3999999999949537603 : Nat.Prime 3999999999949537603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 22988505746836423] }]) [cert22988505746836423]

theorem cert3209 : Nat.Prime 3209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 401] }])

theorem cert38767 : Nat.Prime 38767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 71] }])

theorem cert8089 : Nat.Prime 8089 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 337] }])

theorem cert9690623 : Nat.Prime 9690623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 599, 8089] }]) [cert8089]

theorem cert3999999999949537543 : Nat.Prime 3999999999949537543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 79, 3209, 38767, 9690623] }]) [cert3209, cert38767, cert9690623]

theorem cert1873 : Nat.Prime 1873 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13] }])

theorem cert11239 : Nat.Prime 11239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1873] }]) [cert1873]

theorem cert747415979 : Nat.Prime 747415979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 811, 11239] }]) [cert11239]

theorem cert3257 : Nat.Prime 3257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37] }])

theorem cert13693 : Nat.Prime 13693 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 163] }])

theorem cert2675886061 : Nat.Prime 2675886061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 3257, 13693] }]) [cert3257, cert13693]

theorem cert3999999999949537439 : Nat.Prime 3999999999949537439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 747415979, 2675886061] }]) [cert747415979, cert2675886061]

theorem cert1943827 : Nat.Prime 1943827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 61, 113] }])

theorem cert54235817333083 : Nat.Prime 54235817333083 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 41, 491, 1943827] }]) [cert1943827]

theorem cert3999999999949537417 : Nat.Prime 3999999999949537417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 439, 54235817333083] }]) [cert54235817333083]

theorem cert50503 : Nat.Prime 50503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 443] }])

theorem cert606037 : Nat.Prime 606037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 50503] }]) [cert50503]

theorem cert405047 : Nat.Prime 405047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 47, 139] }])

theorem cert763918643 : Nat.Prime 763918643 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 41, 405047] }]) [cert405047]

theorem cert1527837287 : Nat.Prime 1527837287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 763918643] }]) [cert763918643]

theorem cert73336189777 : Nat.Prime 73336189777 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 1527837287] }]) [cert1527837287]

theorem cert3999999999949537411 : Nat.Prime 3999999999949537411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 606037, 73336189777] }]) [cert606037, cert73336189777]

theorem cert294923 : Nat.Prime 294923 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 167, 883] }])

theorem cert589847 : Nat.Prime 589847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 294923] }]) [cert294923]

theorem cert8623 : Nat.Prime 8623 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 479] }])

theorem cert2172997 : Nat.Prime 2172997 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 8623] }]) [cert8623]

theorem cert78227893 : Nat.Prime 78227893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2172997] }]) [cert2172997]

theorem cert47619047618446873 : Nat.Prime 47619047618446873 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 43, 589847, 78227893] }]) [cert589847, cert78227893]

theorem cert3999999999949537333 : Nat.Prime 3999999999949537333 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 47619047618446873] }]) [cert47619047618446873]

theorem cert8599 : Nat.Prime 8599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1433] }]) [cert1433]

theorem cert85991 : Nat.Prime 85991 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 8599] }]) [cert8599]

theorem cert5159461 : Nat.Prime 5159461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 85991] }]) [cert85991]

theorem cert4879715024581 : Nat.Prime 4879715024581 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 1433, 5159461] }]) [cert1433, cert5159461]

theorem cert3999999999949537321 : Nat.Prime 3999999999949537321 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 11, 23, 4879715024581] }]) [cert4879715024581]

theorem cert8783587 : Nat.Prime 8783587 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 19, 1223] }]) [cert1223]

theorem cert1429 : Nat.Prime 1429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17] }])

theorem cert2996018537 : Nat.Prime 2996018537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 29, 1291, 1429] }]) [cert1291, cert1429]

theorem cert3999999999949537289 : Nat.Prime 3999999999949537289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 8783587, 2996018537] }]) [cert8783587, cert2996018537]

theorem cert27437 : Nat.Prime 27437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19] }])

theorem cert164623 : Nat.Prime 164623 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 27437] }]) [cert27437]

theorem cert809587 : Nat.Prime 809587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 1097] }]) [cert1097]

theorem cert3238349 : Nat.Prime 3238349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 809587] }]) [cert809587]

theorem cert3999999999949537277 : Nat.Prime 3999999999949537277 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 17, 1433, 164623, 3238349] }]) [cert1433, cert164623, cert3238349]

theorem cert8741 : Nat.Prime 8741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 23] }])

theorem cert17483 : Nat.Prime 17483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8741] }]) [cert8741]

theorem cert60945739 : Nat.Prime 60945739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 83, 17483] }]) [cert17483]

theorem cert3361 : Nat.Prime 3361 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 7] }])

theorem cert1351123 : Nat.Prime 1351123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 3361] }]) [cert3361]

theorem cert62151659 : Nat.Prime 62151659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 1351123] }]) [cert1351123]

theorem cert30303030302648009 : Nat.Prime 30303030302648009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 60945739, 62151659] }]) [cert60945739, cert62151659]

theorem cert3999999999949537189 : Nat.Prime 3999999999949537189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 30303030302648009] }]) [cert30303030302648009]

theorem cert201121 : Nat.Prime 201121 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 419] }])

theorem cert6738031 : Nat.Prime 6738031 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 443] }])

theorem cert3999999999949537183 : Nat.Prime 3999999999949537183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 73, 293, 201121, 6738031] }]) [cert201121, cert6738031]

theorem cert3999999999949537081 : Nat.Prime 3999999999949537081 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 7, 29, 617, 266132273059] }]) [cert266132273059]

theorem cert1543 : Nat.Prime 1543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 257] }])

theorem cert975967 : Nat.Prime 975967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 71, 79] }])

theorem cert5249343831954773 : Nat.Prime 5249343831954773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 227, 349, 1543, 975967] }]) [cert1543, cert975967]

theorem cert3999999999949537027 : Nat.Prime 3999999999949537027 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 127, 5249343831954773] }]) [cert5249343831954773]

theorem cert19199119 : Nat.Prime 19199119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 67, 163, 293] }])

theorem cert422380619 : Nat.Prime 422380619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19199119] }]) [cert19199119]

theorem cert108974199703 : Nat.Prime 108974199703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 422380619] }]) [cert422380619]

theorem cert3999999999949537009 : Nat.Prime 3999999999949537009 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 401, 1907, 108974199703] }]) [cert1907, cert108974199703]

theorem cert6163 : Nat.Prime 6163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 79] }])

theorem cert146323 : Nat.Prime 146323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 739] }])

theorem cert484621777 : Nat.Prime 484621777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 146323] }]) [cert146323]

theorem cert37800498607 : Nat.Prime 37800498607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 484621777] }]) [cert484621777]

theorem cert3999999999949536971 : Nat.Prime 3999999999949536971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 101, 6163, 37800498607] }]) [cert6163, cert37800498607]

theorem cert15817 : Nat.Prime 15817 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 659] }])

theorem cert1152742961 : Nat.Prime 1152742961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 911, 15817] }]) [cert15817]

theorem cert13832915533 : Nat.Prime 13832915533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1152742961] }]) [cert1152742961]

theorem cert3999999999949536881 : Nat.Prime 3999999999949536881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 37, 83, 107, 13832915533] }]) [cert13832915533]

theorem cert127873 : Nat.Prime 127873 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 37] }])

theorem cert351457 : Nat.Prime 351457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 523] }])

theorem cert493461633351781 : Nat.Prime 493461633351781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 61, 127873, 351457] }]) [cert127873, cert351457]

theorem cert3999999999949536787 : Nat.Prime 3999999999949536787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 193, 493461633351781] }]) [cert493461633351781]

theorem cert391717 : Nat.Prime 391717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 31] }])

theorem cert3539 : Nat.Prime 3539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 61] }])

theorem cert276043 : Nat.Prime 276043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 3539] }]) [cert3539]

theorem cert30916817 : Nat.Prime 30916817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 276043] }]) [cert276043]

theorem cert432835439 : Nat.Prime 432835439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 30916817] }]) [cert30916817]

theorem cert3999999999949536697 : Nat.Prime 3999999999949536697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 983, 391717, 432835439] }]) [cert391717, cert432835439]

theorem cert53639 : Nat.Prime 53639 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 13, 2063] }]) [cert2063]

theorem cert7187627 : Nat.Prime 7187627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 53639] }]) [cert53639]

theorem cert49547 : Nat.Prime 49547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 3539] }]) [cert3539]

theorem cert309173281 : Nat.Prime 309173281 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 13, 49547] }]) [cert49547]

theorem cert3999999999949536601 : Nat.Prime 3999999999949536601 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7187627, 309173281] }]) [cert7187627, cert309173281]

theorem cert276371 : Nat.Prime 276371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 953] }])

theorem cert182309 : Nat.Prime 182309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 383] }])

theorem cert14767 : Nat.Prime 14767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 107] }])

theorem cert59069 : Nat.Prime 59069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 14767] }]) [cert14767]

theorem cert826967 : Nat.Prime 826967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 59069] }]) [cert59069]

theorem cert603054107213 : Nat.Prime 603054107213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 182309, 826967] }]) [cert182309, cert826967]

theorem cert3999999999949536553 : Nat.Prime 3999999999949536553 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 276371, 603054107213] }]) [cert276371, cert603054107213]

theorem cert7937 : Nat.Prime 7937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31] }])

theorem cert142867 : Nat.Prime 142867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7937] }]) [cert7937]

theorem cert2333 : Nat.Prime 2333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53] }])

theorem cert200639 : Nat.Prime 200639 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 43, 2333] }]) [cert2333]

theorem cert26543504804039 : Nat.Prime 26543504804039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 463, 142867, 200639] }]) [cert142867, cert200639]

theorem cert53087009608079 : Nat.Prime 53087009608079 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 26543504804039] }]) [cert26543504804039]

theorem cert3999999999949536493 : Nat.Prime 3999999999949536493 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 7, 13, 23, 53087009608079] }]) [cert53087009608079]

theorem cert3999999999949536481 : Nat.Prime 3999999999949536481 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 41, 2467, 191953, 429211] }]) [cert2467, cert191953, cert429211]

theorem cert3999999999949536301 : Nat.Prime 3999999999949536301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 1741, 104711, 3849409] }]) [cert1741, cert104711, cert3849409]

theorem cert108007 : Nat.Prime 108007 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47, 383] }])

theorem cert6343 : Nat.Prime 6343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 151] }])

theorem cert71633 : Nat.Prime 71633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37] }])

theorem cert18517318321727 : Nat.Prime 18517318321727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 41, 71, 6343, 71633] }]) [cert6343, cert71633]

theorem cert3999999999949536179 : Nat.Prime 3999999999949536179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 108007, 18517318321727] }]) [cert108007, cert18517318321727]

theorem cert4789 : Nat.Prime 4789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19] }])

theorem cert19157 : Nat.Prime 19157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4789] }]) [cert4789]

theorem cert7816057 : Nat.Prime 7816057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 19157] }]) [cert19157]

theorem cert191773 : Nat.Prime 191773 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 761] }])

theorem cert15725387 : Nat.Prime 15725387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 191773] }]) [cert191773]

theorem cert3999999999949536097 : Nat.Prime 3999999999949536097 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 113, 7816057, 15725387] }]) [cert7816057, cert15725387]

theorem cert4001 : Nat.Prime 4001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert49199 : Nat.Prime 49199 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 17, 1447] }]) [cert1447]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert2903 : Nat.Prime 2903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1451] }]) [cert1451]

theorem cert4861 : Nat.Prime 4861 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert28222967 : Nat.Prime 28222967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2903, 4861] }]) [cert2903, cert4861]

theorem cert166625010411961 : Nat.Prime 166625010411961 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 49199, 28222967] }]) [cert49199, cert28222967]

theorem cert3999999999949535767 : Nat.Prime 3999999999949535767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4001, 166625010411961] }]) [cert4001, cert166625010411961]

end Rolled11Anchors
