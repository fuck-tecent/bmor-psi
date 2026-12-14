import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row07.Cert0
namespace Rolled07Anchors
theorem cert4254629 : Nat.Prime 4254629 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47, 53, 61] }])

theorem cert5449 : Nat.Prime 5449 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 227] }])

theorem cert7951 : Nat.Prime 7951 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 53] }])

theorem cert3032749931 : Nat.Prime 3032749931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 5449, 7951] }]) [cert5449, cert7951]

theorem cert3999999999915985691 : Nat.Prime 3999999999915985691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31, 4254629, 3032749931] }]) [cert4254629, cert3032749931]

theorem cert3513701 : Nat.Prime 3513701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 857] }])

theorem cert1237 : Nat.Prime 1237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])

theorem cert445321 : Nat.Prime 445321 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 1237] }]) [cert1237]

theorem cert18973346527 : Nat.Prime 18973346527 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263, 445321] }]) [cert445321]

theorem cert3999999999915985621 : Nat.Prime 3999999999915985621 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 3513701, 18973346527] }]) [cert3513701, cert18973346527]

theorem cert2857 : Nat.Prime 2857 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 17] }])

theorem cert33931 : Nat.Prime 33931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 29] }])

theorem cert14183159 : Nat.Prime 14183159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 19, 33931] }]) [cert33931]

theorem cert2773925103963929 : Nat.Prime 2773925103963929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 199, 2857, 14183159] }]) [cert2857, cert14183159]

theorem cert3999999999915985619 : Nat.Prime 3999999999915985619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 103, 2773925103963929] }]) [cert2773925103963929]

theorem cert2213 : Nat.Prime 2213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 79] }])

theorem cert4339 : Nat.Prime 4339 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 241] }])

theorem cert69519274217317 : Nat.Prime 69519274217317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 89, 101, 643, 4339] }]) [cert4339]

theorem cert3999999999915985547 : Nat.Prime 3999999999915985547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 2213, 69519274217317] }]) [cert2213, cert69519274217317]

theorem cert36187 : Nat.Prime 36187 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 163] }])

theorem cert4789 : Nat.Prime 4789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19] }])

theorem cert105359 : Nat.Prime 105359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 4789] }]) [cert4789]

theorem cert210719 : Nat.Prime 210719 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 105359] }]) [cert105359]

theorem cert2528629 : Nat.Prime 2528629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 210719] }]) [cert210719]

theorem cert19177122337 : Nat.Prime 19177122337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 79, 2528629] }]) [cert2528629]

theorem cert3999999999915985517 : Nat.Prime 3999999999915985517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 131, 36187, 19177122337] }]) [cert36187, cert19177122337]

theorem cert5527 : Nat.Prime 5527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 307] }])

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert2203 : Nat.Prime 2203 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367] }])

theorem cert22031 : Nat.Prime 22031 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 2203] }]) [cert2203]

theorem cert122085006811 : Nat.Prime 122085006811 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 13, 1093, 22031] }]) [cert1093, cert22031]

theorem cert76923076921461259 : Nat.Prime 76923076921461259 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 5527, 122085006811] }]) [cert5527, cert122085006811]

theorem cert3999999999915985469 : Nat.Prime 3999999999915985469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 76923076921461259] }]) [cert76923076921461259]

theorem cert9343 : Nat.Prime 9343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 173] }])

theorem cert2753 : Nat.Prime 2753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43] }])

theorem cert5507 : Nat.Prime 5507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2753] }]) [cert2753]

theorem cert2147731 : Nat.Prime 2147731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 5507] }]) [cert5507]

theorem cert3999999999915985441 : Nat.Prime 3999999999915985441 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 601, 691, 9343, 2147731] }]) [cert9343, cert2147731]

theorem cert9259259259064781 : Nat.Prime 9259259259064781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 19, 83, 239, 251, 8423] }]) [cert8423]

theorem cert3999999999915985393 : Nat.Prime 3999999999915985393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 9259259259064781] }]) [cert9259259259064781]

theorem cert21821 : Nat.Prime 21821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1091] }]) [cert1091]

theorem cert8553833 : Nat.Prime 8553833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 21821] }]) [cert21821]

theorem cert112773734273 : Nat.Prime 112773734273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 103, 8553833] }]) [cert8553833]

theorem cert676642405639 : Nat.Prime 676642405639 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 112773734273] }]) [cert112773734273]

theorem cert3999999999915985339 : Nat.Prime 3999999999915985339 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 13, 401, 676642405639] }]) [cert676642405639]

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert817697 : Nat.Prime 817697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23, 101] }])

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert1882453 : Nat.Prime 1882453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 1097] }]) [cert1097]

theorem cert12314209365929 : Nat.Prime 12314209365929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 817697, 1882453] }]) [cert817697, cert1882453]

theorem cert3999999999915985213 : Nat.Prime 3999999999915985213 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 7, 1289, 12314209365929] }]) [cert1289, cert12314209365929]

theorem cert89821 : Nat.Prime 89821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 499] }])

theorem cert2694631 : Nat.Prime 2694631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 89821] }]) [cert89821]

theorem cert2551 : Nat.Prime 2551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert1035707 : Nat.Prime 1035707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 2551] }]) [cert2551]

theorem cert45571109 : Nat.Prime 45571109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1035707] }]) [cert1035707]

theorem cert3999999999915985147 : Nat.Prime 3999999999915985147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 89, 2694631, 45571109] }]) [cert2694631, cert45571109]

theorem cert3673 : Nat.Prime 3673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17] }])

theorem cert3183559 : Nat.Prime 3183559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 229, 331] }])

theorem cert54451402122461 : Nat.Prime 54451402122461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 31, 563, 3183559] }]) [cert3183559]

theorem cert3999999999915985061 : Nat.Prime 3999999999915985061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3673, 54451402122461] }]) [cert3673, cert54451402122461]

theorem cert3469 : Nat.Prime 3469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17] }])

theorem cert1063 : Nat.Prime 1063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59] }])

theorem cert255121 : Nat.Prime 255121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 1063] }]) [cert1063]

theorem cert167897918062289 : Nat.Prime 167897918062289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 167, 3469, 255121] }]) [cert3469, cert255121]

theorem cert335795836124579 : Nat.Prime 335795836124579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 167897918062289] }]) [cert167897918062289]

theorem cert3999999999915985049 : Nat.Prime 3999999999915985049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1489, 335795836124579] }]) [cert1489, cert335795836124579]

theorem cert3727 : Nat.Prime 3727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23] }])

theorem cert5101 : Nat.Prime 5101 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert11997553 : Nat.Prime 11997553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 5101] }]) [cert5101]

theorem cert6406693303 : Nat.Prime 6406693303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 89, 11997553] }]) [cert11997553]

theorem cert35774975403953 : Nat.Prime 35774975403953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 349, 6406693303] }]) [cert6406693303]

theorem cert3999999999915984931 : Nat.Prime 3999999999915984931 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 3727, 35774975403953] }]) [cert3727, cert35774975403953]

theorem cert1453 : Nat.Prime 1453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert6959 : Nat.Prime 6959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 71] }])

theorem cert55673 : Nat.Prime 55673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6959] }]) [cert6959]

theorem cert335819537 : Nat.Prime 335819537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 29, 55673] }]) [cert55673]

theorem cert210792580096753 : Nat.Prime 210792580096753 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1453, 335819537] }]) [cert1453, cert335819537]

theorem cert3999999999915984929 : Nat.Prime 3999999999915984929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 593, 210792580096753] }]) [cert210792580096753]

theorem cert10657 : Nat.Prime 10657 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 37] }])

theorem cert71713 : Nat.Prime 71713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert430279 : Nat.Prime 430279 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 71713] }]) [cert71713]

theorem cert7651913 : Nat.Prime 7651913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 569] }])

theorem cert3999999999915984847 : Nat.Prime 3999999999915984847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 10657, 430279, 7651913] }]) [cert10657, cert430279, cert7651913]

theorem cert1123 : Nat.Prime 1123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert32789 : Nat.Prime 32789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1171] }]) [cert1171]

theorem cert65579 : Nat.Prime 65579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 32789] }]) [cert32789]

theorem cert786949 : Nat.Prime 786949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 65579] }]) [cert65579]

theorem cert150873301 : Nat.Prime 150873301 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17, 19, 173] }])

theorem cert3999999999915984811 : Nat.Prime 3999999999915984811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1123, 786949, 150873301] }]) [cert1123, cert786949, cert150873301]

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert6217 : Nat.Prime 6217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 37] }])

theorem cert6142397 : Nat.Prime 6142397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 19, 6217] }]) [cert6217]

theorem cert1609 : Nat.Prime 1609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67] }])

theorem cert40035139 : Nat.Prime 40035139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 29, 1609] }]) [cert1609]

theorem cert3999999999915984679 : Nat.Prime 3999999999915984679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2711, 6142397, 40035139] }]) [cert2711, cert6142397, cert40035139]

theorem cert9293 : Nat.Prime 9293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 101] }])

theorem cert11405809 : Nat.Prime 11405809 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 103, 769] }])

theorem cert18654976214513 : Nat.Prime 18654976214513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 9293, 11405809] }]) [cert9293, cert11405809]

theorem cert37309952429027 : Nat.Prime 37309952429027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18654976214513] }]) [cert18654976214513]

theorem cert3999999999915984671 : Nat.Prime 3999999999915984671 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 71, 151, 37309952429027] }]) [cert37309952429027]

theorem cert1607 : Nat.Prime 1607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 73] }])

theorem cert9643 : Nat.Prime 9643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1607] }]) [cert1607]

theorem cert68571577 : Nat.Prime 68571577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 523, 607] }])

theorem cert2331433619 : Nat.Prime 2331433619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 68571577] }]) [cert68571577]

theorem cert3999999999915984641 : Nat.Prime 3999999999915984641 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 139, 9643, 2331433619] }]) [cert9643, cert2331433619]

theorem cert14669 : Nat.Prime 14669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 193] }])

theorem cert277513 : Nat.Prime 277513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 373] }])

theorem cert4440209 : Nat.Prime 4440209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 277513] }]) [cert277513]

theorem cert151491050663 : Nat.Prime 151491050663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 2437, 4440209] }]) [cert2437, cert4440209]

theorem cert3999999999915984601 : Nat.Prime 3999999999915984601 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 14669, 151491050663] }]) [cert14669, cert151491050663]

theorem cert3257 : Nat.Prime 3257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37] }])

theorem cert13710751 : Nat.Prime 13710751 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 101, 181] }])

theorem cert63799 : Nat.Prime 63799 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert44786899 : Nat.Prime 44786899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 63799] }]) [cert63799]

theorem cert3999999999915984587 : Nat.Prime 3999999999915984587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3257, 13710751, 44786899] }]) [cert3257, cert13710751, cert44786899]

theorem cert1481 : Nat.Prime 1481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37] }])

theorem cert2963 : Nat.Prime 2963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1481] }]) [cert1481]

theorem cert29327 : Nat.Prime 29327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 31, 43] }])

theorem cert2118817097 : Nat.Prime 2118817097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 821, 29327] }]) [cert29327]

theorem cert3999999999915984541 : Nat.Prime 3999999999915984541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 37, 41, 2963, 2118817097] }]) [cert2963, cert2118817097]

theorem cert1637 : Nat.Prime 1637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 409] }])

theorem cert5557 : Nat.Prime 5557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 463] }])

theorem cert33343 : Nat.Prime 33343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5557] }]) [cert5557]

theorem cert4801393 : Nat.Prime 4801393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 33343] }]) [cert33343]

theorem cert710318080421 : Nat.Prime 710318080421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 569, 4801393] }]) [cert4801393]

theorem cert1420636160843 : Nat.Prime 1420636160843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 710318080421] }]) [cert710318080421]

theorem cert3999999999915984521 : Nat.Prime 3999999999915984521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43, 1637, 1420636160843] }]) [cert1637, cert1420636160843]

theorem cert4071307 : Nat.Prime 4071307 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 467, 1453] }]) [cert1453]

theorem cert16285229 : Nat.Prime 16285229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4071307] }]) [cert4071307]

theorem cert12923 : Nat.Prime 12923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 71] }])

theorem cert25847 : Nat.Prime 25847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 12923] }]) [cert12923]

theorem cert195558403 : Nat.Prime 195558403 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 97, 25847] }]) [cert25847]

theorem cert3999999999915984473 : Nat.Prime 3999999999915984473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 157, 16285229, 195558403] }]) [cert16285229, cert195558403]

theorem cert9391 : Nat.Prime 9391 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 313] }])

theorem cert5227 : Nat.Prime 5227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 67] }])

theorem cert3575269 : Nat.Prime 3575269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 5227] }]) [cert5227]

theorem cert19943758600327 : Nat.Prime 19943758600327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 9391, 3575269] }]) [cert9391, cert3575269]

theorem cert285714285708284603 : Nat.Prime 285714285708284603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 19, 29, 19943758600327] }]) [cert19943758600327]

theorem cert3999999999915984443 : Nat.Prime 3999999999915984443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 285714285708284603] }]) [cert285714285708284603]

theorem cert51941 : Nat.Prime 51941 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 53] }])

theorem cert934939 : Nat.Prime 934939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 51941] }]) [cert51941]

theorem cert18382547 : Nat.Prime 18382547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 47, 307] }])

theorem cert399999999991598443 : Nat.Prime 399999999991598443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 431, 934939, 18382547] }]) [cert934939, cert18382547]

theorem cert3999999999915984431 : Nat.Prime 3999999999915984431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 399999999991598443] }]) [cert399999999991598443]

theorem cert27737 : Nat.Prime 27737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3467] }]) [cert3467]

theorem cert18029051 : Nat.Prime 18029051 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13, 27737] }]) [cert27737]

theorem cert13399 : Nat.Prime 13399 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 29] }])

theorem cert53597 : Nat.Prime 53597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13399] }]) [cert13399]

theorem cert29692739 : Nat.Prime 29692739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277, 53597] }]) [cert53597]

theorem cert55466036453 : Nat.Prime 55466036453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 467, 29692739] }]) [cert29692739]

theorem cert3999999999915984413 : Nat.Prime 3999999999915984413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18029051, 55466036453] }]) [cert18029051, cert55466036453]

theorem cert121139 : Nat.Prime 121139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 1637] }]) [cert1637]

theorem cert888779 : Nat.Prime 888779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 71, 569] }])

theorem cert17775581 : Nat.Prime 17775581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 888779] }]) [cert888779]

theorem cert8613264427037 : Nat.Prime 8613264427037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 121139, 17775581] }]) [cert121139, cert17775581]

theorem cert2583979328111101 : Nat.Prime 2583979328111101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 8613264427037] }]) [cert8613264427037]

theorem cert3999999999915984349 : Nat.Prime 3999999999915984349 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 43, 2583979328111101] }]) [cert2583979328111101]

theorem cert1680551 : Nat.Prime 1680551 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 19, 29, 61] }])

theorem cert345581 : Nat.Prime 345581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37, 467] }])

theorem cert4146973 : Nat.Prime 4146973 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 345581] }]) [cert345581]

theorem cert3999999999915984343 : Nat.Prime 3999999999915984343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 331, 1680551, 4146973] }]) [cert1680551, cert4146973]

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]

theorem cert4079 : Nat.Prime 4079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2039] }]) [cert2039]

theorem cert62129 : Nat.Prime 62129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 353] }])

theorem cert1931466353 : Nat.Prime 1931466353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 67, 62129] }]) [cert62129]

theorem cert3999999999915984319 : Nat.Prime 3999999999915984319 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 37, 2287, 4079, 1931466353] }]) [cert2287, cert4079, cert1931466353]

theorem cert1321 : Nat.Prime 1321 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11] }])

theorem cert1669 : Nat.Prime 1669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 139] }])

theorem cert3613 : Nat.Prime 3613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 43] }])

theorem cert21893 : Nat.Prime 21893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 421] }])

theorem cert43787 : Nat.Prime 43787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21893] }]) [cert21893]

theorem cert3999999999915984293 : Nat.Prime 3999999999915984293 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47, 61, 1321, 1669, 3613, 43787] }]) [cert1321, cert1669, cert3613, cert43787]

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert20369 : Nat.Prime 20369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 67] }])

theorem cert43499 : Nat.Prime 43499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 239] }])

theorem cert347993 : Nat.Prime 347993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43499] }]) [cert43499]

theorem cert7539616339 : Nat.Prime 7539616339 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23, 157, 347993] }]) [cert347993]

theorem cert3999999999915984187 : Nat.Prime 3999999999915984187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1447, 20369, 7539616339] }]) [cert1447, cert20369, cert7539616339]

theorem cert2529101 : Nat.Prime 2529101 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 3613] }]) [cert3613]

theorem cert115509100873 : Nat.Prime 115509100873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 173, 2529101] }]) [cert2529101]

theorem cert3999999999915984139 : Nat.Prime 3999999999915984139 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 23, 29, 509, 115509100873] }]) [cert115509100873]

theorem cert34897 : Nat.Prime 34897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 727] }])

theorem cert4729 : Nat.Prime 4729 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 197] }])

theorem cert18917 : Nat.Prime 18917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4729] }]) [cert4729]

theorem cert329723311 : Nat.Prime 329723311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 83, 18917] }]) [cert18917]

theorem cert3999999999915984079 : Nat.Prime 3999999999915984079 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31, 89, 34897, 329723311] }]) [cert34897, cert329723311]

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert6199 : Nat.Prime 6199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1033] }]) [cert1033]

theorem cert130261 : Nat.Prime 130261 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13, 167] }])

theorem cert123840859 : Nat.Prime 123840859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 563, 601] }])

theorem cert3999999999915984041 : Nat.Prime 3999999999915984041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 6199, 130261, 123840859] }]) [cert6199, cert130261, cert123840859]

theorem cert2441221 : Nat.Prime 2441221 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 23, 29, 61] }])

theorem cert16231 : Nat.Prime 16231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 541] }])

theorem cert176755591 : Nat.Prime 176755591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 16231] }]) [cert16231]

theorem cert3999999999915983971 : Nat.Prime 3999999999915983971 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 103, 2441221, 176755591] }]) [cert2441221, cert176755591]

theorem cert7583 : Nat.Prime 7583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 223] }])

theorem cert11939 : Nat.Prime 11939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 127] }])

theorem cert23879 : Nat.Prime 23879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11939] }]) [cert11939]

theorem cert106471780717 : Nat.Prime 106471780717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 7583, 23879] }]) [cert7583, cert23879]

theorem cert57920648710049 : Nat.Prime 57920648710049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 106471780717] }]) [cert106471780717]

theorem cert3999999999915983941 : Nat.Prime 3999999999915983941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1151, 57920648710049] }]) [cert1151, cert57920648710049]

theorem cert1657 : Nat.Prime 1657 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23] }])

theorem cert5832641 : Nat.Prime 5832641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 1657] }]) [cert1657]

theorem cert640691 : Nat.Prime 640691 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 79, 811] }])

theorem cert20502113 : Nat.Prime 20502113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 640691] }]) [cert640691]

theorem cert3999999999915983851 : Nat.Prime 3999999999915983851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 223, 5832641, 20502113] }]) [cert5832641, cert20502113]

theorem cert41645573 : Nat.Prime 41645573 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 47, 5987] }]) [cert5987]

theorem cert93479 : Nat.Prime 93479 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 11, 607] }])

theorem cert1308707 : Nat.Prime 1308707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 93479] }]) [cert93479]

theorem cert345498649 : Nat.Prime 345498649 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 1308707] }]) [cert1308707]

theorem cert3999999999915983807 : Nat.Prime 3999999999915983807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 139, 41645573, 345498649] }]) [cert41645573, cert345498649]

theorem cert6907 : Nat.Prime 6907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1151] }]) [cert1151]

theorem cert13217 : Nat.Prime 13217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 59] }])

theorem cert39439529 : Nat.Prime 39439529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 373, 13217] }]) [cert13217]

theorem cert23427159105059 : Nat.Prime 23427159105059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 6907, 39439529] }]) [cert6907, cert39439529]

theorem cert3999999999915983779 : Nat.Prime 3999999999915983779 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 13, 199, 23427159105059] }]) [cert23427159105059]

theorem cert2484472049637257 : Nat.Prime 2484472049637257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 23, 727, 811, 1721, 1901] }]) [cert1721, cert1901]

theorem cert3999999999915983771 : Nat.Prime 3999999999915983771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 23, 2484472049637257] }]) [cert2484472049637257]

theorem cert1125259 : Nat.Prime 1125259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 223] }])

theorem cert335327183 : Nat.Prime 335327183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 149, 1125259] }]) [cert1125259]

theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])

theorem cert26681 : Nat.Prime 26681 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 23, 29] }])

theorem cert5964324103 : Nat.Prime 5964324103 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 1129, 26681] }]) [cert1129, cert26681]

theorem cert3999999999915983699 : Nat.Prime 3999999999915983699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 335327183, 5964324103] }]) [cert335327183, cert5964324103]

theorem cert10243 : Nat.Prime 10243 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 569] }])

theorem cert3748939 : Nat.Prime 3748939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 10243] }]) [cert10243]

theorem cert5021 : Nat.Prime 5021 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 251] }])

theorem cert5854487 : Nat.Prime 5854487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 53, 5021] }]) [cert5021]

theorem cert1276278167 : Nat.Prime 1276278167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 109, 5854487] }]) [cert5854487]

theorem cert3999999999915983669 : Nat.Prime 3999999999915983669 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 19, 3748939, 1276278167] }]) [cert3748939, cert1276278167]

theorem cert7043 : Nat.Prime 7043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 503] }])

theorem cert135831299 : Nat.Prime 135831299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7043, 9643] }]) [cert7043, cert9643]

theorem cert55171 : Nat.Prime 55171 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 613] }])

theorem cert191222687 : Nat.Prime 191222687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1733, 55171] }]) [cert1733, cert55171]

theorem cert3999999999915983603 : Nat.Prime 3999999999915983603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 135831299, 191222687] }]) [cert135831299, cert191222687]

theorem cert319117 : Nat.Prime 319117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29, 131] }])

theorem cert3361229 : Nat.Prime 3361229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 37, 1747] }]) [cert1747]

theorem cert2923976608125719 : Nat.Prime 2923976608125719 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 29, 47, 319117, 3361229] }]) [cert319117, cert3361229]

theorem cert3999999999915983593 : Nat.Prime 3999999999915983593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 2923976608125719] }]) [cert2923976608125719]

theorem cert2791 : Nat.Prime 2791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 31] }])

theorem cert1459 : Nat.Prime 1459 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3] }])

theorem cert14591 : Nat.Prime 14591 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1459] }]) [cert1459]

theorem cert170101879 : Nat.Prime 170101879 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 67, 14591] }]) [cert14591]

theorem cert3999999999915983491 : Nat.Prime 3999999999915983491 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 53, 757, 2791, 170101879] }]) [cert2791, cert170101879]

theorem cert10631 : Nat.Prime 10631 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1063] }]) [cert1063]

theorem cert21317 : Nat.Prime 21317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73] }])

theorem cert136193 : Nat.Prime 136193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19] }])

theorem cert6270968550961 : Nat.Prime 6270968550961 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 5, 21317, 136193] }]) [cert21317, cert136193]

theorem cert3999999999915983461 : Nat.Prime 3999999999915983461 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 10631, 6270968550961] }]) [cert10631, cert6270968550961]

theorem cert124123 : Nat.Prime 124123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137, 151] }])

theorem cert53993 : Nat.Prime 53993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 397] }])

theorem cert70730831 : Nat.Prime 70730831 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 131, 53993] }]) [cert53993]

theorem cert3960926537 : Nat.Prime 3960926537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 70730831] }]) [cert70730831]

end Rolled07Anchors
