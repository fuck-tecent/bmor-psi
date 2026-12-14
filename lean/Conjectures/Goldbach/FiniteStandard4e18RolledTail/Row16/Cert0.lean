import Mathlib.Tactic.Primality
namespace Rolled16Anchors
theorem cert1997 : Nat.Prime 1997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 499] }])

theorem cert531203 : Nat.Prime 531203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 1997] }]) [cert1997]

theorem cert3413 : Nat.Prime 3413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 853] }])

theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])

theorem cert5309 : Nat.Prime 5309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1327] }]) [cert1327]

theorem cert10400660159 : Nat.Prime 10400660159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 41, 3413, 5309] }]) [cert3413, cert5309]

theorem cert3999999999991484549 : Nat.Prime 3999999999991484549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 181, 531203, 10400660159] }]) [cert531203, cert10400660159]

theorem cert25997 : Nat.Prime 25997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 97] }])

theorem cert16961803 : Nat.Prime 16961803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 53, 373] }])

theorem cert749625187404701 : Nat.Prime 749625187404701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 25997, 16961803] }]) [cert25997, cert16961803]

theorem cert3999999999991484537 : Nat.Prime 3999999999991484537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 29, 749625187404701] }]) [cert749625187404701]

theorem cert170767 : Nat.Prime 170767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53, 179] }])

theorem cert2531 : Nat.Prime 2531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 23] }])

theorem cert14796227 : Nat.Prime 14796227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 79, 2531] }]) [cert2531]

theorem cert450456334789 : Nat.Prime 450456334789 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 43, 59, 14796227] }]) [cert14796227]

theorem cert3999999999991484477 : Nat.Prime 3999999999991484477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 170767, 450456334789] }]) [cert170767, cert450456334789]

theorem cert6733 : Nat.Prime 6733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

theorem cert6827 : Nat.Prime 6827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3413] }]) [cert3413]

theorem cert54617 : Nat.Prime 54617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6827] }]) [cert6827]

theorem cert735472523 : Nat.Prime 735472523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6733, 54617] }]) [cert6733, cert54617]

theorem cert2297 : Nat.Prime 2297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 41] }])

theorem cert6577 : Nat.Prime 6577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 137] }])

theorem cert197311 : Nat.Prime 197311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 6577] }]) [cert6577]

theorem cert2719340203 : Nat.Prime 2719340203 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2297, 197311] }]) [cert2297, cert197311]

theorem cert3999999999991484339 : Nat.Prime 3999999999991484339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 735472523, 2719340203] }]) [cert735472523, cert2719340203]

theorem cert60139 : Nat.Prime 60139 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 257] }])

theorem cert13627 : Nat.Prime 13627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 757] }])

theorem cert81353191 : Nat.Prime 81353191 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 199, 13627] }]) [cert13627]

theorem cert3999999999991484323 : Nat.Prime 3999999999991484323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 857, 60139, 81353191] }]) [cert60139, cert81353191]

theorem cert1151 : Nat.Prime 1151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 23] }])

theorem cert780379 : Nat.Prime 780379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 113, 1151] }]) [cert1151]

theorem cert2287 : Nat.Prime 2287 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 127] }])

theorem cert672379 : Nat.Prime 672379 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 2287] }]) [cert2287]

theorem cert40680274259 : Nat.Prime 40680274259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 179, 672379] }]) [cert672379]

theorem cert3999999999991484287 : Nat.Prime 3999999999991484287 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 780379, 40680274259] }]) [cert780379, cert40680274259]

theorem cert2053 : Nat.Prime 2053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19] }])

theorem cert2713 : Nat.Prime 2713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 113] }])

theorem cert1683188609 : Nat.Prime 1683188609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 131, 2713] }]) [cert2713]

theorem cert3999999999991484243 : Nat.Prime 3999999999991484243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 211, 2053, 1683188609] }]) [cert2053, cert1683188609]

theorem cert1553 : Nat.Prime 1553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97] }])

theorem cert2441 : Nat.Prime 2441 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 61] }])

theorem cert15163493 : Nat.Prime 15163493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1553, 2441] }]) [cert1553, cert2441]

theorem cert7043 : Nat.Prime 7043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 503] }])

theorem cert2155159 : Nat.Prime 2155159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 7043] }]) [cert7043]

theorem cert215515901 : Nat.Prime 215515901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2155159] }]) [cert2155159]

theorem cert3999999999991484233 : Nat.Prime 3999999999991484233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 15163493, 215515901] }]) [cert15163493, cert215515901]

theorem cert1237 : Nat.Prime 1237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])

theorem cert5303 : Nat.Prime 5303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 241] }])

theorem cert9099949 : Nat.Prime 9099949 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 13, 5303] }]) [cert5303]

theorem cert112566369131 : Nat.Prime 112566369131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1237, 9099949] }]) [cert1237, cert9099949]

theorem cert859106529207793 : Nat.Prime 859106529207793 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 112566369131] }]) [cert112566369131]

theorem cert999999999997871053 : Nat.Prime 999999999997871053 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 97, 859106529207793] }]) [cert859106529207793]

theorem cert3999999999991484213 : Nat.Prime 3999999999991484213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999997871053] }]) [cert999999999997871053]

theorem cert5711 : Nat.Prime 5711 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 571] }])

theorem cert476851 : Nat.Prime 476851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 17] }])

theorem cert6403155229 : Nat.Prime 6403155229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 373, 476851] }]) [cert476851]

theorem cert3099127130837 : Nat.Prime 3099127130837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 6403155229] }]) [cert6403155229]

theorem cert3999999999991484183 : Nat.Prime 3999999999991484183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 5711, 3099127130837] }]) [cert5711, cert3099127130837]

theorem cert2593 : Nat.Prime 2593 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3] }])

theorem cert560089 : Nat.Prime 560089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2593] }]) [cert2593]

theorem cert155009 : Nat.Prime 155009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 173] }])

theorem cert310019 : Nat.Prime 310019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 155009] }]) [cert155009]

theorem cert16741027 : Nat.Prime 16741027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 310019] }]) [cert310019]

theorem cert7533462151 : Nat.Prime 7533462151 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 16741027] }]) [cert16741027]

theorem cert3999999999991484173 : Nat.Prime 3999999999991484173 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 79, 560089, 7533462151] }]) [cert560089, cert7533462151]

theorem cert3907 : Nat.Prime 3907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 31] }])

theorem cert3288707 : Nat.Prime 3288707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 719, 2287] }]) [cert2287]

theorem cert58170649417 : Nat.Prime 58170649417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 67, 3288707] }]) [cert3288707]

theorem cert9307303906721 : Nat.Prime 9307303906721 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 58170649417] }]) [cert58170649417]

theorem cert3999999999991484171 : Nat.Prime 3999999999991484171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 3907, 9307303906721] }]) [cert3907, cert9307303906721]

theorem cert458053 : Nat.Prime 458053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 41] }])

theorem cert32573 : Nat.Prime 32573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 479] }])

theorem cert65147 : Nat.Prime 65147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 32573] }]) [cert32573]

theorem cert390883 : Nat.Prime 390883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 65147] }]) [cert65147]

theorem cert5513013833 : Nat.Prime 5513013833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 43, 390883] }]) [cert390883]

theorem cert30303030302965789 : Nat.Prime 30303030302965789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 458053, 5513013833] }]) [cert458053, cert5513013833]

theorem cert3999999999991484149 : Nat.Prime 3999999999991484149 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 30303030302965789] }]) [cert30303030302965789]

theorem cert196169 : Nat.Prime 196169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 31, 113] }])

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert13627153 : Nat.Prime 13627153 := by
  primality (cert := .witnesses [.lucas { root := 35, primeFactors := [2, 3, 7, 11, 1229] }]) [cert1229]

theorem cert1526241137 : Nat.Prime 1526241137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13627153] }]) [cert13627153]

theorem cert3999999999991484081 : Nat.Prime 3999999999991484081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 167, 196169, 1526241137] }]) [cert196169, cert1526241137]

theorem cert666666666665247337 : Nat.Prime 666666666665247337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 458053, 5513013833] }]) [cert458053, cert5513013833]

theorem cert3999999999991484023 : Nat.Prime 3999999999991484023 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666665247337] }]) [cert666666666665247337]

theorem cert1471 : Nat.Prime 1471 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7] }])

theorem cert3319 : Nat.Prime 3319 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 79] }])

theorem cert56993 : Nat.Prime 56993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 137] }])

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert3803 : Nat.Prime 3803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901] }]) [cert1901]

theorem cert1026811 : Nat.Prime 1026811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 3803] }]) [cert3803]

theorem cert3999999999991483979 : Nat.Prime 3999999999991483979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1471, 3319, 56993, 1026811] }]) [cert1471, cert3319, cert56993, cert1026811]

theorem cert430750781381 : Nat.Prime 430750781381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 67, 89, 269, 463] }])

theorem cert1228501228498613 : Nat.Prime 1228501228498613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31, 430750781381] }]) [cert430750781381]

theorem cert90909090908897363 : Nat.Prime 90909090908897363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 1228501228498613] }]) [cert1228501228498613]

theorem cert3999999999991483973 : Nat.Prime 3999999999991483973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 90909090908897363] }]) [cert90909090908897363]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert2903 : Nat.Prime 2903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1451] }]) [cert1451]

theorem cert766393 : Nat.Prime 766393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 2903] }]) [cert2903]

theorem cert23371 : Nat.Prime 23371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 41] }])

theorem cert2077728643 : Nat.Prime 2077728643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 449, 23371] }]) [cert23371]

theorem cert3999999999991483889 : Nat.Prime 3999999999991483889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 157, 766393, 2077728643] }]) [cert766393, cert2077728643]

theorem cert4357 : Nat.Prime 4357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert8287 : Nat.Prime 8287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1381] }]) [cert1381]

theorem cert5857 : Nat.Prime 5857 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 61] }])

theorem cert632557 : Nat.Prime 632557 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 5857] }]) [cert5857]

theorem cert459031443652913 : Nat.Prime 459031443652913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 421, 8287, 632557] }]) [cert8287, cert632557]

theorem cert3999999999991483883 : Nat.Prime 3999999999991483883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4357, 459031443652913] }]) [cert4357, cert459031443652913]

theorem cert1657 : Nat.Prime 1657 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23] }])

theorem cert1613 : Nat.Prime 1613 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])

theorem cert28961 : Nat.Prime 28961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 181] }])

theorem cert5981 : Nat.Prime 5981 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 23] }])

theorem cert215317 : Nat.Prime 215317 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5981] }]) [cert5981]

theorem cert100583383624811 : Nat.Prime 100583383624811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1613, 28961, 215317] }]) [cert1613, cert28961, cert215317]

theorem cert3999999999991483849 : Nat.Prime 3999999999991483849 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 1657, 100583383624811] }]) [cert1657, cert100583383624811]

theorem cert43151 : Nat.Prime 43151 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 863] }])

theorem cert41942773 : Nat.Prime 41942773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43151] }]) [cert43151]

theorem cert2649112187 : Nat.Prime 2649112187 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 163, 383, 433] }])

theorem cert3999999999991483837 : Nat.Prime 3999999999991483837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41942773, 2649112187] }]) [cert41942773, cert2649112187]

theorem cert26083 : Nat.Prime 26083 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 23] }])

theorem cert5323 : Nat.Prime 5323 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 887] }])

theorem cert11998043 : Nat.Prime 11998043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 5323] }]) [cert5323]

theorem cert23996087 : Nat.Prime 23996087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11998043] }]) [cert11998043]

theorem cert19436830471 : Nat.Prime 19436830471 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 23996087] }]) [cert23996087]

theorem cert3999999999991483771 : Nat.Prime 3999999999991483771 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 263, 26083, 19436830471] }]) [cert26083, cert19436830471]

theorem cert3019 : Nat.Prime 3019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 503] }])

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert135743 : Nat.Prime 135743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 1013] }]) [cert1013]

theorem cert410758319 : Nat.Prime 410758319 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 17, 89, 135743] }]) [cert135743]

theorem cert78865597249 : Nat.Prime 78865597249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 410758319] }]) [cert410758319]

theorem cert1428571428568387 : Nat.Prime 1428571428568387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3019, 78865597249] }]) [cert3019, cert78865597249]

theorem cert3999999999991483601 : Nat.Prime 3999999999991483601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 1428571428568387] }]) [cert1428571428568387]

theorem cert17191 : Nat.Prime 17191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 191] }])

theorem cert2549 : Nat.Prime 2549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13] }])

theorem cert20393 : Nat.Prime 20393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2549] }]) [cert2549]

theorem cert40787 : Nat.Prime 40787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 20393] }]) [cert20393]

theorem cert76039 : Nat.Prime 76039 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 19, 23, 29] }])

theorem cert912469 : Nat.Prime 912469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 76039] }]) [cert76039]

theorem cert3999999999991483597 : Nat.Prime 3999999999991483597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 521, 17191, 40787, 912469] }]) [cert17191, cert40787, cert912469]

theorem cert2213209 : Nat.Prime 2213209 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 59, 521] }])

theorem cert102421537 : Nat.Prime 102421537 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 173, 881] }])

theorem cert3999999999991483519 : Nat.Prime 3999999999991483519 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 173, 2213209, 102421537] }]) [cert2213209, cert102421537]

theorem cert105997 : Nat.Prime 105997 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 73] }])

theorem cert37522939 : Nat.Prime 37522939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59, 105997] }]) [cert105997]

theorem cert44089 : Nat.Prime 44089 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 167] }])

theorem cert176357 : Nat.Prime 176357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 44089] }]) [cert44089]

theorem cert543884989 : Nat.Prime 543884989 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 257, 176357] }]) [cert176357]

theorem cert3999999999991483517 : Nat.Prime 3999999999991483517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 37522939, 543884989] }]) [cert37522939, cert543884989]

theorem cert58217 : Nat.Prime 58217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 383] }])

theorem cert50648791 : Nat.Prime 50648791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 29, 58217] }]) [cert58217]

theorem cert3037 : Nat.Prime 3037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23] }])

theorem cert72889 : Nat.Prime 72889 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 3037] }]) [cert3037]

theorem cert717956651 : Nat.Prime 717956651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 197, 72889] }]) [cert72889]

theorem cert3999999999991483511 : Nat.Prime 3999999999991483511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 50648791, 717956651] }]) [cert50648791, cert717956651]

theorem cert2731 : Nat.Prime 2731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] }])

theorem cert98897 : Nat.Prime 98897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 883] }])

theorem cert5538233 : Nat.Prime 5538233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 98897] }]) [cert98897]

theorem cert1999999999995741743 : Nat.Prime 1999999999995741743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 37, 257, 409, 2731, 5538233] }]) [cert2731, cert5538233]

theorem cert3999999999991483487 : Nat.Prime 3999999999991483487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1999999999995741743] }]) [cert1999999999995741743]

theorem cert130147 : Nat.Prime 130147 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 109, 199] }])

theorem cert520589 : Nat.Prime 520589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 130147] }]) [cert130147]

theorem cert150970811 : Nat.Prime 150970811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 520589] }]) [cert520589]

theorem cert301941623 : Nat.Prime 301941623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 150970811] }]) [cert150970811]

theorem cert59513 : Nat.Prime 59513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 173] }])

theorem cert220793231 : Nat.Prime 220793231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 53, 59513] }]) [cert59513]

theorem cert441586463 : Nat.Prime 441586463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 220793231] }]) [cert220793231]

theorem cert3999999999991483471 : Nat.Prime 3999999999991483471 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 301941623, 441586463] }]) [cert301941623, cert441586463]

theorem cert4463 : Nat.Prime 4463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 97] }])

theorem cert244135027 : Nat.Prime 244135027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1013, 4463] }]) [cert1013, cert4463]

theorem cert1193 : Nat.Prime 1193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149] }])

theorem cert4096093921 : Nat.Prime 4096093921 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 23, 311, 1193] }]) [cert1193]

theorem cert3999999999991483469 : Nat.Prime 3999999999991483469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 244135027, 4096093921] }]) [cert244135027, cert4096093921]

theorem cert22861 : Nat.Prime 22861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 127] }])

theorem cert785093 : Nat.Prime 785093 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 2549] }]) [cert2549]

theorem cert107688066439 : Nat.Prime 107688066439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 22861, 785093] }]) [cert22861, cert785093]

theorem cert585823081428161 : Nat.Prime 585823081428161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 107688066439] }]) [cert107688066439]

theorem cert3999999999991483309 : Nat.Prime 3999999999991483309 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 569, 585823081428161] }]) [cert585823081428161]

theorem cert1571 : Nat.Prime 1571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 157] }])

theorem cert13620571 : Nat.Prime 13620571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 1571] }]) [cert1571]

theorem cert10515080813 : Nat.Prime 10515080813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 193, 13620571] }]) [cert13620571]

theorem cert35667154117697 : Nat.Prime 35667154117697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53, 10515080813] }]) [cert10515080813]

theorem cert3999999999991483157 : Nat.Prime 3999999999991483157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 53, 35667154117697] }]) [cert35667154117697]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert9067 : Nat.Prime 9067 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1511] }]) [cert1511]

theorem cert1859771 : Nat.Prime 1859771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 29, 53] }])

theorem cert5545837123 : Nat.Prime 5545837123 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 7, 71, 1859771] }]) [cert1859771]

theorem cert3999999999991483069 : Nat.Prime 3999999999991483069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 947, 9067, 5545837123] }]) [cert9067, cert5545837123]

theorem cert3391 : Nat.Prime 3391 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 113] }])

theorem cert9697 : Nat.Prime 9697 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 101] }])

theorem cert1723 : Nat.Prime 1723 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 41] }])

theorem cert17231 : Nat.Prime 17231 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 1723] }]) [cert1723]

theorem cert103387 : Nat.Prime 103387 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17231] }]) [cert17231]

theorem cert15301277 : Nat.Prime 15301277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 103387] }]) [cert103387]

theorem cert3999999999991483051 : Nat.Prime 3999999999991483051 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 53, 3391, 9697, 15301277] }]) [cert3391, cert9697, cert15301277]

theorem cert184157 : Nat.Prime 184157 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 6577] }]) [cert6577]

theorem cert2490660024901297 : Nat.Prime 2490660024901297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 157, 229, 461, 184157] }]) [cert184157]

theorem cert3999999999991482983 : Nat.Prime 3999999999991482983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 73, 2490660024901297] }]) [cert2490660024901297]

theorem cert297023 : Nat.Prime 297023 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 23, 587] }])

theorem cert594047 : Nat.Prime 594047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 297023] }]) [cert297023]

theorem cert2251 : Nat.Prime 2251 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert49523 : Nat.Prime 49523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2251] }]) [cert2251]

theorem cert356268463 : Nat.Prime 356268463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 109, 49523] }]) [cert49523]

theorem cert3999999999991482901 : Nat.Prime 3999999999991482901 := by
  primality (cert := .witnesses [.lucas { root := 18, primeFactors := [2, 3, 5, 7, 594047, 356268463] }]) [cert594047, cert356268463]

theorem cert423587 : Nat.Prime 423587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 71, 157] }])

theorem cert28803917 : Nat.Prime 28803917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 423587] }]) [cert423587]

theorem cert12101 : Nat.Prime 12101 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11] }])

theorem cert24203 : Nat.Prime 24203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 12101] }]) [cert12101]

theorem cert48407 : Nat.Prime 48407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 24203] }]) [cert24203]

theorem cert34717500401 : Nat.Prime 34717500401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 163, 48407] }]) [cert48407]

theorem cert3999999999991482869 : Nat.Prime 3999999999991482869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 28803917, 34717500401] }]) [cert28803917, cert34717500401]

theorem cert1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])

theorem cert4229 : Nat.Prime 4229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 151] }])

theorem cert1203573401 : Nat.Prime 1203573401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1423, 4229] }]) [cert1423, cert4229]

theorem cert3999999999991482691 : Nat.Prime 3999999999991482691 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 7, 73, 431, 503, 1203573401] }]) [cert1203573401]

theorem cert12100727 : Nat.Prime 12100727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 31, 1613] }]) [cert1613]

theorem cert5531 : Nat.Prime 5531 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 79] }])

theorem cert44900659 : Nat.Prime 44900659 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 41, 5531] }]) [cert5531]

theorem cert3999999999991482667 : Nat.Prime 3999999999991482667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 409, 12100727, 44900659] }]) [cert12100727, cert44900659]

theorem cert6163 : Nat.Prime 6163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 79] }])

theorem cert36979 : Nat.Prime 36979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6163] }]) [cert6163]

theorem cert3328111 : Nat.Prime 3328111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 36979] }]) [cert36979]

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert368593 : Nat.Prime 368593 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 1097] }]) [cert1097]

theorem cert600941495039 : Nat.Prime 600941495039 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659, 1237, 368593] }]) [cert1237, cert368593]

theorem cert3999999999991482659 : Nat.Prime 3999999999991482659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3328111, 600941495039] }]) [cert3328111, cert600941495039]

theorem cert10133 : Nat.Prime 10133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 149] }])

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert21615287 : Nat.Prime 21615287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 97, 1447] }]) [cert1447]

theorem cert3999999999991482631 : Nat.Prime 3999999999991482631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 13, 43, 10133, 21615287] }]) [cert10133, cert21615287]

theorem cert3359 : Nat.Prime 3359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 73] }])

theorem cert116881 : Nat.Prime 116881 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 487] }])

theorem cert95238095237892443 : Nat.Prime 95238095237892443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 523, 727, 3359, 116881] }]) [cert3359, cert116881]

theorem cert3999999999991482607 : Nat.Prime 3999999999991482607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 95238095237892443] }]) [cert95238095237892443]

theorem cert9767 : Nat.Prime 9767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 257] }])

theorem cert1074371 : Nat.Prime 1074371 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11, 9767] }]) [cert9767]

theorem cert1678891 : Nat.Prime 1678891 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 191, 293] }])

theorem cert1772908897 : Nat.Prime 1772908897 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 1678891] }]) [cert1678891]

theorem cert10637453383 : Nat.Prime 10637453383 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1772908897] }]) [cert1772908897]

theorem cert3999999999991482551 : Nat.Prime 3999999999991482551 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7, 1074371, 10637453383] }]) [cert1074371, cert10637453383]

theorem cert24877 : Nat.Prime 24877 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 691] }])

theorem cert21145451 : Nat.Prime 21145451 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 17, 24877] }]) [cert24877]

theorem cert13121 : Nat.Prime 13121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 41] }])

theorem cert31527663641 : Nat.Prime 31527663641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 43, 127, 13121] }]) [cert13121]

theorem cert3999999999991482547 : Nat.Prime 3999999999991482547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 21145451, 31527663641] }]) [cert21145451, cert31527663641]

theorem cert2689 : Nat.Prime 2689 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7] }])

theorem cert12383662457 : Nat.Prime 12383662457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 59, 887, 2689] }]) [cert2689]

theorem cert3999999999991482541 : Nat.Prime 3999999999991482541 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 709, 2531, 12383662457] }]) [cert2531, cert12383662457]

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert15427 : Nat.Prime 15427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 857] }])

theorem cert9491 : Nat.Prime 9491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 73] }])

theorem cert303713 : Nat.Prime 303713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 9491] }]) [cert9491]

theorem cert562245654121 : Nat.Prime 562245654121 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 15427, 303713] }]) [cert15427, cert303713]

theorem cert29236774014293 : Nat.Prime 29236774014293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 562245654121] }]) [cert562245654121]

theorem cert3999999999991482503 : Nat.Prime 3999999999991482503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 1021, 29236774014293] }]) [cert1021, cert29236774014293]

theorem cert12713 : Nat.Prime 12713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 227] }])

theorem cert8317 : Nat.Prime 8317 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 11] }])

theorem cert23154529 : Nat.Prime 23154529 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 8317] }]) [cert8317]

end Rolled16Anchors
