import Mathlib.Tactic.Primality
namespace Rolled05Anchors
theorem cert28183 : Nat.Prime 28183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 61] }])

theorem cert2281 : Nat.Prime 2281 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19] }])

theorem cert13687 : Nat.Prime 13687 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2281] }]) [cert2281]

theorem cert15438937 : Nat.Prime 15438937 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 47, 13687] }]) [cert13687]

theorem cert92633623 : Nat.Prime 92633623 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 15438937] }]) [cert15438937]

theorem cert926336231 : Nat.Prime 926336231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 92633623] }]) [cert92633623]

theorem cert11116034773 : Nat.Prime 11116034773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 926336231] }]) [cert926336231]

theorem cert66696208639 : Nat.Prime 66696208639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11116034773] }]) [cert11116034773]

theorem cert3999999999899209937 : Nat.Prime 3999999999899209937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19, 28183, 66696208639] }]) [cert28183, cert66696208639]

theorem cert18701 : Nat.Prime 18701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 17] }])

theorem cert543241 : Nat.Prime 543241 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 503] }])

theorem cert3028721 : Nat.Prime 3028721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 131] }])

theorem cert3999999999899209931 : Nat.Prime 3999999999899209931 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13, 18701, 543241, 3028721] }]) [cert18701, cert543241, cert3028721]

theorem cert7243 : Nat.Prime 7243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 71] }])

theorem cert77587 : Nat.Prime 77587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 193] }])

theorem cert112139 : Nat.Prime 112139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 19, 227] }])

theorem cert3999999999899209927 : Nat.Prime 3999999999899209927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 149, 7243, 77587, 112139] }]) [cert7243, cert77587, cert112139]

theorem cert35353 : Nat.Prime 35353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 491] }])

theorem cert13831 : Nat.Prime 13831 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 461] }])

theorem cert6030317 : Nat.Prime 6030317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 13831] }]) [cert13831]

theorem cert426379593803 : Nat.Prime 426379593803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 35353, 6030317] }]) [cert35353, cert6030317]

theorem cert10928961748358497 : Nat.Prime 10928961748358497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 89, 426379593803] }]) [cert426379593803]

theorem cert3999999999899209903 : Nat.Prime 3999999999899209903 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 61, 10928961748358497] }]) [cert10928961748358497]

theorem cert124021 : Nat.Prime 124021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 53] }])

theorem cert7829 : Nat.Prime 7829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 103] }])

theorem cert3894301181 : Nat.Prime 3894301181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11, 17, 19, 7829] }]) [cert7829]

theorem cert3999999999899209883 : Nat.Prime 3999999999899209883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 101, 124021, 3894301181] }]) [cert124021, cert3894301181]

theorem cert25037 : Nat.Prime 25037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 569] }])

theorem cert150223 : Nat.Prime 150223 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 25037] }]) [cert25037]

theorem cert901339 : Nat.Prime 901339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 150223] }]) [cert150223]

theorem cert57641 : Nat.Prime 57641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 131] }])

theorem cert3227897 : Nat.Prime 3227897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 57641] }]) [cert57641]

theorem cert432538199 : Nat.Prime 432538199 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 67, 3227897] }]) [cert3227897]

theorem cert3999999999899209861 : Nat.Prime 3999999999899209861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 901339, 432538199] }]) [cert901339, cert432538199]

theorem cert1543 : Nat.Prime 1543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 257] }])

theorem cert6173 : Nat.Prime 6173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1543] }]) [cert1543]

theorem cert12347 : Nat.Prime 12347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6173] }]) [cert6173]

theorem cert1571 : Nat.Prime 1571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 157] }])

theorem cert127144951217 : Nat.Prime 127144951217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47, 281, 383, 1571] }]) [cert1571]

theorem cert3999999999899209853 : Nat.Prime 3999999999899209853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 12347, 127144951217] }]) [cert12347, cert127144951217]

theorem cert6376679 : Nat.Prime 6376679 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 11, 47, 881] }])

theorem cert1847 : Nat.Prime 1847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 71] }])

theorem cert9619177 : Nat.Prime 9619177 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 31, 1847] }]) [cert1847]

theorem cert1999999999949604899 : Nat.Prime 1999999999949604899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 137, 6376679, 9619177] }]) [cert6376679, cert9619177]

theorem cert3999999999899209799 : Nat.Prime 3999999999899209799 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 1999999999949604899] }]) [cert1999999999949604899]

theorem cert1321 : Nat.Prime 1321 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11] }])

theorem cert29063 : Nat.Prime 29063 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 1321] }]) [cert1321]

theorem cert39749 : Nat.Prime 39749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 523] }])

theorem cert2016129032207263 : Nat.Prime 2016129032207263 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 19, 29063, 39749] }]) [cert29063, cert39749]

theorem cert3999999999899209793 : Nat.Prime 3999999999899209793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 2016129032207263] }]) [cert2016129032207263]

theorem cert1163 : Nat.Prime 1163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 83] }])

theorem cert4217 : Nat.Prime 4217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 31] }])

theorem cert25303 : Nat.Prime 25303 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4217] }]) [cert4217]

theorem cert38373315257 : Nat.Prime 38373315257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163, 1163, 25303] }]) [cert1163, cert25303]

theorem cert3999999999899209729 : Nat.Prime 3999999999899209729 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 499, 38373315257] }]) [cert38373315257]

theorem cert25163 : Nat.Prime 25163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 547] }])

theorem cert36888959 : Nat.Prime 36888959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 733, 25163] }]) [cert25163]

theorem cert195274360471549 : Nat.Prime 195274360471549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 503, 877, 36888959] }]) [cert36888959]

theorem cert3999999999899209717 : Nat.Prime 3999999999899209717 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 569, 195274360471549] }]) [cert195274360471549]

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert6199 : Nat.Prime 6199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1033] }]) [cert1033]

theorem cert4421 : Nat.Prime 4421 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 17] }])

theorem cert2419993 : Nat.Prime 2419993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 29, 61] }])

theorem cert898698280453 : Nat.Prime 898698280453 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 4421, 2419993] }]) [cert4421, cert2419993]

theorem cert3999999999899209547 : Nat.Prime 3999999999899209547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 359, 6199, 898698280453] }]) [cert6199, cert898698280453]

theorem cert1900273 : Nat.Prime 1900273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 59, 61] }])

theorem cert15141420870553 : Nat.Prime 15141420870553 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 37, 997, 1900273] }]) [cert1900273]

theorem cert25316455695564617 : Nat.Prime 25316455695564617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 19, 15141420870553] }]) [cert15141420870553]

theorem cert3999999999899209487 : Nat.Prime 3999999999899209487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 79, 25316455695564617] }]) [cert25316455695564617]

theorem cert1759 : Nat.Prime 1759 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 293] }])

theorem cert1613 : Nat.Prime 1613 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])

theorem cert38713 : Nat.Prime 38713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1613] }]) [cert1613]

theorem cert16111 : Nat.Prime 16111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 179] }])

theorem cert289999 : Nat.Prime 289999 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 16111] }]) [cert16111]

theorem cert3999999999899209483 : Nat.Prime 3999999999899209483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 1759, 38713, 289999] }]) [cert1759, cert38713, cert289999]

theorem cert5821 : Nat.Prime 5821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 97] }])

theorem cert284701 : Nat.Prime 284701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 73] }])

theorem cert1708207 : Nat.Prime 1708207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 284701] }]) [cert284701]

theorem cert43649 : Nat.Prime 43649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31] }])

theorem cert87299 : Nat.Prime 87299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43649] }]) [cert43649]

theorem cert2793569 : Nat.Prime 2793569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 87299] }]) [cert87299]

theorem cert3999999999899209393 : Nat.Prime 3999999999899209393 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5821, 1708207, 2793569] }]) [cert5821, cert1708207, cert2793569]

theorem cert6791 : Nat.Prime 6791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 97] }])

theorem cert177431 : Nat.Prime 177431 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 1613] }]) [cert1613]

theorem cert12065309 : Nat.Prime 12065309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 177431] }]) [cert177431]

theorem cert1616751407 : Nat.Prime 1616751407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 12065309] }]) [cert12065309]

theorem cert48502542211 : Nat.Prime 48502542211 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 1616751407] }]) [cert1616751407]

theorem cert2231116941707 : Nat.Prime 2231116941707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 48502542211] }]) [cert48502542211]

theorem cert13386701650243 : Nat.Prime 13386701650243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2231116941707] }]) [cert2231116941707]

theorem cert3999999999899209373 : Nat.Prime 3999999999899209373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 6791, 13386701650243] }]) [cert6791, cert13386701650243]

theorem cert9157 : Nat.Prime 9157 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 109] }])

theorem cert36629 : Nat.Prime 36629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9157] }]) [cert9157]

theorem cert101399 : Nat.Prime 101399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 419] }])

theorem cert811193 : Nat.Prime 811193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101399] }]) [cert101399]

theorem cert3999999999899209333 : Nat.Prime 3999999999899209333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 37, 83, 281, 36629, 811193] }]) [cert36629, cert811193]

theorem cert11113 : Nat.Prime 11113 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 463] }])

theorem cert10847 : Nat.Prime 10847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 17, 29] }])

theorem cert390493 : Nat.Prime 390493 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 10847] }]) [cert10847]

theorem cert460417 : Nat.Prime 460417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 109] }])

theorem cert3999999999899209307 : Nat.Prime 3999999999899209307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 13, 11113, 390493, 460417] }]) [cert11113, cert390493, cert460417]

theorem cert29026741 : Nat.Prime 29026741 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 607, 797] }])

theorem cert4081871 : Nat.Prime 4081871 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 13, 17, 1847] }]) [cert1847]

theorem cert17225495621 : Nat.Prime 17225495621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 211, 4081871] }]) [cert4081871]

theorem cert3999999999899209289 : Nat.Prime 3999999999899209289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29026741, 17225495621] }]) [cert29026741, cert17225495621]

theorem cert2713 : Nat.Prime 2713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 113] }])

theorem cert2351 : Nat.Prime 2351 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 47] }])

theorem cert4703 : Nat.Prime 4703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2351] }]) [cert2351]

theorem cert56437 : Nat.Prime 56437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4703] }]) [cert4703]

theorem cert225749 : Nat.Prime 225749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 56437] }]) [cert56437]

theorem cert5527 : Nat.Prime 5527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 307] }])

theorem cert486377 : Nat.Prime 486377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 5527] }]) [cert5527]

theorem cert3265535179 : Nat.Prime 3265535179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 373, 486377] }]) [cert486377]

theorem cert3999999999899209247 : Nat.Prime 3999999999899209247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2713, 225749, 3265535179] }]) [cert2713, cert225749, cert3265535179]

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert10531 : Nat.Prime 10531 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])

theorem cert51853 : Nat.Prime 51853 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 29, 149] }])

theorem cert8072578747 : Nat.Prime 8072578747 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 51853] }]) [cert51853]

theorem cert145306417447 : Nat.Prime 145306417447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 8072578747] }]) [cert8072578747]

theorem cert3999999999899209199 : Nat.Prime 3999999999899209199 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 1307, 10531, 145306417447] }]) [cert1307, cert10531, cert145306417447]

theorem cert2297969 : Nat.Prime 2297969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 41, 113] }])

theorem cert16363 : Nat.Prime 16363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert5170709 : Nat.Prime 5170709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 16363] }]) [cert16363]

theorem cert41365673 : Nat.Prime 41365673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5170709] }]) [cert5170709]

theorem cert950570342181371 : Nat.Prime 950570342181371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2297969, 41365673] }]) [cert2297969, cert41365673]

theorem cert3999999999899209169 : Nat.Prime 3999999999899209169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 263, 950570342181371] }]) [cert950570342181371]

theorem cert2417 : Nat.Prime 2417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 151] }])

theorem cert5449 : Nat.Prime 5449 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 227] }])

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert12613 : Nat.Prime 12613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1051] }]) [cert1051]

theorem cert18692467 : Nat.Prime 18692467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19, 12613] }]) [cert12613]

theorem cert3999999999899209129 : Nat.Prime 3999999999899209129 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 677, 2417, 5449, 18692467] }]) [cert2417, cert5449, cert18692467]

theorem cert5051 : Nat.Prime 5051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 101] }])

theorem cert15329 : Nat.Prime 15329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 479] }])

theorem cert30627343 : Nat.Prime 30627343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 15329] }]) [cert15329]

theorem cert183764059 : Nat.Prime 183764059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 30627343] }]) [cert30627343]

theorem cert3999999999899209069 : Nat.Prime 3999999999899209069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 349, 5051, 183764059] }]) [cert5051, cert183764059]

theorem cert157747 : Nat.Prime 157747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 431] }])

theorem cert1553 : Nat.Prime 1553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97] }])

theorem cert9967 : Nat.Prime 9967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 151] }])

theorem cert39869 : Nat.Prime 39869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9967] }]) [cert9967]

theorem cert264136032163 : Nat.Prime 264136032163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 79, 1553, 39869] }]) [cert1553, cert39869]

theorem cert3999999999899209057 : Nat.Prime 3999999999899209057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 157747, 264136032163] }]) [cert157747, cert264136032163]

theorem cert200569 : Nat.Prime 200569 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 61, 137] }])

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert23203 : Nat.Prime 23203 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1289] }]) [cert1289]

theorem cert669731393 : Nat.Prime 669731393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 41, 23203] }]) [cert23203]

theorem cert3999999999899209027 : Nat.Prime 3999999999899209027 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 709, 200569, 669731393] }]) [cert200569, cert669731393]

theorem cert17683 : Nat.Prime 17683 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 421] }])

theorem cert3109 : Nat.Prime 3109 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 37] }])

theorem cert429043 : Nat.Prime 429043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 3109] }]) [cert3109]

theorem cert35181527 : Nat.Prime 35181527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 429043] }]) [cert429043]

theorem cert99999999997480223 : Nat.Prime 99999999997480223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 179, 449, 17683, 35181527] }]) [cert17683, cert35181527]

theorem cert1999999999949604461 : Nat.Prime 1999999999949604461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 99999999997480223] }]) [cert99999999997480223]

theorem cert3999999999899208923 : Nat.Prime 3999999999899208923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999949604461] }]) [cert1999999999949604461]

theorem cert14723 : Nat.Prime 14723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 433] }])

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert2213 : Nat.Prime 2213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 79] }])

theorem cert1646473 : Nat.Prime 1646473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 2213] }]) [cert2213]

theorem cert9878839 : Nat.Prime 9878839 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1646473] }]) [cert1646473]

theorem cert4381996130587 : Nat.Prime 4381996130587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 1297, 9878839] }]) [cert1297, cert9878839]

theorem cert3999999999899208863 : Nat.Prime 3999999999899208863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 14723, 4381996130587] }]) [cert14723, cert4381996130587]

theorem cert168037 : Nat.Prime 168037 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 11, 19, 67] }])

theorem cert7867 : Nat.Prime 7867 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 23] }])

theorem cert928307 : Nat.Prime 928307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 7867] }]) [cert7867]

theorem cert986257 : Nat.Prime 986257 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 761] }])

theorem cert3999999999899208839 : Nat.Prime 3999999999899208839 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 168037, 928307, 986257] }]) [cert168037, cert928307, cert986257]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert1913 : Nat.Prime 1913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])

theorem cert72617 : Nat.Prime 72617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 313] }])

theorem cert199999999994960441 : Nat.Prime 199999999994960441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 31, 59, 1789, 1913, 72617] }]) [cert1789, cert1913, cert72617]

theorem cert3999999999899208821 : Nat.Prime 3999999999899208821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199999999994960441] }]) [cert199999999994960441]

theorem cert6478273 : Nat.Prime 6478273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 163] }])

theorem cert10067 : Nat.Prime 10067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 719] }])

theorem cert684557 : Nat.Prime 684557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 10067] }]) [cert10067]

theorem cert8124322477 : Nat.Prime 8124322477 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 43, 684557] }]) [cert684557]

theorem cert3999999999899208797 : Nat.Prime 3999999999899208797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 6478273, 8124322477] }]) [cert6478273, cert8124322477]

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert2459 : Nat.Prime 2459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1229] }]) [cert1229]

theorem cert4919 : Nat.Prime 4919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 2459] }]) [cert2459]

theorem cert19867 : Nat.Prime 19867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 43] }])

theorem cert18353 : Nat.Prime 18353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 37] }])

theorem cert487272151 : Nat.Prime 487272151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 59, 18353] }]) [cert18353]

theorem cert3999999999899208733 : Nat.Prime 3999999999899208733 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 4919, 19867, 487272151] }]) [cert4919, cert19867, cert487272151]

theorem cert1657 : Nat.Prime 1657 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23] }])

theorem cert39769 : Nat.Prime 39769 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 1657] }]) [cert1657]

theorem cert4889 : Nat.Prime 4889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 47] }])

theorem cert303119 : Nat.Prime 303119 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 31, 4889] }]) [cert4889]

theorem cert1151 : Nat.Prime 1151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 23] }])

theorem cert1595287 : Nat.Prime 1595287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 1151] }]) [cert1151]

theorem cert1999999999949604329 : Nat.Prime 1999999999949604329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 39769, 303119, 1595287] }]) [cert39769, cert303119, cert1595287]

theorem cert3999999999899208659 : Nat.Prime 3999999999899208659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999949604329] }]) [cert1999999999949604329]

theorem cert2089 : Nat.Prime 2089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29] }])

theorem cert87739 : Nat.Prime 87739 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 2089] }]) [cert2089]

theorem cert2311 : Nat.Prime 2311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert216289 : Nat.Prime 216289 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 751] }])

theorem cert1999375517 : Nat.Prime 1999375517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2311, 216289] }]) [cert2311, cert216289]

theorem cert3999999999899208527 : Nat.Prime 3999999999899208527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 877, 87739, 1999375517] }]) [cert87739, cert1999375517]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert2099 : Nat.Prime 2099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1049] }]) [cert1049]

theorem cert37783 : Nat.Prime 37783 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2099] }]) [cert2099]

theorem cert1597 : Nat.Prime 1597 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 19] }])

theorem cert37753081 : Nat.Prime 37753081 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 197, 1597] }]) [cert1597]

theorem cert3999999999899208523 : Nat.Prime 3999999999899208523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 179, 373, 37783, 37753081] }]) [cert37783, cert37753081]

theorem cert1601 : Nat.Prime 1601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert5248079 : Nat.Prime 5248079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 149, 1601] }]) [cert1601]

theorem cert12007 : Nat.Prime 12007 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 23, 29] }])

theorem cert20820139 : Nat.Prime 20820139 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 12007] }]) [cert12007]

theorem cert3999999999899208449 : Nat.Prime 3999999999899208449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13, 5248079, 20820139] }]) [cert5248079, cert20820139]

theorem cert2531 : Nat.Prime 2531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 23] }])

theorem cert15187 : Nat.Prime 15187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2531] }]) [cert2531]

theorem cert18089 : Nat.Prime 18089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 19] }])

theorem cert148347527221 : Nat.Prime 148347527221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 15187, 18089] }]) [cert15187, cert18089]

theorem cert1004016064231729 : Nat.Prime 1004016064231729 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47, 148347527221] }]) [cert148347527221]

theorem cert3999999999899208337 : Nat.Prime 3999999999899208337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83, 1004016064231729] }]) [cert1004016064231729]

theorem cert8017 : Nat.Prime 8017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 167] }])

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert2063 : Nat.Prime 2063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1031] }]) [cert1031]

theorem cert4127 : Nat.Prime 4127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2063] }]) [cert2063]

theorem cert16871177 : Nat.Prime 16871177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 73, 4127] }]) [cert4127]

theorem cert181432637459 : Nat.Prime 181432637459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 283, 16871177] }]) [cert16871177]

theorem cert3999999999899208251 : Nat.Prime 3999999999899208251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 8017, 181432637459] }]) [cert8017, cert181432637459]

theorem cert1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])

theorem cert6703 : Nat.Prime 6703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1117] }]) [cert1117]

theorem cert3907 : Nat.Prime 3907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 31] }])

theorem cert3117787 : Nat.Prime 3117787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 3907] }]) [cert3907]

theorem cert854273639 : Nat.Prime 854273639 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 137, 3117787] }]) [cert3117787]

theorem cert225528240697 : Nat.Prime 225528240697 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 854273639] }]) [cert854273639]

theorem cert3999999999899208187 : Nat.Prime 3999999999899208187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 6703, 225528240697] }]) [cert6703, cert225528240697]

theorem cert74413 : Nat.Prime 74413 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 53] }])

theorem cert5749 : Nat.Prime 5749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 479] }])

theorem cert4679687 : Nat.Prime 4679687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 37, 5749] }]) [cert5749]

theorem cert3999999999899208157 : Nat.Prime 3999999999899208157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 113, 197, 74413, 4679687] }]) [cert74413, cert4679687]

theorem cert1973 : Nat.Prime 1973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])

theorem cert3947 : Nat.Prime 3947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1973] }]) [cert1973]

theorem cert5659 : Nat.Prime 5659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 41] }])

theorem cert14419 : Nat.Prime 14419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89] }])

theorem cert38333 : Nat.Prime 38333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 37] }])

theorem cert2069983 : Nat.Prime 2069983 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 38333] }]) [cert38333]

theorem cert3999999999899208127 : Nat.Prime 3999999999899208127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3947, 5659, 14419, 2069983] }]) [cert3947, cert5659, cert14419, cert2069983]

theorem cert654067 : Nat.Prime 654067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29, 179] }])

theorem cert2347 : Nat.Prime 2347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])

theorem cert33427 : Nat.Prime 33427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 619] }])

theorem cert5021002817 : Nat.Prime 5021002817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2347, 33427] }]) [cert2347, cert33427]

theorem cert3999999999899208103 : Nat.Prime 3999999999899208103 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 29, 654067, 5021002817] }]) [cert654067, cert5021002817]

theorem cert7691 : Nat.Prime 7691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 769] }])

theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])

theorem cert1811 : Nat.Prime 1811 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 181] }])

theorem cert3763259 : Nat.Prime 3763259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1039, 1811] }]) [cert1039, cert1811]

theorem cert170520791809 : Nat.Prime 170520791809 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 59, 3763259] }]) [cert3763259]

theorem cert3999999999899207951 : Nat.Prime 3999999999899207951 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 61, 7691, 170520791809] }]) [cert7691, cert170520791809]

theorem cert4721 : Nat.Prime 4721 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 59] }])

theorem cert4549627 : Nat.Prime 4549627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 53, 251] }])

theorem cert1283 : Nat.Prime 1283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 641] }])

theorem cert862177 : Nat.Prime 862177 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 1283] }]) [cert1283]

theorem cert31038373 : Nat.Prime 31038373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 862177] }]) [cert862177]

theorem cert3999999999899207947 : Nat.Prime 3999999999899207947 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4721, 4549627, 31038373] }]) [cert4721, cert4549627, cert31038373]

theorem cert1166021 : Nat.Prime 1166021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173, 337] }])

theorem cert4831 : Nat.Prime 4831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] }])

theorem cert86959 : Nat.Prime 86959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4831] }]) [cert4831]

theorem cert379141241 : Nat.Prime 379141241 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 109, 86959] }]) [cert86959]

end Rolled05Anchors
