import Mathlib.Tactic.Primality
namespace Rolled09Anchors
theorem cert6247 : Nat.Prime 6247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 347] }])

theorem cert3049 : Nat.Prime 3049 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 127] }])

theorem cert2777303611 : Nat.Prime 2777303611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29, 349, 3049] }]) [cert3049]

theorem cert3999999999932764351 : Nat.Prime 3999999999932764351 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 29, 53, 6247, 2777303611] }]) [cert6247, cert2777303611]

theorem cert3533 : Nat.Prime 3533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 883] }])

theorem cert149173 : Nat.Prime 149173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 401] }])

theorem cert525348043069709 : Nat.Prime 525348043069709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 107, 137, 3533, 149173] }]) [cert3533, cert149173]

theorem cert3999999999932764327 : Nat.Prime 3999999999932764327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 525348043069709] }]) [cert525348043069709]

theorem cert28703 : Nat.Prime 28703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 127] }])

theorem cert25759 : Nat.Prime 25759 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53] }])

theorem cert30910801 : Nat.Prime 30910801 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 25759] }]) [cert25759]

theorem cert35732885957 : Nat.Prime 35732885957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 30910801] }]) [cert30910801]

theorem cert69679127616151 : Nat.Prime 69679127616151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 35732885957] }]) [cert35732885957]

theorem cert3999999999932764307 : Nat.Prime 3999999999932764307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 28703, 69679127616151] }]) [cert28703, cert69679127616151]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert3617 : Nat.Prime 3617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113] }])

theorem cert77649757 : Nat.Prime 77649757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1789, 3617] }]) [cert1789, cert3617]

theorem cert4481 : Nat.Prime 4481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7] }])

theorem cert93321307 : Nat.Prime 93321307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 89, 4481] }]) [cert4481]

theorem cert3999999999932764249 : Nat.Prime 3999999999932764249 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 23, 77649757, 93321307] }]) [cert77649757, cert93321307]

theorem cert3319 : Nat.Prime 3319 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 79] }])

theorem cert5791 : Nat.Prime 5791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 193] }])

theorem cert3343 : Nat.Prime 3343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 557] }])

theorem cert533623033 : Nat.Prime 533623033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 739, 3343] }]) [cert3343]

theorem cert3999999999932764231 : Nat.Prime 3999999999932764231 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 5, 13, 3319, 5791, 533623033] }]) [cert3319, cert5791, cert533623033]

theorem cert13463 : Nat.Prime 13463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 127] }])

theorem cert4243 : Nat.Prime 4243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 101] }])

theorem cert1135223137 : Nat.Prime 1135223137 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 929, 4243] }]) [cert4243]

theorem cert1375515818408791 : Nat.Prime 1375515818408791 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 13463, 1135223137] }]) [cert13463, cert1135223137]

theorem cert3999999999932764229 : Nat.Prime 3999999999932764229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 727, 1375515818408791] }]) [cert1375515818408791]

theorem cert188431 : Nat.Prime 188431 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 571] }])

theorem cert21913017853 : Nat.Prime 21913017853 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 881, 188431] }]) [cert188431]

theorem cert4329004328931563 : Nat.Prime 4329004328931563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 103, 137, 21913017853] }]) [cert21913017853]

theorem cert3999999999932764213 : Nat.Prime 3999999999932764213 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 7, 11, 4329004328931563] }]) [cert4329004328931563]

theorem cert4668397 : Nat.Prime 4668397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 563, 691] }])

theorem cert3557 : Nat.Prime 3557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 127] }])

theorem cert241877 : Nat.Prime 241877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 3557] }]) [cert3557]

theorem cert11610097 : Nat.Prime 11610097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 241877] }]) [cert241877]

theorem cert399999999993276421 : Nat.Prime 399999999993276421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 41, 4668397, 11610097] }]) [cert4668397, cert11610097]

theorem cert3999999999932764211 : Nat.Prime 3999999999932764211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 399999999993276421] }]) [cert399999999993276421]

theorem cert666666666655460701 : Nat.Prime 666666666655460701 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 41, 4668397, 11610097] }]) [cert4668397, cert11610097]

theorem cert3999999999932764207 : Nat.Prime 3999999999932764207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666655460701] }]) [cert666666666655460701]

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert5923 : Nat.Prime 5923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 47] }])

theorem cert882157 : Nat.Prime 882157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 41, 163] }])

theorem cert3999999999932764189 : Nat.Prime 3999999999932764189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 907, 1901, 5923, 882157] }]) [cert1901, cert5923, cert882157]

theorem cert11579 : Nat.Prime 11579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 827] }])

theorem cert23159 : Nat.Prime 23159 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11579] }]) [cert11579]

theorem cert70097008651 : Nat.Prime 70097008651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 127, 263, 823] }])

theorem cert1962716242229 : Nat.Prime 1962716242229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 70097008651] }]) [cert70097008651]

theorem cert3999999999932764169 : Nat.Prime 3999999999932764169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23159, 1962716242229] }]) [cert23159, cert1962716242229]

theorem cert50261 : Nat.Prime 50261 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 359] }])

theorem cert242819 : Nat.Prime 242819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 167, 727] }])

theorem cert307894493 : Nat.Prime 307894493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 317, 242819] }]) [cert242819]

theorem cert442136491949 : Nat.Prime 442136491949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 359, 307894493] }]) [cert307894493]

theorem cert3999999999932764021 : Nat.Prime 3999999999932764021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 50261, 442136491949] }]) [cert50261, cert442136491949]

theorem cert9437 : Nat.Prime 9437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 337] }])

theorem cert358607 : Nat.Prime 358607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 9437] }]) [cert9437]

theorem cert186823488791 : Nat.Prime 186823488791 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 59, 883, 358607] }]) [cert358607]

theorem cert64516129031173613 : Nat.Prime 64516129031173613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 29, 229, 186823488791] }]) [cert186823488791]

theorem cert3999999999932764007 : Nat.Prime 3999999999932764007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 64516129031173613] }]) [cert64516129031173613]

theorem cert1571 : Nat.Prime 1571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 157] }])

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert2819 : Nat.Prime 2819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1409] }]) [cert1409]

theorem cert5639 : Nat.Prime 5639 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2819] }]) [cert2819]

theorem cert4801 : Nat.Prime 4801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert6039659 : Nat.Prime 6039659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37, 4801] }]) [cert4801]

theorem cert3999999999932763961 : Nat.Prime 3999999999932763961 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 7, 89, 1571, 5639, 6039659] }]) [cert1571, cert5639, cert6039659]

theorem cert6472491909276317 : Nat.Prime 6472491909276317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 137, 21913017853] }]) [cert21913017853]

theorem cert3999999999932763907 : Nat.Prime 3999999999932763907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103, 6472491909276317] }]) [cert6472491909276317]

theorem cert2011 : Nat.Prime 2011 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 67] }])

theorem cert9281 : Nat.Prime 9281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29] }])

theorem cert213351629 : Nat.Prime 213351629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 821, 9281] }]) [cert9281]

theorem cert11494252873370011 : Nat.Prime 11494252873370011 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 19, 47, 2011, 213351629] }]) [cert2011, cert213351629]

theorem cert3999999999932763829 : Nat.Prime 3999999999932763829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 11494252873370011] }]) [cert11494252873370011]

theorem cert200571991 : Nat.Prime 200571991 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 83, 109, 739] }])

theorem cert3999999999932763821 : Nat.Prime 3999999999932763821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 31, 53, 277, 313, 200571991] }]) [cert200571991]

theorem cert1123 : Nat.Prime 1123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

theorem cert40429 : Nat.Prime 40429 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 1123] }]) [cert1123]

theorem cert5278429391 : Nat.Prime 5278429391 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 13, 23, 229, 593] }])

theorem cert3999999999932763817 : Nat.Prime 3999999999932763817 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 71, 40429, 5278429391] }]) [cert40429, cert5278429391]

theorem cert27647 : Nat.Prime 27647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 601] }])

theorem cert1709 : Nat.Prime 1709 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])

theorem cert17411293 : Nat.Prime 17411293 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 283, 1709] }]) [cert1709]

theorem cert962740035143 : Nat.Prime 962740035143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 27647, 17411293] }]) [cert27647, cert17411293]

theorem cert11552880421717 : Nat.Prime 11552880421717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 962740035143] }]) [cert962740035143]

theorem cert3999999999932763779 : Nat.Prime 3999999999932763779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 3533, 11552880421717] }]) [cert3533, cert11552880421717]

theorem cert1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])

theorem cert122203 : Nat.Prime 122203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 73] }])

theorem cert17352827 : Nat.Prime 17352827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 122203] }]) [cert122203]

theorem cert3999999999932763751 : Nat.Prime 3999999999932763751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 11, 17, 1423, 17352827] }]) [cert1423, cert17352827]

theorem cert18481 : Nat.Prime 18481 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert2735189 : Nat.Prime 2735189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 18481] }]) [cert18481]

theorem cert1627 : Nat.Prime 1627 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 271] }])

theorem cert1218684827 : Nat.Prime 1218684827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 607, 617, 1627] }]) [cert1627]

theorem cert33333333332773031 : Nat.Prime 33333333332773031 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 5, 2735189, 1218684827] }]) [cert2735189, cert1218684827]

theorem cert399999999993276373 : Nat.Prime 399999999993276373 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 33333333332773031] }]) [cert33333333332773031]

theorem cert3999999999932763731 : Nat.Prime 3999999999932763731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 399999999993276373] }]) [cert399999999993276373]

theorem cert411337 : Nat.Prime 411337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 197] }])

theorem cert3037 : Nat.Prime 3037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23] }])

theorem cert261971621 : Nat.Prime 261971621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 227, 3037] }]) [cert3037]

theorem cert5239432421 : Nat.Prime 5239432421 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 261971621] }]) [cert261971621]

theorem cert3999999999932763713 : Nat.Prime 3999999999932763713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 411337, 5239432421] }]) [cert411337, cert5239432421]

theorem cert360637 : Nat.Prime 360637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 733] }])

theorem cert1442549 : Nat.Prime 1442549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 360637] }]) [cert360637]

theorem cert230833 : Nat.Prime 230833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 229] }])

theorem cert607552457 : Nat.Prime 607552457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47, 230833] }]) [cert230833]

theorem cert3999999999932763653 : Nat.Prime 3999999999932763653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 163, 1442549, 607552457] }]) [cert1442549, cert607552457]

theorem cert2371 : Nat.Prime 2371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79] }])

theorem cert113809 : Nat.Prime 113809 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 2371] }]) [cert2371]

theorem cert78301 : Nat.Prime 78301 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 29] }])

theorem cert7047091 : Nat.Prime 7047091 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 78301] }]) [cert78301]

theorem cert3999999999932763649 : Nat.Prime 3999999999932763649 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 17, 191, 113809, 7047091] }]) [cert113809, cert7047091]

theorem cert13605442176642053 : Nat.Prime 13605442176642053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 103, 137, 21913017853] }]) [cert21913017853]

theorem cert3999999999932763583 : Nat.Prime 3999999999932763583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13605442176642053] }]) [cert13605442176642053]

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert8423 : Nat.Prime 8423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4211] }]) [cert4211]

theorem cert238398685561 : Nat.Prime 238398685561 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 7, 19, 83, 239, 251] }])

theorem cert3999999999932763577 : Nat.Prime 3999999999932763577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83, 8423, 238398685561] }]) [cert8423, cert238398685561]

theorem cert2543 : Nat.Prime 2543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 41] }])

theorem cert6311 : Nat.Prime 6311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 631] }])

theorem cert15263 : Nat.Prime 15263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 587] }])

theorem cert6742735511 : Nat.Prime 6742735511 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 7, 6311, 15263] }]) [cert6311, cert15263]

theorem cert13485471023 : Nat.Prime 13485471023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 6742735511] }]) [cert6742735511]

theorem cert5825723481937 : Nat.Prime 5825723481937 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13485471023] }]) [cert13485471023]

theorem cert3999999999932763571 : Nat.Prime 3999999999932763571 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 2543, 5825723481937] }]) [cert2543, cert5825723481937]

theorem cert23747 : Nat.Prime 23747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 383] }])

theorem cert1773330973 : Nat.Prime 1773330973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 127, 23747] }]) [cert23747]

theorem cert18018018017715151 : Nat.Prime 18018018017715151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 67, 337, 1773330973] }]) [cert1773330973]

theorem cert3999999999932763523 : Nat.Prime 3999999999932763523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 18018018017715151] }]) [cert18018018017715151]

theorem cert3017557 : Nat.Prime 3017557 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 109, 769] }])

theorem cert1496708273 : Nat.Prime 1496708273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 3017557] }]) [cert3017557]

theorem cert242466740227 : Nat.Prime 242466740227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1496708273] }]) [cert1496708273]

theorem cert3999999999932763517 : Nat.Prime 3999999999932763517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 863, 242466740227] }]) [cert242466740227]

theorem cert3677 : Nat.Prime 3677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 919] }])

theorem cert2029 : Nat.Prime 2029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13] }])

theorem cert8117 : Nat.Prime 8117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2029] }]) [cert2029]

theorem cert3230567 : Nat.Prime 3230567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 199, 8117] }]) [cert8117]

theorem cert543921675269617 : Nat.Prime 543921675269617 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 67, 277, 3230567] }]) [cert3230567]

theorem cert3999999999932763419 : Nat.Prime 3999999999932763419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3677, 543921675269617] }]) [cert3677, cert543921675269617]

theorem cert4093 : Nat.Prime 4093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31] }])

theorem cert13669 : Nat.Prime 13669 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 67] }])

theorem cert1699 : Nat.Prime 1699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 283] }])

theorem cert51068543 : Nat.Prime 51068543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 113, 1699] }]) [cert1699]

theorem cert3999999999932763401 : Nat.Prime 3999999999932763401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 4093, 13669, 51068543] }]) [cert4093, cert13669, cert51068543]

theorem cert9001 : Nat.Prime 9001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert108013 : Nat.Prime 108013 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 9001] }]) [cert9001]

theorem cert9073093 : Nat.Prime 9073093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 108013] }]) [cert108013]

theorem cert24225158311 : Nat.Prime 24225158311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 89, 9073093] }]) [cert9073093]

theorem cert10319917440487 : Nat.Prime 10319917440487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71, 24225158311] }]) [cert24225158311]

theorem cert1960784313692531 : Nat.Prime 1960784313692531 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 19, 10319917440487] }]) [cert10319917440487]

theorem cert3999999999932763241 : Nat.Prime 3999999999932763241 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 17, 1960784313692531] }]) [cert1960784313692531]

theorem cert1697 : Nat.Prime 1697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53] }])

theorem cert4691 : Nat.Prime 4691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 67] }])

theorem cert892733 : Nat.Prime 892733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 4211] }]) [cert4211]

theorem cert92131831067 : Nat.Prime 92131831067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 4691, 892733] }]) [cert4691, cert892733]

theorem cert3999999999932763217 : Nat.Prime 3999999999932763217 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 41, 1697, 92131831067] }]) [cert1697, cert92131831067]

theorem cert3643 : Nat.Prime 3643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 607] }])

theorem cert23447 : Nat.Prime 23447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 617] }])

theorem cert3539 : Nat.Prime 3539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 61] }])

theorem cert7079 : Nat.Prime 7079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3539] }]) [cert3539]

theorem cert594637 : Nat.Prime 594637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 7079] }]) [cert7079]

theorem cert27353303 : Nat.Prime 27353303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 594637] }]) [cert594637]

theorem cert548998078497497 : Nat.Prime 548998078497497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 107, 23447, 27353303] }]) [cert23447, cert27353303]

theorem cert3999999999932763143 : Nat.Prime 3999999999932763143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3643, 548998078497497] }]) [cert3643, cert548998078497497]

theorem cert8883677131489 : Nat.Prime 8883677131489 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 31, 131, 137, 18481] }]) [cert18481]

theorem cert333333333327730259 : Nat.Prime 333333333327730259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 257, 8883677131489] }]) [cert8883677131489]

theorem cert3999999999932763109 : Nat.Prime 3999999999932763109 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 333333333327730259] }]) [cert333333333327730259]

theorem cert98893 : Nat.Prime 98893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 67] }])

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert98321 : Nat.Prime 98321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1229] }]) [cert1229]

theorem cert196643 : Nat.Prime 196643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 98321] }]) [cert98321]

theorem cert2089 : Nat.Prime 2089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29] }])

theorem cert12855707 : Nat.Prime 12855707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 181, 2089] }]) [cert2089]

theorem cert3999999999932763089 : Nat.Prime 3999999999932763089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 98893, 196643, 12855707] }]) [cert98893, cert196643, cert12855707]

theorem cert102673 : Nat.Prime 102673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 31] }])

theorem cert149441 : Nat.Prime 149441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 467] }])

theorem cert1917545541674383 : Nat.Prime 1917545541674383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 131, 102673, 149441] }]) [cert102673, cert149441]

theorem cert3999999999932762939 : Nat.Prime 3999999999932762939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 149, 1917545541674383] }]) [cert1917545541674383]

theorem cert3739 : Nat.Prime 3739 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 89] }])

theorem cert14957 : Nat.Prime 14957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3739] }]) [cert3739]

theorem cert41161 : Nat.Prime 41161 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 7] }])

theorem cert55061441 : Nat.Prime 55061441 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 47, 523] }])

theorem cert3999999999932762927 : Nat.Prime 3999999999932762927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 14957, 41161, 55061441] }]) [cert14957, cert41161, cert55061441]

theorem cert1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])

theorem cert11251 : Nat.Prime 11251 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5] }])

theorem cert53569 : Nat.Prime 53569 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 31] }])

theorem cert15688110203 : Nat.Prime 15688110203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 181, 809, 53569] }]) [cert53569]

theorem cert3999999999932762887 : Nat.Prime 3999999999932762887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1259, 11251, 15688110203] }]) [cert1259, cert11251, cert15688110203]

theorem cert3701 : Nat.Prime 3701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37] }])

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert9892417 : Nat.Prime 9892417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 769] }])

theorem cert6928134461117 : Nat.Prime 6928134461117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1447, 9892417] }]) [cert1447, cert9892417]

theorem cert41568806766703 : Nat.Prime 41568806766703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 6928134461117] }]) [cert6928134461117]

theorem cert3999999999932762879 : Nat.Prime 3999999999932762879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 3701, 41568806766703] }]) [cert3701, cert41568806766703]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert6079 : Nat.Prime 6079 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert1151 : Nat.Prime 1151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 23] }])

theorem cert1986579961 : Nat.Prime 1986579961 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 19, 757, 1151] }]) [cert1151]

theorem cert3999999999932762857 : Nat.Prime 3999999999932762857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 373, 6079, 1986579961] }]) [cert6079, cert1986579961]

theorem cert1783 : Nat.Prime 1783 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert3347 : Nat.Prime 3347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 239] }])

theorem cert4723 : Nat.Prime 4723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 787] }])

theorem cert126463049 : Nat.Prime 126463049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3347, 4723] }]) [cert3347, cert4723]

theorem cert252926099 : Nat.Prime 252926099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 126463049] }]) [cert126463049]

theorem cert16234820442613 : Nat.Prime 16234820442613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1783, 252926099] }]) [cert1783, cert252926099]

theorem cert2824858757014663 : Nat.Prime 2824858757014663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 16234820442613] }]) [cert16234820442613]

theorem cert3999999999932762809 : Nat.Prime 3999999999932762809 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 59, 2824858757014663] }]) [cert2824858757014663]

theorem cert472247 : Nat.Prime 472247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 389, 607] }])

theorem cert87041 : Nat.Prime 87041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert2263067 : Nat.Prime 2263067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 87041] }]) [cert87041]

theorem cert446727719447483 : Nat.Prime 446727719447483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 472247, 2263067] }]) [cert472247, cert2263067]

theorem cert3999999999932762783 : Nat.Prime 3999999999932762783 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 37, 446727719447483] }]) [cert446727719447483]

theorem cert18371603 : Nat.Prime 18371603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 263, 659] }])

theorem cert46811 : Nat.Prime 46811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31, 151] }])

theorem cert71620831 : Nat.Prime 71620831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 46811] }]) [cert46811]

theorem cert105263157892967441 : Nat.Prime 105263157892967441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 18371603, 71620831] }]) [cert18371603, cert71620831]

theorem cert3999999999932762759 : Nat.Prime 3999999999932762759 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 19, 105263157892967441] }]) [cert105263157892967441]

theorem cert4729 : Nat.Prime 4729 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 197] }])

theorem cert375104281 : Nat.Prime 375104281 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 661, 4729] }]) [cert4729]

theorem cert2857 : Nat.Prime 2857 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 17] }])

theorem cert1851337 : Nat.Prime 1851337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2857] }]) [cert2857]

theorem cert74053481 : Nat.Prime 74053481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1851337] }]) [cert1851337]

theorem cert888641773 : Nat.Prime 888641773 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 74053481] }]) [cert74053481]

theorem cert3999999999932762557 : Nat.Prime 3999999999932762557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 375104281, 888641773] }]) [cert375104281, cert888641773]

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert5189 : Nat.Prime 5189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1297] }]) [cert1297]

theorem cert383987 : Nat.Prime 383987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 5189] }]) [cert5189]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert93009101 : Nat.Prime 93009101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 641, 1451] }]) [cert1451]

theorem cert744072809 : Nat.Prime 744072809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 93009101] }]) [cert93009101]

theorem cert11428571428379321 : Nat.Prime 11428571428379321 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 383987, 744072809] }]) [cert383987, cert744072809]

theorem cert3999999999932762351 : Nat.Prime 3999999999932762351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 11428571428379321] }]) [cert11428571428379321]

theorem cert4357 : Nat.Prime 4357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert78427 : Nat.Prime 78427 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4357] }]) [cert4357]

theorem cert5176183 : Nat.Prime 5176183 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 11, 78427] }]) [cert78427]

theorem cert9709256319349 : Nat.Prime 9709256319349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 433, 5176183] }]) [cert5176183]

theorem cert3999999999932762323 : Nat.Prime 3999999999932762323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 577, 9709256319349] }]) [cert9709256319349]

theorem cert3307 : Nat.Prime 3307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 29] }])

theorem cert19843 : Nat.Prime 19843 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 3307] }]) [cert3307]

theorem cert27017 : Nat.Prime 27017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 307] }])

theorem cert2304009761 : Nat.Prime 2304009761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 41, 27017] }]) [cert27017]

theorem cert3999999999932762317 : Nat.Prime 3999999999932762317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 317, 19843, 2304009761] }]) [cert19843, cert2304009761]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert18133 : Nat.Prime 18133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1511] }]) [cert1511]

theorem cert1367 : Nat.Prime 1367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 683] }])

theorem cert19139 : Nat.Prime 19139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1367] }]) [cert1367]

theorem cert8171 : Nat.Prime 8171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 43] }])

theorem cert702707 : Nat.Prime 702707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 8171] }]) [cert8171]

theorem cert3999999999932762219 : Nat.Prime 3999999999932762219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 139, 18133, 19139, 702707] }]) [cert18133, cert19139, cert702707]

theorem cert1061 : Nat.Prime 1061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53] }])

theorem cert2141 : Nat.Prime 2141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 107] }])

theorem cert1310293 : Nat.Prime 1310293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 2141] }]) [cert2141]

theorem cert561961 : Nat.Prime 561961 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 7, 223] }])

end Rolled09Anchors
