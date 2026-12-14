import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row13.Cert0
namespace Rolled13Anchors
theorem cert522875816989061 : Nat.Prime 522875816989061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3121, 23063, 363211] }]) [cert3121, cert23063, cert363211]

theorem cert3999999999966316651 : Nat.Prime 3999999999966316651 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 522875816989061] }]) [cert522875816989061]

theorem cert21997 : Nat.Prime 21997 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 47] }])

theorem cert46229 : Nat.Prime 46229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 127] }])

theorem cert92459 : Nat.Prime 92459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 46229] }]) [cert46229]

theorem cert3513443 : Nat.Prime 3513443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 92459] }]) [cert92459]

theorem cert618513532607 : Nat.Prime 618513532607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 43, 89, 3513443] }]) [cert3513443]

theorem cert3999999999966316627 : Nat.Prime 3999999999966316627 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 21997, 618513532607] }]) [cert21997, cert618513532607]

theorem cert14891 : Nat.Prime 14891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1489] }]) [cert1489]

theorem cert1082069407 : Nat.Prime 1082069407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 367, 14891] }]) [cert14891]

theorem cert246711824797 : Nat.Prime 246711824797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 1082069407] }]) [cert1082069407]

theorem cert672043010747029 : Nat.Prime 672043010747029 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 227, 246711824797] }]) [cert246711824797]

theorem cert3999999999966316609 : Nat.Prime 3999999999966316609 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 31, 672043010747029] }]) [cert672043010747029]

theorem cert2707 : Nat.Prime 2707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 41] }])

theorem cert157007 : Nat.Prime 157007 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 29, 2707] }]) [cert2707]

theorem cert5897354423 : Nat.Prime 5897354423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 47, 233, 509] }])

theorem cert35384126539 : Nat.Prime 35384126539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5897354423] }]) [cert5897354423]

theorem cert3999999999966316561 : Nat.Prime 3999999999966316561 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 157007, 35384126539] }]) [cert157007, cert35384126539]

theorem cert2143 : Nat.Prime 2143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17] }])

theorem cert150011 : Nat.Prime 150011 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 2143] }]) [cert2143]

theorem cert300023 : Nat.Prime 300023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 150011] }]) [cert150011]

theorem cert43803359 : Nat.Prime 43803359 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 73, 300023] }]) [cert300023]

theorem cert87606719 : Nat.Prime 87606719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 43803359] }]) [cert43803359]

theorem cert1272750413633 : Nat.Prime 1272750413633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 227, 87606719] }]) [cert87606719]

theorem cert7636502481799 : Nat.Prime 7636502481799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1272750413633] }]) [cert1272750413633]

theorem cert26666666666442109 : Nat.Prime 26666666666442109 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 97, 7636502481799] }]) [cert7636502481799]

theorem cert3999999999966316351 : Nat.Prime 3999999999966316351 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 26666666666442109] }]) [cert26666666666442109]

theorem cert10477 : Nat.Prime 10477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97] }])

theorem cert22469 : Nat.Prime 22469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 137] }])

theorem cert3999999999966316249 : Nat.Prime 3999999999966316249 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 29, 89, 149, 263, 10477, 22469] }]) [cert10477, cert22469]

theorem cert6043 : Nat.Prime 6043 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 53] }])

theorem cert51562421 : Nat.Prime 51562421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13, 41, 691] }])

theorem cert5259366943 : Nat.Prime 5259366943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 51562421] }]) [cert51562421]

theorem cert762776506477177 : Nat.Prime 762776506477177 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 6043, 5259366943] }]) [cert6043, cert5259366943]

theorem cert3999999999966316189 : Nat.Prime 3999999999966316189 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 19, 23, 762776506477177] }]) [cert762776506477177]

theorem cert5867 : Nat.Prime 5867 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 419] }])

theorem cert82139 : Nat.Prime 82139 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 5867] }]) [cert5867]

theorem cert164279 : Nat.Prime 164279 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 82139] }]) [cert82139]

theorem cert8221 : Nat.Prime 8221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 137] }])

theorem cert674123 : Nat.Prime 674123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 8221] }]) [cert8221]

theorem cert1504969 : Nat.Prime 1504969 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 73, 859] }])

theorem cert3999999999966316153 : Nat.Prime 3999999999966316153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 164279, 674123, 1504969] }]) [cert164279, cert674123, cert1504969]

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert225217 : Nat.Prime 225217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 23] }])

theorem cert30133 : Nat.Prime 30133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31] }])

theorem cert180799 : Nat.Prime 180799 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 30133] }]) [cert30133]

theorem cert8678353 : Nat.Prime 8678353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 180799] }]) [cert180799]

theorem cert3999999999966316147 : Nat.Prime 3999999999966316147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4211, 225217, 8678353] }]) [cert4211, cert225217, cert8678353]

theorem cert30128381 : Nat.Prime 30128381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 53, 661] }])

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert263422981 : Nat.Prime 263422981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37, 1069] }]) [cert1069]

theorem cert11063765203 : Nat.Prime 11063765203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 263422981] }]) [cert263422981]

theorem cert3999999999966316117 : Nat.Prime 3999999999966316117 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 30128381, 11063765203] }]) [cert30128381, cert11063765203]

theorem cert277577 : Nat.Prime 277577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 17, 157] }])

theorem cert17791 : Nat.Prime 17791 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 593] }])

theorem cert78849713 : Nat.Prime 78849713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 277, 17791] }]) [cert17791]

theorem cert3999999999966315959 : Nat.Prime 3999999999966315959 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 29, 137, 277577, 78849713] }]) [cert277577, cert78849713]

theorem cert209621 : Nat.Prime 209621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 223] }])

theorem cert102071 : Nat.Prime 102071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59, 173] }])

theorem cert158005909 : Nat.Prime 158005909 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 43, 102071] }]) [cert102071]

theorem cert66242713300979 : Nat.Prime 66242713300979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 209621, 158005909] }]) [cert209621, cert158005909]

theorem cert3999999999966315937 : Nat.Prime 3999999999966315937 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 17, 37, 66242713300979] }]) [cert66242713300979]

theorem cert15731 : Nat.Prime 15731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 13] }])

theorem cert32411 : Nat.Prime 32411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 463] }])

theorem cert60606060605550241 : Nat.Prime 60606060605550241 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 11, 47, 479, 15731, 32411] }]) [cert15731, cert32411]

theorem cert3999999999966315907 : Nat.Prime 3999999999966315907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 60606060605550241] }]) [cert60606060605550241]

theorem cert1777 : Nat.Prime 1777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37] }])

theorem cert10657 : Nat.Prime 10657 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 37] }])

theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]

theorem cert4079 : Nat.Prime 4079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2039] }]) [cert2039]

theorem cert252899 : Nat.Prime 252899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 4079] }]) [cert4079]

theorem cert459770114938657 : Nat.Prime 459770114938657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1777, 10657, 252899] }]) [cert1777, cert10657, cert252899]

theorem cert3999999999966315901 : Nat.Prime 3999999999966315901 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 29, 459770114938657] }]) [cert459770114938657]

theorem cert266689 : Nat.Prime 266689 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 463] }])

theorem cert2666891 : Nat.Prime 2666891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 266689] }]) [cert266689]

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert9833 : Nat.Prime 9833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1229] }]) [cert1229]

theorem cert25121 : Nat.Prime 25121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 157] }])

theorem cert249978970517 : Nat.Prime 249978970517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 23, 9833, 25121] }]) [cert9833, cert25121]

theorem cert3999999999966315883 : Nat.Prime 3999999999966315883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2666891, 249978970517] }]) [cert2666891, cert249978970517]

theorem cert3821 : Nat.Prime 3821 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 191] }])

theorem cert14717 : Nat.Prime 14717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 283] }])

theorem cert1766041 : Nat.Prime 1766041 := by
  primality (cert := .witnesses [.lucas { root := 37, primeFactors := [2, 3, 5, 14717] }]) [cert14717]

theorem cert4005380989 : Nat.Prime 4005380989 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 1766041] }]) [cert1766041]

theorem cert1938604398677 : Nat.Prime 1938604398677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 4005380989] }]) [cert4005380989]

theorem cert34894879176187 : Nat.Prime 34894879176187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1938604398677] }]) [cert1938604398677]

theorem cert3999999999966315811 : Nat.Prime 3999999999966315811 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 3821, 34894879176187] }]) [cert3821, cert34894879176187]

theorem cert12289 : Nat.Prime 12289 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3] }])

theorem cert49157 : Nat.Prime 49157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 12289] }]) [cert12289]

theorem cert393257 : Nat.Prime 393257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 49157] }]) [cert49157]

theorem cert3724143791 : Nat.Prime 3724143791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 947, 393257] }]) [cert393257]

theorem cert491586980413 : Nat.Prime 491586980413 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 3724143791] }]) [cert3724143791]

theorem cert359841669662317 : Nat.Prime 359841669662317 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 61, 491586980413] }]) [cert491586980413]

theorem cert3999999999966315773 : Nat.Prime 3999999999966315773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 397, 359841669662317] }]) [cert359841669662317]

theorem cert13613 : Nat.Prime 13613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 83] }])

theorem cert353939 : Nat.Prime 353939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 13613] }]) [cert13613]

theorem cert1867 : Nat.Prime 1867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert52321215007 : Nat.Prime 52321215007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 149, 1867] }]) [cert1867]

theorem cert3999999999966315769 : Nat.Prime 3999999999966315769 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 353939, 52321215007] }]) [cert353939, cert52321215007]

theorem cert289657 : Nat.Prime 289657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 149] }])

theorem cert63281 : Nat.Prime 63281 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 113] }])

theorem cert2404679 : Nat.Prime 2404679 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 19, 63281] }]) [cert63281]

theorem cert827209577 : Nat.Prime 827209577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 2404679] }]) [cert2404679]

theorem cert3999999999966315767 : Nat.Prime 3999999999966315767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 491, 289657, 827209577] }]) [cert289657, cert827209577]

theorem cert11987 : Nat.Prime 11987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 461] }])

theorem cert287689 : Nat.Prime 287689 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 11987] }]) [cert11987]

theorem cert1150757 : Nat.Prime 1150757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 287689] }]) [cert287689]

theorem cert8863 : Nat.Prime 8863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 211] }])

theorem cert149465633 : Nat.Prime 149465633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 31, 8863] }]) [cert8863]

theorem cert298931267 : Nat.Prime 298931267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 149465633] }]) [cert149465633]

theorem cert3999999999966315733 : Nat.Prime 3999999999966315733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 19, 1150757, 298931267] }]) [cert1150757, cert298931267]

theorem cert3463 : Nat.Prime 3463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 577] }])

theorem cert6311 : Nat.Prime 6311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 631] }])

theorem cert4154920360529 : Nat.Prime 4154920360529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 43, 59, 331, 6311] }]) [cert6311]

theorem cert3999999999966315707 : Nat.Prime 3999999999966315707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 3463, 4154920360529] }]) [cert3463, cert4154920360529]

theorem cert2111 : Nat.Prime 2111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 211] }])

theorem cert8870423 : Nat.Prime 8870423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 191, 2111] }]) [cert2111]

theorem cert230630999 : Nat.Prime 230630999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 8870423] }]) [cert8870423]

theorem cert2393 : Nat.Prime 2393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23] }])

theorem cert4787 : Nat.Prime 4787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2393] }]) [cert2393]

theorem cert412945769 : Nat.Prime 412945769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 263, 4787] }]) [cert4787]

theorem cert3999999999966315703 : Nat.Prime 3999999999966315703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 230630999, 412945769] }]) [cert230630999, cert412945769]

theorem cert4561 : Nat.Prime 4561 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 19] }])

theorem cert99347 : Nat.Prime 99347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 3821] }]) [cert3821]

theorem cert7749067 : Nat.Prime 7749067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 99347] }]) [cert99347]

theorem cert48431668751 : Nat.Prime 48431668751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7749067] }]) [cert7749067]

theorem cert3999999999966315589 : Nat.Prime 3999999999966315589 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 503, 4561, 48431668751] }]) [cert4561, cert48431668751]

theorem cert1061 : Nat.Prime 1061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53] }])

theorem cert3907 : Nat.Prime 3907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 31] }])

theorem cert75797 : Nat.Prime 75797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2707] }]) [cert2707]

theorem cert15007807 : Nat.Prime 15007807 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 75797] }]) [cert75797]

theorem cert90046843 : Nat.Prime 90046843 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 15007807] }]) [cert15007807]

theorem cert14184397163001119 : Nat.Prime 14184397163001119 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 19, 1061, 3907, 90046843] }]) [cert1061, cert3907, cert90046843]

theorem cert3999999999966315559 : Nat.Prime 3999999999966315559 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 47, 14184397163001119] }]) [cert14184397163001119]

theorem cert14963833 : Nat.Prime 14963833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 73] }])

theorem cert319237 : Nat.Prime 319237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 719] }])

theorem cert87470939 : Nat.Prime 87470939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 319237] }]) [cert319237]

theorem cert3999999999966315473 : Nat.Prime 3999999999966315473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 191, 14963833, 87470939] }]) [cert14963833, cert87470939]

theorem cert8941 : Nat.Prime 8941 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 149] }])

theorem cert11119 : Nat.Prime 11119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 109] }])

theorem cert851831 : Nat.Prime 851831 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 43, 283] }])

theorem cert3999999999966315467 : Nat.Prime 3999999999966315467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 113, 8941, 11119, 851831] }]) [cert8941, cert11119, cert851831]

theorem cert11261 : Nat.Prime 11261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 563] }])

theorem cert13159 : Nat.Prime 13159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 43] }])

theorem cert373231 : Nat.Prime 373231 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11, 13, 29] }])

theorem cert16260162601489087 : Nat.Prime 16260162601489087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11261, 13159, 373231] }]) [cert11261, cert13159, cert373231]

theorem cert3999999999966315403 : Nat.Prime 3999999999966315403 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 41, 16260162601489087] }]) [cert16260162601489087]

theorem cert48463 : Nat.Prime 48463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 197] }])

theorem cert1063 : Nat.Prime 1063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59] }])

theorem cert14839481 : Nat.Prime 14839481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 349, 1063] }]) [cert1063]

theorem cert2063429833051 : Nat.Prime 2063429833051 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 103, 14839481] }]) [cert14839481]

theorem cert20634298330511 : Nat.Prime 20634298330511 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 2063429833051] }]) [cert2063429833051]

theorem cert41268596661023 : Nat.Prime 41268596661023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 20634298330511] }]) [cert20634298330511]

theorem cert3999999999966315299 : Nat.Prime 3999999999966315299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 48463, 41268596661023] }]) [cert48463, cert41268596661023]

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert1621 : Nat.Prime 1621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5] }])

theorem cert2165510111 : Nat.Prime 2165510111 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 103, 1297, 1621] }]) [cert1297, cert1621]

theorem cert259861213321 : Nat.Prime 259861213321 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 2165510111] }]) [cert2165510111]

theorem cert124999999998947347 : Nat.Prime 124999999998947347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 881, 259861213321] }]) [cert259861213321]

theorem cert499999999995789389 : Nat.Prime 499999999995789389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 124999999998947347] }]) [cert124999999998947347]

theorem cert3999999999966315113 : Nat.Prime 3999999999966315113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999995789389] }]) [cert499999999995789389]

theorem cert6803 : Nat.Prime 6803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 179] }])

theorem cert259837 : Nat.Prime 259837 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 367] }])

theorem cert15466537589 : Nat.Prime 15466537589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 647, 259837] }]) [cert259837]

theorem cert48997991081953 : Nat.Prime 48997991081953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 15466537589] }]) [cert15466537589]

theorem cert3999999999966315109 : Nat.Prime 3999999999966315109 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 6803, 48997991081953] }]) [cert6803, cert48997991081953]

theorem cert2333 : Nat.Prime 2333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53] }])

theorem cert1006559 : Nat.Prime 1006559 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 10271] }]) [cert10271]

theorem cert1964636542223141 : Nat.Prime 1964636542223141 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 59, 709, 2333, 1006559] }]) [cert2333, cert1006559]

theorem cert3999999999966315077 : Nat.Prime 3999999999966315077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509, 1964636542223141] }]) [cert1964636542223141]

theorem cert1106761 : Nat.Prime 1106761 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23, 401] }])

theorem cert6793 : Nat.Prime 6793 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 283] }])

theorem cert44453393 : Nat.Prime 44453393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 409, 6793] }]) [cert6793]

theorem cert3999999999966315047 : Nat.Prime 3999999999966315047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 53, 59, 1106761, 44453393] }]) [cert1106761, cert44453393]

theorem cert1787 : Nat.Prime 1787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 47] }])

theorem cert296287 : Nat.Prime 296287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 23, 113] }])

theorem cert20101 : Nat.Prime 20101 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 67] }])

theorem cert201011 : Nat.Prime 201011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 20101] }]) [cert20101]

theorem cert23317277 : Nat.Prime 23317277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 201011] }]) [cert201011]

theorem cert3999999999966315013 : Nat.Prime 3999999999966315013 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1787, 296287, 23317277] }]) [cert1787, cert296287, cert23317277]

theorem cert35809 : Nat.Prime 35809 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 373] }])

theorem cert94483 : Nat.Prime 94483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 181] }])

theorem cert39682861 : Nat.Prime 39682861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 94483] }]) [cert94483]

theorem cert13888888888771927 : Nat.Prime 13888888888771927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181, 35809, 39682861] }]) [cert35809, cert39682861]

theorem cert3999999999966314977 : Nat.Prime 3999999999966314977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13888888888771927] }]) [cert13888888888771927]

theorem cert32077 : Nat.Prime 32077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert3259 : Nat.Prime 3259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert861425399 : Nat.Prime 861425399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 283, 467, 3259] }]) [cert3259]

theorem cert17228507981 : Nat.Prime 17228507981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 861425399] }]) [cert861425399]

theorem cert3999999999966314807 : Nat.Prime 3999999999966314807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 47, 32077, 17228507981] }]) [cert32077, cert17228507981]

theorem cert37493 : Nat.Prime 37493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 103] }])

theorem cert2789 : Nat.Prime 2789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 41] }])

theorem cert273323 : Nat.Prime 273323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2789] }]) [cert2789]

theorem cert1531 : Nat.Prime 1531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17] }])

theorem cert3541 : Nat.Prime 3541 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 59] }])

theorem cert65055253 : Nat.Prime 65055253 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1531, 3541] }]) [cert1531, cert3541]

theorem cert3999999999966314803 : Nat.Prime 3999999999966314803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37493, 273323, 65055253] }]) [cert37493, cert273323, cert65055253]

theorem cert314161 : Nat.Prime 314161 := by
  primality (cert := .witnesses [.lucas { root := 37, primeFactors := [2, 3, 5, 7, 11, 17] }])

theorem cert963379 : Nat.Prime 963379 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 23, 179] }])

theorem cert854700854693657 : Nat.Prime 854700854693657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 353, 314161, 963379] }]) [cert314161, cert963379]

theorem cert133333333332210493 : Nat.Prime 133333333332210493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 854700854693657] }]) [cert854700854693657]

theorem cert3999999999966314791 : Nat.Prime 3999999999966314791 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 133333333332210493] }]) [cert133333333332210493]

theorem cert9277 : Nat.Prime 9277 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 773] }])

theorem cert1948171 : Nat.Prime 1948171 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 9277] }]) [cert9277]

theorem cert36637 : Nat.Prime 36637 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 71] }])

theorem cert80454853 : Nat.Prime 80454853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 36637] }]) [cert36637]

theorem cert321819413 : Nat.Prime 321819413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 80454853] }]) [cert80454853]

theorem cert3999999999966314741 : Nat.Prime 3999999999966314741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 29, 1948171, 321819413] }]) [cert1948171, cert321819413]

theorem cert192611 : Nat.Prime 192611 := by
  primality (cert := .witnesses [.lucas { root := 18, primeFactors := [2, 5, 11, 17, 103] }])

theorem cert1997 : Nat.Prime 1997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 499] }])

theorem cert38677897 : Nat.Prime 38677897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 269, 1997] }]) [cert1997]

theorem cert1082981117 : Nat.Prime 1082981117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 38677897] }]) [cert38677897]

theorem cert3999999999966314713 : Nat.Prime 3999999999966314713 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 47, 192611, 1082981117] }]) [cert192611, cert1082981117]

theorem cert1669 : Nat.Prime 1669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 139] }])

theorem cert3307 : Nat.Prime 3307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 29] }])

theorem cert152123 : Nat.Prime 152123 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 3307] }]) [cert3307]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert728303 : Nat.Prime 728303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 241, 1511] }]) [cert1511]

theorem cert5761165137989 : Nat.Prime 5761165137989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 152123, 728303] }]) [cert152123, cert728303]

theorem cert3999999999966314657 : Nat.Prime 3999999999966314657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 1669, 5761165137989] }]) [cert1669, cert5761165137989]

theorem cert9787 : Nat.Prime 9787 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 233] }])

theorem cert2583769 : Nat.Prime 2583769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 9787] }]) [cert9787]

theorem cert55983205038017 : Nat.Prime 55983205038017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 67, 163, 2583769] }]) [cert2583769]

theorem cert3999999999966314651 : Nat.Prime 3999999999966314651 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 1429, 55983205038017] }]) [cert1429, cert55983205038017]

theorem cert1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])

theorem cert478421 : Nat.Prime 478421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 1259] }]) [cert1259]

theorem cert1741 : Nat.Prime 1741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])

theorem cert132598043 : Nat.Prime 132598043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 337, 1741] }]) [cert1741]

theorem cert3999999999966314563 : Nat.Prime 3999999999966314563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 113, 478421, 132598043] }]) [cert478421, cert132598043]

theorem cert8093 : Nat.Prime 8093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert17029 : Nat.Prime 17029 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 43] }])

theorem cert32214419173751 : Nat.Prime 32214419173751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 17, 8093, 17029] }]) [cert8093, cert17029]

theorem cert10695187165685333 : Nat.Prime 10695187165685333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83, 32214419173751] }]) [cert32214419173751]

theorem cert3999999999966314543 : Nat.Prime 3999999999966314543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 17, 10695187165685333] }]) [cert10695187165685333]

theorem cert318209 : Nat.Prime 318209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 113] }])

theorem cert430139 : Nat.Prime 430139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 431, 499] }])

theorem cert129901979 : Nat.Prime 129901979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 151, 430139] }]) [cert430139]

theorem cert2095059117313 : Nat.Prime 2095059117313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 129901979] }]) [cert129901979]

theorem cert3999999999966314503 : Nat.Prime 3999999999966314503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 318209, 2095059117313] }]) [cert318209, cert2095059117313]

theorem cert6121 : Nat.Prime 6121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17] }])

theorem cert21399017 : Nat.Prime 21399017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 23, 6121] }]) [cert6121]

theorem cert1432591 : Nat.Prime 1432591 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 17, 53] }])

theorem cert401125481 : Nat.Prime 401125481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 1432591] }]) [cert1432591]

theorem cert3999999999966314483 : Nat.Prime 3999999999966314483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 233, 21399017, 401125481] }]) [cert21399017, cert401125481]

theorem cert3617 : Nat.Prime 3617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113] }])

theorem cert7297 : Nat.Prime 7297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19] }])

theorem cert335663 : Nat.Prime 335663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 7297] }]) [cert7297]

theorem cert249733273 : Nat.Prime 249733273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 335663] }]) [cert335663]

theorem cert1345895020177091 : Nat.Prime 1345895020177091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 149, 3617, 249733273] }]) [cert3617, cert249733273]

theorem cert3999999999966314453 : Nat.Prime 3999999999966314453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 743, 1345895020177091] }]) [cert1345895020177091]

theorem cert3323 : Nat.Prime 3323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 151] }])

theorem cert17923 : Nat.Prime 17923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 103] }])

theorem cert241093 : Nat.Prime 241093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 181] }])

theorem cert3999999999966314291 : Nat.Prime 3999999999966314291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 89, 313, 3323, 17923, 241093] }]) [cert3323, cert17923, cert241093]

end Rolled13Anchors
