import Mathlib.Tactic.Primality
namespace Rolled04Anchors
theorem cert10651 : Nat.Prime 10651 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 71] }])

theorem cert47161 : Nat.Prime 47161 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 131] }])

theorem cert10658387 : Nat.Prime 10658387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 47161] }]) [cert47161]

theorem cert13493517943 : Nat.Prime 13493517943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 211, 10658387] }]) [cert10658387]

theorem cert13412556835343 : Nat.Prime 13412556835343 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 71, 13493517943] }]) [cert13493517943]

theorem cert26825113670687 : Nat.Prime 26825113670687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13412556835343] }]) [cert13412556835343]

theorem cert3999999999890821319 : Nat.Prime 3999999999890821319 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 10651, 26825113670687] }]) [cert10651, cert26825113670687]

theorem cert24109 : Nat.Prime 24109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 41] }])

theorem cert1785394547 : Nat.Prime 1785394547 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 19, 47, 131, 587] }])

theorem cert228530502017 : Nat.Prime 228530502017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1785394547] }]) [cert1785394547]

theorem cert3999999999890821279 : Nat.Prime 3999999999890821279 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 11, 24109, 228530502017] }]) [cert24109, cert228530502017]

theorem cert197381 : Nat.Prime 197381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 71, 139] }])

theorem cert3491 : Nat.Prime 3491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 349] }])

theorem cert6983 : Nat.Prime 6983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3491] }]) [cert3491]

theorem cert13967 : Nat.Prime 13967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 6983] }]) [cert6983]

theorem cert195539 : Nat.Prime 195539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13967] }]) [cert13967]

theorem cert21118213 : Nat.Prime 21118213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 195539] }]) [cert195539]

theorem cert3999999999890821249 : Nat.Prime 3999999999890821249 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 17, 197381, 21118213] }]) [cert197381, cert21118213]

theorem cert16363 : Nat.Prime 16363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert27980731 : Nat.Prime 27980731 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19, 16363] }]) [cert16363]

theorem cert211073 : Nat.Prime 211073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 97] }])

theorem cert420457417 : Nat.Prime 420457417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83, 211073] }]) [cert211073]

theorem cert3999999999890821181 : Nat.Prime 3999999999890821181 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 27980731, 420457417] }]) [cert27980731, cert420457417]

theorem cert1721 : Nat.Prime 1721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43] }])

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert2707 : Nat.Prime 2707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 41] }])

theorem cert108074269 : Nat.Prime 108074269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1109, 2707] }]) [cert1109, cert2707]

theorem cert3999999999890821141 : Nat.Prime 3999999999890821141 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 157, 761, 1721, 108074269] }]) [cert1721, cert108074269]

theorem cert3821 : Nat.Prime 3821 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 191] }])

theorem cert7643 : Nat.Prime 7643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3821] }]) [cert3821]

theorem cert23615280257 : Nat.Prime 23615280257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101, 239, 7643] }]) [cert7643]

theorem cert965250965224619 : Nat.Prime 965250965224619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 191, 23615280257] }]) [cert23615280257]

theorem cert1999999999945410569 : Nat.Prime 1999999999945410569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 37, 965250965224619] }]) [cert965250965224619]

theorem cert3999999999890821139 : Nat.Prime 3999999999890821139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999945410569] }]) [cert1999999999945410569]

theorem cert2659 : Nat.Prime 2659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 443] }])

theorem cert3463 : Nat.Prime 3463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 577] }])

theorem cert34631 : Nat.Prime 34631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 3463] }]) [cert3463]

theorem cert11827 : Nat.Prime 11827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 73] }])

theorem cert28503071 : Nat.Prime 28503071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 241, 11827] }]) [cert11827]

theorem cert3999999999890821117 : Nat.Prime 3999999999890821117 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 127, 2659, 34631, 28503071] }]) [cert2659, cert34631, cert28503071]

theorem cert126097 : Nat.Prime 126097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 71] }])

theorem cert12394721 : Nat.Prime 12394721 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13, 59, 101] }])

theorem cert3999999999890821109 : Nat.Prime 3999999999890821109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 79, 89, 126097, 12394721] }]) [cert126097, cert12394721]

theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])

theorem cert2999 : Nat.Prime 2999 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 1499] }]) [cert1499]

theorem cert5752531 : Nat.Prime 5752531 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 23, 397] }])

theorem cert3999999999890821081 : Nat.Prime 3999999999890821081 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 11, 23, 1091, 2999, 5752531] }]) [cert1091, cert2999, cert5752531]

theorem cert1987 : Nat.Prime 1987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])

theorem cert4889 : Nat.Prime 4889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 47] }])

theorem cert19121 : Nat.Prime 19121 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 239] }])

theorem cert1121790829 : Nat.Prime 1121790829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4889, 19121] }]) [cert4889, cert19121]

theorem cert417306188389 : Nat.Prime 417306188389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 1121790829] }]) [cert1121790829]

theorem cert3999999999890821033 : Nat.Prime 3999999999890821033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 1987, 417306188389] }]) [cert1987, cert417306188389]

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert53906539 : Nat.Prime 53906539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 887, 1447] }]) [cert1447]

theorem cert58865940589 : Nat.Prime 58865940589 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 13, 53906539] }]) [cert53906539]

theorem cert25430086334449 : Nat.Prime 25430086334449 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 58865940589] }]) [cert58865940589]

theorem cert3999999999890821007 : Nat.Prime 3999999999890821007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 43, 59, 25430086334449] }]) [cert25430086334449]

theorem cert1301 : Nat.Prime 1301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13] }])

theorem cert11257 : Nat.Prime 11257 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 67] }])

theorem cert3999999999890820941 : Nat.Prime 3999999999890820941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 131, 179, 271, 307, 1301, 11257] }]) [cert1301, cert11257]

theorem cert6163 : Nat.Prime 6163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 79] }])

theorem cert36979 : Nat.Prime 36979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6163] }]) [cert6163]

theorem cert510014369 : Nat.Prime 510014369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 431, 36979] }]) [cert36979]

theorem cert21420603499 : Nat.Prime 21420603499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 510014369] }]) [cert510014369]

theorem cert3999999999890820899 : Nat.Prime 3999999999890820899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67, 227, 877, 21420603499] }]) [cert21420603499]

theorem cert1549 : Nat.Prime 1549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert1471 : Nat.Prime 1471 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7] }])

theorem cert81755239 : Nat.Prime 81755239 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 59, 157, 1471] }]) [cert1471]

theorem cert21276595744100111 : Nat.Prime 21276595744100111 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 53, 317, 1549, 81755239] }]) [cert1549, cert81755239]

theorem cert3999999999890820869 : Nat.Prime 3999999999890820869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 21276595744100111] }]) [cert21276595744100111]

theorem cert4483 : Nat.Prime 4483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83] }])

theorem cert399389 : Nat.Prime 399389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 313] }])

theorem cert67833401164883 : Nat.Prime 67833401164883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 997, 4483, 399389] }]) [cert4483, cert399389]

theorem cert37037037036026119 : Nat.Prime 37037037036026119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 67833401164883] }]) [cert67833401164883]

theorem cert666666666648470143 : Nat.Prime 666666666648470143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37037037036026119] }]) [cert37037037036026119]

theorem cert3999999999890820859 : Nat.Prime 3999999999890820859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 666666666648470143] }]) [cert666666666648470143]

theorem cert1973 : Nat.Prime 1973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])

theorem cert62077962967 : Nat.Prime 62077962967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 127, 157, 263, 1973] }]) [cert1973]

theorem cert993247407473 : Nat.Prime 993247407473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 62077962967] }]) [cert62077962967]

theorem cert3999999999890820763 : Nat.Prime 3999999999890820763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 229, 977, 993247407473] }]) [cert993247407473]

theorem cert5701 : Nat.Prime 5701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert1429 : Nat.Prime 1429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17] }])

theorem cert5717 : Nat.Prime 5717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1429] }]) [cert1429]

theorem cert3833 : Nat.Prime 3833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 479] }])

theorem cert927587 : Nat.Prime 927587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 3833] }]) [cert3833]

theorem cert5578508219 : Nat.Prime 5578508219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 97, 927587] }]) [cert927587]

theorem cert3999999999890820707 : Nat.Prime 3999999999890820707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 5701, 5717, 5578508219] }]) [cert5701, cert5717, cert5578508219]

theorem cert13417 : Nat.Prime 13417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 43] }])

theorem cert25087 : Nat.Prime 25087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 113] }])

theorem cert150523 : Nat.Prime 150523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 25087] }]) [cert25087]

theorem cert602093 : Nat.Prime 602093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 150523] }]) [cert150523]

theorem cert14486357581 : Nat.Prime 14486357581 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 401, 602093] }]) [cert602093]

theorem cert95238095235495731 : Nat.Prime 95238095235495731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13417, 14486357581] }]) [cert13417, cert14486357581]

theorem cert3999999999890820703 : Nat.Prime 3999999999890820703 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 95238095235495731] }]) [cert95238095235495731]

theorem cert61631 : Nat.Prime 61631 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 6163] }]) [cert6163]

theorem cert2293 : Nat.Prime 2293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 191] }])

theorem cert13759 : Nat.Prime 13759 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 2293] }]) [cert2293]

theorem cert312631999 : Nat.Prime 312631999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 541, 13759] }]) [cert13759]

theorem cert3751583989 : Nat.Prime 3751583989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 312631999] }]) [cert312631999]

theorem cert3999999999890820701 : Nat.Prime 3999999999890820701 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 173, 61631, 3751583989] }]) [cert61631, cert3751583989]

theorem cert3907 : Nat.Prime 3907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 31] }])

theorem cert15629 : Nat.Prime 15629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3907] }]) [cert3907]

theorem cert375097 : Nat.Prime 375097 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 15629] }]) [cert15629]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert29021 : Nat.Prime 29021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1451] }]) [cert1451]

theorem cert54327313 : Nat.Prime 54327313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 29021] }]) [cert29021]

theorem cert3999999999890820691 : Nat.Prime 3999999999890820691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 727, 375097, 54327313] }]) [cert375097, cert54327313]

theorem cert74161 : Nat.Prime 74161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 103] }])

theorem cert6043 : Nat.Prime 6043 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 53] }])

theorem cert252589 : Nat.Prime 252589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 31, 97] }])

theorem cert3852621805349 : Nat.Prime 3852621805349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 631, 6043, 252589] }]) [cert6043, cert252589]

theorem cert3999999999890820647 : Nat.Prime 3999999999890820647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 74161, 3852621805349] }]) [cert74161, cert3852621805349]

theorem cert1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])

theorem cert12473 : Nat.Prime 12473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1559] }]) [cert1559]

theorem cert258515399 : Nat.Prime 258515399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 43, 241, 12473] }]) [cert12473]

theorem cert649907713087 : Nat.Prime 649907713087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 419, 258515399] }]) [cert258515399]

theorem cert3999999999890820641 : Nat.Prime 3999999999890820641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 13, 269, 649907713087] }]) [cert649907713087]

theorem cert44221 : Nat.Prime 44221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 67] }])

theorem cert3979891 : Nat.Prime 3979891 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 44221] }]) [cert44221]

theorem cert2591 : Nat.Prime 2591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 37] }])

theorem cert50576321 : Nat.Prime 50576321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 61, 2591] }]) [cert2591]

theorem cert402576489522023 : Nat.Prime 402576489522023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3979891, 50576321] }]) [cert3979891, cert50576321]

theorem cert3999999999890820529 : Nat.Prime 3999999999890820529 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23, 402576489522023] }]) [cert402576489522023]

theorem cert157747 : Nat.Prime 157747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 431] }])

theorem cert107989494779 : Nat.Prime 107989494779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 37, 157747] }]) [cert157747]

theorem cert3144654087964481 : Nat.Prime 3144654087964481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 13, 107989494779] }]) [cert107989494779]

theorem cert6289308175928963 : Nat.Prime 6289308175928963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3144654087964481] }]) [cert3144654087964481]

theorem cert3999999999890820469 : Nat.Prime 3999999999890820469 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 53, 6289308175928963] }]) [cert6289308175928963]

theorem cert1543 : Nat.Prime 1543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 257] }])

theorem cert70979 : Nat.Prime 70979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 1543] }]) [cert1543]

theorem cert6977 : Nat.Prime 6977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 109] }])

theorem cert41863 : Nat.Prime 41863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6977] }]) [cert6977]

theorem cert76003 : Nat.Prime 76003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 239] }])

theorem cert304013 : Nat.Prime 304013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 76003] }]) [cert76003]

theorem cert229084131943 : Nat.Prime 229084131943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41863, 304013] }]) [cert41863, cert304013]

theorem cert3999999999890820463 : Nat.Prime 3999999999890820463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 70979, 229084131943] }]) [cert70979, cert229084131943]

theorem cert58549 : Nat.Prime 58549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 41] }])

theorem cert59183 : Nat.Prime 59183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 127, 233] }])

theorem cert44398693 : Nat.Prime 44398693 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 83, 127] }])

theorem cert3999999999890820407 : Nat.Prime 3999999999890820407 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 13, 58549, 59183, 44398693] }]) [cert58549, cert59183, cert44398693]

theorem cert17183 : Nat.Prime 17183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 71] }])

theorem cert1124386789 : Nat.Prime 1124386789 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 19, 41, 17183] }]) [cert17183]

theorem cert3999999999890820319 : Nat.Prime 3999999999890820319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 79, 347, 503, 1124386789] }]) [cert1124386789]

theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])

theorem cert3449 : Nat.Prime 3449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 431] }])

theorem cert3271 : Nat.Prime 3271 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 109] }])

theorem cert1236439 : Nat.Prime 1236439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 3271] }]) [cert3271]

theorem cert363513067 : Nat.Prime 363513067 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 1236439] }]) [cert1236439]

theorem cert3999999999890820197 : Nat.Prime 3999999999890820197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509, 1567, 3449, 363513067] }]) [cert1567, cert3449, cert363513067]

theorem cert32941 : Nat.Prime 32941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 61] }])

theorem cert63103 : Nat.Prime 63103 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 809] }])

theorem cert378619 : Nat.Prime 378619 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 63103] }]) [cert63103]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert3023 : Nat.Prime 3023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1511] }]) [cert1511]

theorem cert17817563 : Nat.Prime 17817563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 421, 3023] }]) [cert3023]

theorem cert3999999999890820187 : Nat.Prime 3999999999890820187 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 32941, 378619, 17817563] }]) [cert32941, cert378619, cert17817563]

theorem cert3847 : Nat.Prime 3847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 641] }])

theorem cert34673 : Nat.Prime 34673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 197] }])

theorem cert5303 : Nat.Prime 5303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 241] }])

theorem cert318181 : Nat.Prime 318181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 5303] }]) [cert5303]

theorem cert1125293560927 : Nat.Prime 1125293560927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 34673, 318181] }]) [cert34673, cert318181]

theorem cert3999999999890820157 : Nat.Prime 3999999999890820157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 3847, 1125293560927] }]) [cert3847, cert1125293560927]

theorem cert17581 : Nat.Prime 17581 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 293] }])

theorem cert5867 : Nat.Prime 5867 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 419] }])

theorem cert6679 : Nat.Prime 6679 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 53] }])

theorem cert80149 : Nat.Prime 80149 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 6679] }]) [cert6679]

theorem cert961789 : Nat.Prime 961789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 80149] }]) [cert80149]

theorem cert2843979295753 : Nat.Prime 2843979295753 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 5867, 961789] }]) [cert5867, cert961789]

theorem cert28439792957531 : Nat.Prime 28439792957531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2843979295753] }]) [cert2843979295753]

theorem cert3999999999890820089 : Nat.Prime 3999999999890820089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17581, 28439792957531] }]) [cert17581, cert28439792957531]

theorem cert6311 : Nat.Prime 6311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 631] }])

theorem cert522959 : Nat.Prime 522959 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 37, 191] }])

theorem cert2131 : Nat.Prime 2131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert2539 : Nat.Prime 2539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])

theorem cert605988209 : Nat.Prime 605988209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 2131, 2539] }]) [cert2131, cert2539]

theorem cert3999999999890820083 : Nat.Prime 3999999999890820083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6311, 522959, 605988209] }]) [cert6311, cert522959, cert605988209]

theorem cert2081 : Nat.Prime 2081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])

theorem cert66593 : Nat.Prime 66593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2081] }]) [cert2081]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert13913 : Nat.Prime 13913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 47] }])

theorem cert27827 : Nat.Prime 27827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13913] }]) [cert13913]

theorem cert51076848079 : Nat.Prime 51076848079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 1789, 27827] }]) [cert1789, cert27827]

theorem cert3999999999890820073 : Nat.Prime 3999999999890820073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 66593, 51076848079] }]) [cert66593, cert51076848079]

theorem cert81701 : Nat.Prime 81701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 43] }])

theorem cert5897 : Nat.Prime 5897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 67] }])

theorem cert6757963 : Nat.Prime 6757963 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 191, 5897] }]) [cert5897]

theorem cert516795865618969 : Nat.Prime 516795865618969 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 81701, 6757963] }]) [cert81701, cert6757963]

theorem cert3999999999890820061 : Nat.Prime 3999999999890820061 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 43, 516795865618969] }]) [cert516795865618969]

theorem cert23599 : Nat.Prime 23599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 23] }])

theorem cert22621 : Nat.Prime 22621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 29] }])

theorem cert2397827 : Nat.Prime 2397827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 22621] }]) [cert22621]

theorem cert573558933164729 : Nat.Prime 573558933164729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 181, 23599, 2397827] }]) [cert23599, cert2397827]

theorem cert3999999999890820047 : Nat.Prime 3999999999890820047 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 317, 573558933164729] }]) [cert573558933164729]

theorem cert19751 : Nat.Prime 19751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 79] }])

theorem cert39503 : Nat.Prime 39503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19751] }]) [cert19751]

theorem cert1291 : Nat.Prime 1291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43] }])

theorem cert774855619 : Nat.Prime 774855619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 167, 599, 1291] }]) [cert1291]

theorem cert1534214125621 : Nat.Prime 1534214125621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 774855619] }]) [cert774855619]

theorem cert3999999999890819959 : Nat.Prime 3999999999890819959 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 39503, 1534214125621] }]) [cert39503, cert1534214125621]

theorem cert1303 : Nat.Prime 1303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert4057 : Nat.Prime 4057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13] }])

theorem cert9719 : Nat.Prime 9719 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 43, 113] }])

theorem cert67349 : Nat.Prime 67349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 149] }])

theorem cert3999999999890819957 : Nat.Prime 3999999999890819957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1303, 4057, 9719, 67349] }]) [cert1303, cert4057, cert9719, cert67349]

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert35251 : Nat.Prime 35251 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 47] }])

theorem cert4582631 : Nat.Prime 4582631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 35251] }]) [cert35251]

theorem cert758251290523 : Nat.Prime 758251290523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23, 109, 4582631] }]) [cert4582631]

theorem cert51282051280651537 : Nat.Prime 51282051280651537 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1409, 758251290523] }]) [cert1409, cert758251290523]

theorem cert3999999999890819887 : Nat.Prime 3999999999890819887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 51282051280651537] }]) [cert51282051280651537]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert91813 : Nat.Prime 91813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1093] }]) [cert1093]

theorem cert918131 : Nat.Prime 918131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 91813] }]) [cert91813]

theorem cert7345049 : Nat.Prime 7345049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 918131] }]) [cert918131]

theorem cert58760393 : Nat.Prime 58760393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7345049] }]) [cert7345049]

theorem cert117520787 : Nat.Prime 117520787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 58760393] }]) [cert58760393]

theorem cert11471 : Nat.Prime 11471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 31, 37] }])

theorem cert22943 : Nat.Prime 22943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11471] }]) [cert11471]

theorem cert45887 : Nat.Prime 45887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 22943] }]) [cert22943]

theorem cert275323 : Nat.Prime 275323 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 45887] }]) [cert45887]

theorem cert28082947 : Nat.Prime 28082947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 275323] }]) [cert275323]

theorem cert17018265883 : Nat.Prime 17018265883 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 101, 28082947] }]) [cert28082947]

theorem cert3999999999890819843 : Nat.Prime 3999999999890819843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 117520787, 17018265883] }]) [cert117520787, cert17018265883]

theorem cert6563 : Nat.Prime 6563 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 193] }])

theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])

theorem cert5309 : Nat.Prime 5309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1327] }]) [cert1327]

theorem cert3418997 : Nat.Prime 3418997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 5309] }]) [cert5309]

theorem cert134639 : Nat.Prime 134639 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 7, 59, 163] }])

theorem cert89131019 : Nat.Prime 89131019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 331, 134639] }]) [cert134639]

theorem cert3999999999890819819 : Nat.Prime 3999999999890819819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6563, 3418997, 89131019] }]) [cert6563, cert3418997, cert89131019]

theorem cert1669 : Nat.Prime 1669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 139] }])

theorem cert80239 : Nat.Prime 80239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 311] }])

theorem cert60263500951 : Nat.Prime 60263500951 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 1669, 80239] }]) [cert1669, cert80239]

theorem cert114259597803097 : Nat.Prime 114259597803097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 79, 60263500951] }]) [cert60263500951]

theorem cert3999999999890819777 : Nat.Prime 3999999999890819777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 547, 114259597803097] }]) [cert114259597803097]

theorem cert6997 : Nat.Prime 6997 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 53] }])

theorem cert42433 : Nat.Prime 42433 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 17] }])

theorem cert304943 : Nat.Prime 304943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 83, 167] }])

theorem cert3999999999890819741 : Nat.Prime 3999999999890819741 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 47, 6997, 42433, 304943] }]) [cert6997, cert42433, cert304943]

theorem cert8273 : Nat.Prime 8273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 47] }])

theorem cert198553 : Nat.Prime 198553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 8273] }]) [cert8273]

theorem cert3853 : Nat.Prime 3853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107] }])

theorem cert254299 : Nat.Prime 254299 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 3853] }]) [cert3853]

theorem cert42722233 : Nat.Prime 42722233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 254299] }]) [cert254299]

theorem cert170888933 : Nat.Prime 170888933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 42722233] }]) [cert42722233]

theorem cert3999999999890819713 : Nat.Prime 3999999999890819713 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 307, 198553, 170888933] }]) [cert198553, cert170888933]

theorem cert36947 : Nat.Prime 36947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 29] }])

theorem cert3733 : Nat.Prime 3733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert530087 : Nat.Prime 530087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 71, 3733] }]) [cert3733]

theorem cert5896687789 : Nat.Prime 5896687789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103, 530087] }]) [cert530087]

theorem cert200487384827 : Nat.Prime 200487384827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 5896687789] }]) [cert5896687789]

theorem cert3608772926887 : Nat.Prime 3608772926887 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 200487384827] }]) [cert200487384827]

theorem cert3999999999890819671 : Nat.Prime 3999999999890819671 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 36947, 3608772926887] }]) [cert36947, cert3608772926887]

theorem cert1997 : Nat.Prime 1997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 499] }])

theorem cert46723 : Nat.Prime 46723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 599] }])

theorem cert125497 : Nat.Prime 125497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 83] }])

theorem cert58635963311 : Nat.Prime 58635963311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 46723, 125497] }]) [cert46723, cert125497]

end Rolled04Anchors
