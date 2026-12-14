import Mathlib.Tactic.Primality
namespace Rolled03Anchors
theorem cert95377501 : Nat.Prime 95377501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 157] }])

theorem cert572265007 : Nat.Prime 572265007 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 95377501] }]) [cert95377501]

theorem cert22890600281 : Nat.Prime 22890600281 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 572265007] }]) [cert572265007]

theorem cert412030805059 : Nat.Prime 412030805059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 22890600281] }]) [cert22890600281]

theorem cert3999999999882432709 : Nat.Prime 3999999999882432709 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19, 83, 412030805059] }]) [cert412030805059]

theorem cert1637 : Nat.Prime 1637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 409] }])

theorem cert14629 : Nat.Prime 14629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 53] }])

theorem cert38711 : Nat.Prime 38711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 79] }])

theorem cert474519439 : Nat.Prime 474519439 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 227, 38711] }]) [cert38711]

theorem cert1898077757 : Nat.Prime 1898077757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 474519439] }]) [cert474519439]

theorem cert3999999999882432569 : Nat.Prime 3999999999882432569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1637, 14629, 1898077757] }]) [cert1637, cert14629, cert1898077757]

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert31397 : Nat.Prime 31397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 167] }])

theorem cert846777091 : Nat.Prime 846777091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29, 31, 31397] }]) [cert31397]

theorem cert242178248027 : Nat.Prime 242178248027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 846777091] }]) [cert846777091]

theorem cert3999999999882432521 : Nat.Prime 3999999999882432521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 23, 1381, 242178248027] }]) [cert1381, cert242178248027]

theorem cert201919 : Nat.Prime 201919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 73, 461] }])

theorem cert4988719 : Nat.Prime 4988719 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17, 137] }])

theorem cert83333333330884009 : Nat.Prime 83333333330884009 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 383, 201919, 4988719] }]) [cert201919, cert4988719]

theorem cert3999999999882432433 : Nat.Prime 3999999999882432433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83333333330884009] }]) [cert83333333330884009]

theorem cert7481 : Nat.Prime 7481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11, 17] }])

theorem cert44887 : Nat.Prime 44887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7481] }]) [cert7481]

theorem cert179549 : Nat.Prime 179549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 44887] }]) [cert44887]

theorem cert19853 : Nat.Prime 19853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 709] }])

theorem cert928251712133 : Nat.Prime 928251712133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 151, 199, 389, 19853] }]) [cert19853]

theorem cert3999999999882432409 : Nat.Prime 3999999999882432409 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 179549, 928251712133] }]) [cert179549, cert928251712133]

theorem cert2767 : Nat.Prime 2767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 461] }])

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert2459 : Nat.Prime 2459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1229] }]) [cert1229]

theorem cert4919 : Nat.Prime 4919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 2459] }]) [cert2459]

theorem cert1042829 : Nat.Prime 1042829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 4919] }]) [cert4919]

theorem cert2085659 : Nat.Prime 2085659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1042829] }]) [cert1042829]

theorem cert708631844477 : Nat.Prime 708631844477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 101, 2085659] }]) [cert2085659]

theorem cert3999999999882432361 : Nat.Prime 3999999999882432361 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 17, 2767, 708631844477] }]) [cert2767, cert708631844477]

theorem cert284413 : Nat.Prime 284413 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 137, 173] }])

theorem cert58020253 : Nat.Prime 58020253 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 284413] }]) [cert284413]

theorem cert160484019799 : Nat.Prime 160484019799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 461, 58020253] }]) [cert58020253]

theorem cert14443561781911 : Nat.Prime 14443561781911 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 160484019799] }]) [cert160484019799]

theorem cert3999999999882432341 : Nat.Prime 3999999999882432341 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 61, 227, 14443561781911] }]) [cert14443561781911]

theorem cert4201 : Nat.Prime 4201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7] }])

theorem cert310042933 : Nat.Prime 310042933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 491, 521] }])

theorem cert31259768676793 : Nat.Prime 31259768676793 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 4201, 310042933] }]) [cert4201, cert310042933]

theorem cert3999999999882432281 : Nat.Prime 3999999999882432281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 457, 31259768676793] }]) [cert31259768676793]

theorem cert17043427 : Nat.Prime 17043427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 547, 577] }])

theorem cert51148278858913 : Nat.Prime 51148278858913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 727, 17043427] }]) [cert17043427]

theorem cert3999999999882432253 : Nat.Prime 3999999999882432253 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 19, 51148278858913] }]) [cert51148278858913]

theorem cert5107 : Nat.Prime 5107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 37] }])

theorem cert7323439 : Nat.Prime 7323439 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 239, 5107] }]) [cert5107]

theorem cert52453 : Nat.Prime 52453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 47] }])

theorem cert314719 : Nat.Prime 314719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 52453] }]) [cert52453]

theorem cert1258877 : Nat.Prime 1258877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 314719] }]) [cert314719]

theorem cert3957909289 : Nat.Prime 3957909289 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 131, 1258877] }]) [cert1258877]

theorem cert3999999999882432199 : Nat.Prime 3999999999882432199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 7323439, 3957909289] }]) [cert7323439, cert3957909289]

theorem cert1481 : Nat.Prime 1481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37] }])

theorem cert2083 : Nat.Prime 2083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 347] }])

theorem cert47951 : Nat.Prime 47951 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 137] }])

theorem cert140837 : Nat.Prime 140837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 257] }])

theorem cert3999999999882432193 : Nat.Prime 3999999999882432193 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1481, 2083, 47951, 140837] }]) [cert1481, cert2083, cert47951, cert140837]

theorem cert2213 : Nat.Prime 2213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 79] }])

theorem cert1199447 : Nat.Prime 1199447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 271, 2213] }]) [cert2213]

theorem cert1709 : Nat.Prime 1709 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])

theorem cert11597 : Nat.Prime 11597 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 223] }])

theorem cert6778191367 : Nat.Prime 6778191367 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 1709, 11597] }]) [cert1709, cert11597]

theorem cert3999999999882432109 : Nat.Prime 3999999999882432109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 1199447, 6778191367] }]) [cert1199447, cert6778191367]

theorem cert2971 : Nat.Prime 2971 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 11] }])

theorem cert140813 : Nat.Prime 140813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 47, 107] }])

theorem cert281627 : Nat.Prime 281627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 140813] }]) [cert140813]

theorem cert111524293 : Nat.Prime 111524293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 281627] }]) [cert281627]

theorem cert11928192282109 : Nat.Prime 11928192282109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2971, 111524293] }]) [cert2971, cert111524293]

theorem cert3999999999882432061 : Nat.Prime 3999999999882432061 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 23, 11928192282109] }]) [cert11928192282109]

theorem cert11442777473 : Nat.Prime 11442777473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 23, 37, 43, 349] }])

theorem cert3999999999882432041 : Nat.Prime 3999999999882432041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 359, 2213, 11442777473] }]) [cert2213, cert11442777473]

theorem cert1319 : Nat.Prime 1319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659] }])

theorem cert3407 : Nat.Prime 3407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 131] }])

theorem cert20443 : Nat.Prime 20443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3407] }]) [cert3407]

theorem cert6917 : Nat.Prime 6917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 19] }])

theorem cert55337 : Nat.Prime 55337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6917] }]) [cert6917]

theorem cert1660111 : Nat.Prime 1660111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 55337] }]) [cert55337]

theorem cert3999999999882431947 : Nat.Prime 3999999999882431947 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53, 281, 1319, 20443, 1660111] }]) [cert1319, cert20443, cert1660111]

theorem cert4507 : Nat.Prime 4507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 751] }])

theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert2005722913 : Nat.Prime 2005722913 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23, 409, 2221] }]) [cert2221]

theorem cert24068674957 : Nat.Prime 24068674957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2005722913] }]) [cert2005722913]

theorem cert3999999999882431927 : Nat.Prime 3999999999882431927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 103, 179, 4507, 24068674957] }]) [cert4507, cert24068674957]

theorem cert1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])

theorem cert3943 : Nat.Prime 3943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 73] }])

theorem cert212923 : Nat.Prime 212923 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3943] }]) [cert3943]

theorem cert67816061 : Nat.Prime 67816061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 17, 67, 229] }])

theorem cert3999999999882431849 : Nat.Prime 3999999999882431849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 1117, 212923, 67816061] }]) [cert1117, cert212923, cert67816061]

theorem cert255641 : Nat.Prime 255641 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 11, 83] }])

theorem cert2045129 : Nat.Prime 2045129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 255641] }]) [cert255641]

theorem cert593291 : Nat.Prime 593291 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 79, 751] }])

theorem cert6112083883 : Nat.Prime 6112083883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 101, 593291] }]) [cert593291]

theorem cert244483355321 : Nat.Prime 244483355321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 6112083883] }]) [cert6112083883]

theorem cert488966710643 : Nat.Prime 488966710643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 244483355321] }]) [cert244483355321]

theorem cert3999999999882431789 : Nat.Prime 3999999999882431789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2045129, 488966710643] }]) [cert2045129, cert488966710643]

theorem cert84457 : Nat.Prime 84457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 23] }])

theorem cert17229229 : Nat.Prime 17229229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 84457] }]) [cert84457]

theorem cert40343 : Nat.Prime 40343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 877] }])

theorem cert80687 : Nat.Prime 80687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 40343] }]) [cert40343]

theorem cert6448989163 : Nat.Prime 6448989163 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 11, 173, 80687] }]) [cert80687]

theorem cert3999999999882431773 : Nat.Prime 3999999999882431773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17229229, 6448989163] }]) [cert17229229, cert6448989163]

theorem cert13171 : Nat.Prime 13171 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 439] }])

theorem cert4893113 : Nat.Prime 4893113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 23, 29, 131] }])

theorem cert31276778297 : Nat.Prime 31276778297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 47, 4893113] }]) [cert4893113]

theorem cert3999999999882431771 : Nat.Prime 3999999999882431771 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 971, 13171, 31276778297] }]) [cert13171, cert31276778297]

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert8233 : Nat.Prime 8233 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7] }])

theorem cert32933 : Nat.Prime 32933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8233] }]) [cert8233]

theorem cert4349471321633 : Nat.Prime 4349471321633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 79, 89, 587, 32933] }]) [cert32933]

theorem cert3999999999882431717 : Nat.Prime 3999999999882431717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 223, 1031, 4349471321633] }]) [cert1031, cert4349471321633]

theorem cert5381 : Nat.Prime 5381 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 269] }])

theorem cert107621 : Nat.Prime 107621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 5381] }]) [cert5381]

theorem cert5531 : Nat.Prime 5531 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 79] }])

theorem cert440654771 : Nat.Prime 440654771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31, 257, 5531] }]) [cert5531]

theorem cert3999999999882431687 : Nat.Prime 3999999999882431687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 181, 233, 107621, 440654771] }]) [cert107621, cert440654771]

theorem cert21013 : Nat.Prime 21013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 103] }])

theorem cert3919 : Nat.Prime 3919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 653] }])

theorem cert862181 : Nat.Prime 862181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 3919] }]) [cert3919]

theorem cert5014444697 : Nat.Prime 5014444697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 727, 862181] }]) [cert862181]

theorem cert3999999999882431683 : Nat.Prime 3999999999882431683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 37, 21013, 5014444697] }]) [cert21013, cert5014444697]

theorem cert33533 : Nat.Prime 33533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83, 101] }])

theorem cert52183 : Nat.Prime 52183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 223] }])

theorem cert2683 : Nat.Prime 2683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 149] }])

theorem cert10733 : Nat.Prime 10733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2683] }]) [cert2683]

theorem cert64399 : Nat.Prime 64399 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 10733] }]) [cert10733]

theorem cert9940456664287 : Nat.Prime 9940456664287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 29, 52183, 64399] }]) [cert52183, cert64399]

theorem cert3999999999882431653 : Nat.Prime 3999999999882431653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 33533, 9940456664287] }]) [cert33533, cert9940456664287]

theorem cert3517 : Nat.Prime 3517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 293] }])

theorem cert11471 : Nat.Prime 11471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 31, 37] }])

theorem cert5659163 : Nat.Prime 5659163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 199, 241] }])

theorem cert11318327 : Nat.Prime 11318327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5659163] }]) [cert5659163]

theorem cert3999999999882431641 : Nat.Prime 3999999999882431641 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 73, 3517, 11471, 11318327] }]) [cert3517, cert11471, cert11318327]

theorem cert27271 : Nat.Prime 27271 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 101] }])

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert5189 : Nat.Prime 5189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1297] }]) [cert1297]

theorem cert41513 : Nat.Prime 41513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5189] }]) [cert5189]

theorem cert1371008339 : Nat.Prime 1371008339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 337, 41513] }]) [cert41513]

theorem cert73337978069789 : Nat.Prime 73337978069789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 311, 1371008339] }]) [cert1371008339]

theorem cert3999999999882431639 : Nat.Prime 3999999999882431639 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 27271, 73337978069789] }]) [cert27271, cert73337978069789]

theorem cert1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])

theorem cert11897 : Nat.Prime 11897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1487] }]) [cert1487]

theorem cert95177 : Nat.Prime 95177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11897] }]) [cert11897]

theorem cert12212929 : Nat.Prime 12212929 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 13, 233] }])

theorem cert3999999999882431539 : Nat.Prime 3999999999882431539 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 31, 881, 95177, 12212929] }]) [cert95177, cert12212929]

theorem cert36947 : Nat.Prime 36947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 29] }])

theorem cert82022341 : Nat.Prime 82022341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37, 36947] }]) [cert36947]

theorem cert1810397110553 : Nat.Prime 1810397110553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 89, 82022341] }]) [cert82022341]

theorem cert3999999999882431381 : Nat.Prime 3999999999882431381 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 83, 1810397110553] }]) [cert1810397110553]

theorem cert333233 : Nat.Prime 333233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59, 353] }])

theorem cert2897 : Nat.Prime 2897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 181] }])

theorem cert17383 : Nat.Prime 17383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2897] }]) [cert2897]

theorem cert521491 : Nat.Prime 521491 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17383] }]) [cert17383]

theorem cert347556020807 : Nat.Prime 347556020807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 333233, 521491] }]) [cert333233, cert521491]

theorem cert3999999999882431353 : Nat.Prime 3999999999882431353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 499, 347556020807] }]) [cert347556020807]

theorem cert2441 : Nat.Prime 2441 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 61] }])

theorem cert334493 : Nat.Prime 334493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 4919] }]) [cert4919]

theorem cert2006959 : Nat.Prime 2006959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 334493] }]) [cert334493]

theorem cert218081 : Nat.Prime 218081 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 29, 47] }])

theorem cert10467889 : Nat.Prime 10467889 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 218081] }]) [cert218081]

theorem cert3999999999882431299 : Nat.Prime 3999999999882431299 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 13, 2441, 2006959, 10467889] }]) [cert2441, cert2006959, cert10467889]

theorem cert15439 : Nat.Prime 15439 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 83] }])

theorem cert19249 : Nat.Prime 19249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 401] }])

theorem cert2161 : Nat.Prime 2161 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5] }])

theorem cert47543 : Nat.Prime 47543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 2161] }]) [cert2161]

theorem cert6846193 : Nat.Prime 6846193 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47543] }]) [cert47543]

theorem cert3999999999882431219 : Nat.Prime 3999999999882431219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 983, 15439, 19249, 6846193] }]) [cert15439, cert19249, cert6846193]

theorem cert40806187 : Nat.Prime 40806187 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 23, 79, 197] }])

theorem cert5059967189 : Nat.Prime 5059967189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 40806187] }]) [cert40806187]

theorem cert144300144295903 : Nat.Prime 144300144295903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 97, 5059967189] }]) [cert5059967189]

theorem cert3999999999882431161 : Nat.Prime 3999999999882431161 := by
  primality (cert := .witnesses [.lucas { root := 52, primeFactors := [2, 3, 5, 7, 11, 144300144295903] }]) [cert144300144295903]

theorem cert57077 : Nat.Prime 57077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 751] }])

theorem cert2511389 : Nat.Prime 2511389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 57077] }]) [cert57077]

theorem cert2003 : Nat.Prime 2003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13] }])

theorem cert4007 : Nat.Prime 4007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2003] }]) [cert2003]

theorem cert32057 : Nat.Prime 32057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4007] }]) [cert4007]

theorem cert22121445763 : Nat.Prime 22121445763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 983, 32057] }]) [cert32057]

theorem cert88485783053 : Nat.Prime 88485783053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 22121445763] }]) [cert22121445763]

theorem cert3999999999882431107 : Nat.Prime 3999999999882431107 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2511389, 88485783053] }]) [cert2511389, cert88485783053]

theorem cert5051 : Nat.Prime 5051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 101] }])

theorem cert10103 : Nat.Prime 10103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5051] }]) [cert5051]

theorem cert1301 : Nat.Prime 1301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13] }])

theorem cert377291 : Nat.Prime 377291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 1301] }]) [cert1301]

theorem cert754583 : Nat.Prime 754583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 377291] }]) [cert377291]

theorem cert1319740011179 : Nat.Prime 1319740011179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 193, 197, 754583] }]) [cert754583]

theorem cert3999999999882431101 : Nat.Prime 3999999999882431101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 10103, 1319740011179] }]) [cert10103, cert1319740011179]

theorem cert4013 : Nat.Prime 4013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 59] }])

theorem cert385249 : Nat.Prime 385249 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 4013] }]) [cert4013]

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert740788757 : Nat.Prime 740788757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 131, 977, 1447] }]) [cert1447]

theorem cert3424657534145917 : Nat.Prime 3424657534145917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 385249, 740788757] }]) [cert385249, cert740788757]

theorem cert3999999999882431057 : Nat.Prime 3999999999882431057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 73, 3424657534145917] }]) [cert3424657534145917]

theorem cert2693 : Nat.Prime 2693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 673] }])

theorem cert871597 : Nat.Prime 871597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 31, 71] }])

theorem cert3999999999882431003 : Nat.Prime 3999999999882431003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 211, 337, 521, 2693, 871597] }]) [cert2693, cert871597]

theorem cert18371 : Nat.Prime 18371 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 167] }])

theorem cert1367 : Nat.Prime 1367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 683] }])

theorem cert60149 : Nat.Prime 60149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1367] }]) [cert1367]

theorem cert9072269700167 : Nat.Prime 9072269700167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 229, 509, 647, 60149] }]) [cert60149]

theorem cert3999999999882430969 : Nat.Prime 3999999999882430969 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 18371, 9072269700167] }]) [cert18371, cert9072269700167]

theorem cert6763 : Nat.Prime 6763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23] }])

theorem cert4637 : Nat.Prime 4637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 61] }])

theorem cert6131 : Nat.Prime 6131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 613] }])

theorem cert170576683 : Nat.Prime 170576683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4637, 6131] }]) [cert4637, cert6131]

theorem cert3752687027 : Nat.Prime 3752687027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 170576683] }]) [cert170576683]

theorem cert913659205089637 : Nat.Prime 913659205089637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6763, 3752687027] }]) [cert6763, cert3752687027]

theorem cert3999999999882430787 : Nat.Prime 3999999999882430787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 199, 913659205089637] }]) [cert913659205089637]

theorem cert24077 : Nat.Prime 24077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 463] }])

theorem cert192617 : Nat.Prime 192617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 24077] }]) [cert24077]

theorem cert1155703 : Nat.Prime 1155703 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 192617] }]) [cert192617]

theorem cert5081 : Nat.Prime 5081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 127] }])

theorem cert91459 : Nat.Prime 91459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5081] }]) [cert5081]

theorem cert15161 : Nat.Prime 15161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 379] }])

theorem cert30323 : Nat.Prime 30323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 15161] }]) [cert15161]

theorem cert788399 : Nat.Prime 788399 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 13, 30323] }]) [cert30323]

theorem cert144212368283 : Nat.Prime 144212368283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 91459, 788399] }]) [cert91459, cert788399]

theorem cert3999999999882430777 : Nat.Prime 3999999999882430777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1155703, 144212368283] }]) [cert1155703, cert144212368283]

theorem cert420811 : Nat.Prime 420811 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 13, 83] }])

theorem cert15887 : Nat.Prime 15887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])

theorem cert889673 : Nat.Prime 889673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 15887] }]) [cert15887]

theorem cert8658008657754179 : Nat.Prime 8658008657754179 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 31, 373, 420811, 889673] }]) [cert420811, cert889673]

theorem cert3999999999882430699 : Nat.Prime 3999999999882430699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 8658008657754179] }]) [cert8658008657754179]

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert1231 : Nat.Prime 1231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert3566473 : Nat.Prime 3566473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 23, 71] }])

theorem cert1481034976819 : Nat.Prime 1481034976819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 1033, 3566473] }]) [cert1033, cert3566473]

theorem cert3999999999882430667 : Nat.Prime 3999999999882430667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1097, 1231, 1481034976819] }]) [cert1097, cert1231, cert1481034976819]

theorem cert33409 : Nat.Prime 33409 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29] }])

theorem cert12954039069001 : Nat.Prime 12954039069001 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 307, 421, 33409] }]) [cert33409]

theorem cert155448468828013 : Nat.Prime 155448468828013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 12954039069001] }]) [cert12954039069001]

theorem cert3999999999882430517 : Nat.Prime 3999999999882430517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 919, 155448468828013] }]) [cert155448468828013]

theorem cert4649 : Nat.Prime 4649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 83] }])

theorem cert11250581 : Nat.Prime 11250581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 4649] }]) [cert4649]

theorem cert1480081434037 : Nat.Prime 1480081434037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 577, 11250581] }]) [cert11250581]

theorem cert3999999999882430499 : Nat.Prime 3999999999882430499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 59, 619, 1480081434037] }]) [cert1480081434037]

theorem cert18661 : Nat.Prime 18661 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 311] }])

theorem cert186391987003 : Nat.Prime 186391987003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 31, 379] }])

theorem cert3999999999882430451 : Nat.Prime 3999999999882430451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 18661, 186391987003] }]) [cert18661, cert186391987003]

theorem cert3583 : Nat.Prime 3583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 199] }])

theorem cert57329 : Nat.Prime 57329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3583] }]) [cert3583]

theorem cert1493 : Nat.Prime 1493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373] }])

theorem cert43607947111 : Nat.Prime 43607947111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13, 823, 1493] }]) [cert1493]

theorem cert1999999999941215201 : Nat.Prime 1999999999941215201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 57329, 43607947111] }]) [cert57329, cert43607947111]

theorem cert3999999999882430403 : Nat.Prime 3999999999882430403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999941215201] }]) [cert1999999999941215201]

theorem cert3767 : Nat.Prime 3767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 269] }])

theorem cert3011 : Nat.Prime 3011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 43] }])

theorem cert114419 : Nat.Prime 114419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 3011] }]) [cert3011]

theorem cert387193897 : Nat.Prime 387193897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 114419] }]) [cert114419]

theorem cert75846638095537 : Nat.Prime 75846638095537 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 11, 53, 387193897] }]) [cert387193897]

theorem cert3999999999882430307 : Nat.Prime 3999999999882430307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 3767, 75846638095537] }]) [cert3767, cert75846638095537]

theorem cert89839 : Nat.Prime 89839 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 23, 31] }])

theorem cert230393 : Nat.Prime 230393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 929] }])

theorem cert59902181 : Nat.Prime 59902181 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 230393] }]) [cert230393]

theorem cert9105131513 : Nat.Prime 9105131513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 59902181] }]) [cert59902181]

theorem cert3999999999882430231 : Nat.Prime 3999999999882430231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 163, 89839, 9105131513] }]) [cert89839, cert9105131513]

theorem cert9151 : Nat.Prime 9151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])

theorem cert13506877 : Nat.Prime 13506877 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 41, 9151] }]) [cert9151]

end Rolled03Anchors
