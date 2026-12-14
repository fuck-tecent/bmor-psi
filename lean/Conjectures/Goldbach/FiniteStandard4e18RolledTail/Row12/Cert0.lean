import Mathlib.Tactic.Primality
namespace Rolled12Anchors
theorem cert3529 : Nat.Prime 3529 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7] }])

theorem cert141161 : Nat.Prime 141161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 3529] }]) [cert3529]

theorem cert20609507 : Nat.Prime 20609507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 141161] }]) [cert141161]

theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert46744987 : Nat.Prime 46744987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 193, 1091] }]) [cert1091]

theorem cert3999999999957930169 : Nat.Prime 3999999999957930169 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 173, 20609507, 46744987] }]) [cert20609507, cert46744987]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert153641 : Nat.Prime 153641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 23, 167] }])

theorem cert307283 : Nat.Prime 307283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 153641] }]) [cert153641]

theorem cert6145661 : Nat.Prime 6145661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 307283] }]) [cert307283]

theorem cert1033829 : Nat.Prime 1033829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 61, 223] }])

theorem cert12405949 : Nat.Prime 12405949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1033829] }]) [cert1033829]

theorem cert3999999999957930097 : Nat.Prime 3999999999957930097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1093, 6145661, 12405949] }]) [cert1093, cert6145661, cert12405949]

theorem cert5273 : Nat.Prime 5273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 659] }])

theorem cert31189 : Nat.Prime 31189 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 23, 113] }])

theorem cert3573049204423 : Nat.Prime 3573049204423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 71, 5273, 31189] }]) [cert5273, cert31189]

theorem cert235821247491919 : Nat.Prime 235821247491919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 3573049204423] }]) [cert3573049204423]

theorem cert3999999999957930079 : Nat.Prime 3999999999957930079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 257, 235821247491919] }]) [cert235821247491919]

theorem cert1386773 : Nat.Prime 1386773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 71, 257] }])

theorem cert167771 : Nat.Prime 167771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 883] }])

theorem cert357687773 : Nat.Prime 357687773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 41, 167771] }]) [cert167771]

theorem cert20833333333114219 : Nat.Prime 20833333333114219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1386773, 357687773] }]) [cert1386773, cert357687773]

theorem cert3999999999957930049 : Nat.Prime 3999999999957930049 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 20833333333114219] }]) [cert20833333333114219]

theorem cert6473 : Nat.Prime 6473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 809] }])

theorem cert38839 : Nat.Prime 38839 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 6473] }]) [cert6473]

theorem cert487740163 : Nat.Prime 487740163 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 13, 23, 38839] }]) [cert38839]

theorem cert1950960653 : Nat.Prime 1950960653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 487740163] }]) [cert487740163]

theorem cert409701737131 : Nat.Prime 409701737131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 1950960653] }]) [cert1950960653]

theorem cert7374631268359 : Nat.Prime 7374631268359 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 409701737131] }]) [cert409701737131]

theorem cert737463126835901 : Nat.Prime 737463126835901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7374631268359] }]) [cert7374631268359]

theorem cert1474926253671803 : Nat.Prime 1474926253671803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 737463126835901] }]) [cert737463126835901]

theorem cert17699115044061637 : Nat.Prime 17699115044061637 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1474926253671803] }]) [cert1474926253671803]

theorem cert3999999999957929963 : Nat.Prime 3999999999957929963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 17699115044061637] }]) [cert17699115044061637]

theorem cert621353 : Nat.Prime 621353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101, 769] }])

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert17207 : Nat.Prime 17207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 1229] }]) [cert1229]

theorem cert1045738219 : Nat.Prime 1045738219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1447, 17207] }]) [cert1447, cert17207]

theorem cert3999999999957929893 : Nat.Prime 3999999999957929893 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19, 621353, 1045738219] }]) [cert621353, cert1045738219]

theorem cert1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])

theorem cert2837 : Nat.Prime 2837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 709] }])

theorem cert1429849 : Nat.Prime 1429849 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 2837] }]) [cert2837]

theorem cert5719397 : Nat.Prime 5719397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1429849] }]) [cert1429849]

theorem cert5417 : Nat.Prime 5417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 677] }])

theorem cert22361377 : Nat.Prime 22361377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 5417] }]) [cert5417]

theorem cert1790510295415367 : Nat.Prime 1790510295415367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 5719397, 22361377] }]) [cert5719397, cert22361377]

theorem cert3999999999957929879 : Nat.Prime 3999999999957929879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1117, 1790510295415367] }]) [cert1117, cert1790510295415367]

theorem cert47129 : Nat.Prime 47129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 137] }])

theorem cert7917673 : Nat.Prime 7917673 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 47129] }]) [cert47129]

theorem cert31670693 : Nat.Prime 31670693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7917673] }]) [cert7917673]

theorem cert63341387 : Nat.Prime 63341387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31670693] }]) [cert31670693]

theorem cert566572237954381 : Nat.Prime 566572237954381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 31, 229, 63341387] }]) [cert63341387]

theorem cert3999999999957929861 : Nat.Prime 3999999999957929861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 353, 566572237954381] }]) [cert566572237954381]

theorem cert27697 : Nat.Prime 27697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 577] }])

theorem cert3823 : Nat.Prime 3823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13] }])

theorem cert38231 : Nat.Prime 38231 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 3823] }]) [cert3823]

theorem cert2423 : Nat.Prime 2423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 173] }])

theorem cert702671 : Nat.Prime 702671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 29, 2423] }]) [cert2423]

theorem cert1405343 : Nat.Prime 1405343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 702671] }]) [cert702671]

theorem cert134912929 : Nat.Prime 134912929 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1405343] }]) [cert1405343]

theorem cert10315712377199 : Nat.Prime 10315712377199 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 38231, 134912929] }]) [cert38231, cert134912929]

theorem cert3999999999957929843 : Nat.Prime 3999999999957929843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 27697, 10315712377199] }]) [cert27697, cert10315712377199]

theorem cert18089 : Nat.Prime 18089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 19] }])

theorem cert24854287 : Nat.Prime 24854287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 229, 18089] }]) [cert18089]

theorem cert15612071253329 : Nat.Prime 15612071253329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 43, 83, 24854287] }]) [cert24854287]

theorem cert3999999999957929749 : Nat.Prime 3999999999957929749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 647, 15612071253329] }]) [cert15612071253329]

theorem cert237821 : Nat.Prime 237821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 23, 47] }])

theorem cert5413 : Nat.Prime 5413 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 41] }])

theorem cert32479 : Nat.Prime 32479 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5413] }]) [cert5413]

theorem cert389749 : Nat.Prime 389749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 32479] }]) [cert32479]

theorem cert3999999999957929731 : Nat.Prime 3999999999957929731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 43, 59, 237821, 389749] }]) [cert237821, cert389749]

theorem cert5791 : Nat.Prime 5791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 193] }])

theorem cert21252971 : Nat.Prime 21252971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 367, 5791] }]) [cert5791]

theorem cert468181543 : Nat.Prime 468181543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 53, 149, 241] }])

theorem cert3999999999957929707 : Nat.Prime 3999999999957929707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 21252971, 468181543] }]) [cert21252971, cert468181543]

theorem cert2017 : Nat.Prime 2017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7] }])

theorem cert220907 : Nat.Prime 220907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 31, 509] }])

theorem cert498737599 : Nat.Prime 498737599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151, 733, 751] }])

theorem cert3999999999957929659 : Nat.Prime 3999999999957929659 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 2017, 220907, 498737599] }]) [cert2017, cert220907, cert498737599]

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert297613 : Nat.Prime 297613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1181] }]) [cert1181]

theorem cert5367727 : Nat.Prime 5367727 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 13, 29, 113] }])

theorem cert83070277453853 : Nat.Prime 83070277453853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 297613, 5367727] }]) [cert297613, cert5367727]

theorem cert3999999999957929657 : Nat.Prime 3999999999957929657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 463, 83070277453853] }]) [cert83070277453853]

theorem cert1549 : Nat.Prime 1549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert2953 : Nat.Prime 2953 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 41] }])

theorem cert29531 : Nat.Prime 29531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2953] }]) [cert2953]

theorem cert1476551 : Nat.Prime 1476551 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 29531] }]) [cert29531]

theorem cert1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])

theorem cert17627 : Nat.Prime 17627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1259] }]) [cert1259]

theorem cert145740037 : Nat.Prime 145740037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 53, 17627] }]) [cert17627]

theorem cert3999999999957929557 : Nat.Prime 3999999999957929557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1549, 1476551, 145740037] }]) [cert1549, cert1476551, cert145740037]

theorem cert9049 : Nat.Prime 9049 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 29] }])

theorem cert338016347 : Nat.Prime 338016347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 983, 9049] }]) [cert9049]

theorem cert43266092417 : Nat.Prime 43266092417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 338016347] }]) [cert338016347]

theorem cert3999999999957929551 : Nat.Prime 3999999999957929551 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 5, 11, 19, 983, 43266092417] }]) [cert43266092417]

theorem cert257053 : Nat.Prime 257053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 691] }])

theorem cert1699 : Nat.Prime 1699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 283] }])

theorem cert5058840461 : Nat.Prime 5058840461 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 53, 1699] }]) [cert1699]

theorem cert2600780234042867 : Nat.Prime 2600780234042867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 257053, 5058840461] }]) [cert257053, cert5058840461]

theorem cert3999999999957929447 : Nat.Prime 3999999999957929447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 769, 2600780234042867] }]) [cert2600780234042867]

theorem cert76289 : Nat.Prime 76289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149] }])

theorem cert3929 : Nat.Prime 3929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 491] }])

theorem cert353611 : Nat.Prime 353611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 3929] }]) [cert3929]

theorem cert10736698572443 : Nat.Prime 10736698572443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 199, 76289, 353611] }]) [cert76289, cert353611]

theorem cert3999999999957929423 : Nat.Prime 3999999999957929423 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 13, 23, 89, 10736698572443] }]) [cert10736698572443]

theorem cert4793 : Nat.Prime 4793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 599] }])

theorem cert862991 : Nat.Prime 862991 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 211, 409] }])

theorem cert2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert3267041 : Nat.Prime 3267041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 2917] }]) [cert2917]

theorem cert3999999999957929369 : Nat.Prime 3999999999957929369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 4793, 862991, 3267041] }]) [cert4793, cert862991, cert3267041]

theorem cert2393 : Nat.Prime 2393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23] }])

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert2377 : Nat.Prime 2377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])

theorem cert13130549 : Nat.Prime 13130549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1381, 2377] }]) [cert1381, cert2377]

theorem cert188528422543 : Nat.Prime 188528422543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2393, 13130549] }]) [cert2393, cert13130549]

theorem cert83333333332456861 : Nat.Prime 83333333332456861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 53, 139, 188528422543] }]) [cert188528422543]

theorem cert3999999999957929329 : Nat.Prime 3999999999957929329 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 83333333332456861] }]) [cert83333333332456861]

theorem cert4519 : Nat.Prime 4519 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 251] }])

theorem cert189799 : Nat.Prime 189799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 4519] }]) [cert4519]

theorem cert3237315919 : Nat.Prime 3237315919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 191, 263, 467] }])

theorem cert3999999999957929311 : Nat.Prime 3999999999957929311 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 31, 189799, 3237315919] }]) [cert189799, cert3237315919]

theorem cert2371 : Nat.Prime 2371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79] }])

theorem cert52163 : Nat.Prime 52163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2371] }]) [cert2371]

theorem cert104327 : Nat.Prime 104327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 52163] }]) [cert52163]

theorem cert29002907 : Nat.Prime 29002907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 104327] }]) [cert104327]

theorem cert2693 : Nat.Prime 2693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 673] }])

theorem cert813287 : Nat.Prime 813287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 151, 2693] }]) [cert2693]

theorem cert13791720947 : Nat.Prime 13791720947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 139, 813287] }]) [cert813287]

theorem cert3999999999957929291 : Nat.Prime 3999999999957929291 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 29002907, 13791720947] }]) [cert29002907, cert13791720947]

theorem cert4549 : Nat.Prime 4549 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 379] }])

theorem cert81883 : Nat.Prime 81883 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4549] }]) [cert4549]

theorem cert1871 : Nat.Prime 1871 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

theorem cert12741511 : Nat.Prime 12741511 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 227, 1871] }]) [cert1871]

theorem cert60606060605423171 : Nat.Prime 60606060605423171 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 37, 157, 81883, 12741511] }]) [cert81883, cert12741511]

theorem cert3999999999957929287 : Nat.Prime 3999999999957929287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 60606060605423171] }]) [cert60606060605423171]

theorem cert3999999999957929281 : Nat.Prime 3999999999957929281 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 53, 139, 188528422543] }]) [cert188528422543]

theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert7027 : Nat.Prime 7027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1171] }]) [cert1171]

theorem cert28109 : Nat.Prime 28109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7027] }]) [cert7027]

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert3697 : Nat.Prime 3697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11] }])

theorem cert49591559 : Nat.Prime 49591559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 353, 3697] }]) [cert3697]

theorem cert1111743569663 : Nat.Prime 1111743569663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 1019, 49591559] }]) [cert1019, cert49591559]

theorem cert2223487139327 : Nat.Prime 2223487139327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1111743569663] }]) [cert1111743569663]

theorem cert3999999999957929153 : Nat.Prime 3999999999957929153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 28109, 2223487139327] }]) [cert28109, cert2223487139327]

theorem cert695491 : Nat.Prime 695491 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 97, 239] }])

theorem cert929175977 : Nat.Prime 929175977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 167, 695491] }]) [cert695491]

theorem cert5064009074651 : Nat.Prime 5064009074651 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 109, 929175977] }]) [cert929175977]

theorem cert3999999999957929089 : Nat.Prime 3999999999957929089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 17, 5064009074651] }]) [cert5064009074651]

theorem cert11369 : Nat.Prime 11369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 29] }])

theorem cert22739 : Nat.Prime 22739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11369] }]) [cert11369]

theorem cert4721 : Nat.Prime 4721 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 59] }])

theorem cert45259 : Nat.Prime 45259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 397] }])

theorem cert1085859449599 : Nat.Prime 1085859449599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 4721, 45259] }]) [cert4721, cert45259]

theorem cert3999999999957929083 : Nat.Prime 3999999999957929083 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 22739, 1085859449599] }]) [cert22739, cert1085859449599]

theorem cert1310261 : Nat.Prime 1310261 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 191] }])

theorem cert1459 : Nat.Prime 1459 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3] }])

theorem cert17509 : Nat.Prime 17509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1459] }]) [cert1459]

theorem cert385199 : Nat.Prime 385199 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 17509] }]) [cert17509]

theorem cert138764858159 : Nat.Prime 138764858159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 281, 641, 385199] }]) [cert385199]

theorem cert3999999999957928979 : Nat.Prime 3999999999957928979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1310261, 138764858159] }]) [cert1310261, cert138764858159]

theorem cert7127 : Nat.Prime 7127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 509] }])

theorem cert4021 : Nat.Prime 4021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 67] }])

theorem cert474479 : Nat.Prime 474479 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 59, 4021] }]) [cert4021]

theorem cert52192691 : Nat.Prime 52192691 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11, 474479] }]) [cert474479]

theorem cert104385383 : Nat.Prime 104385383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 52192691] }]) [cert52192691]

theorem cert13152558259 : Nat.Prime 13152558259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 104385383] }]) [cert104385383]

theorem cert52610233037 : Nat.Prime 52610233037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13152558259] }]) [cert13152558259]

theorem cert3999999999957928933 : Nat.Prime 3999999999957928933 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 127, 7127, 52610233037] }]) [cert7127, cert52610233037]

theorem cert2971 : Nat.Prime 2971 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 11] }])

theorem cert511013 : Nat.Prime 511013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 2971] }]) [cert2971]

theorem cert2089 : Nat.Prime 2089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29] }])

theorem cert7620673 : Nat.Prime 7620673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 2089] }]) [cert2089]

theorem cert3999999999957928849 : Nat.Prime 3999999999957928849 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 1019, 511013, 7620673] }]) [cert1019, cert511013, cert7620673]

theorem cert1601 : Nat.Prime 1601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert3203 : Nat.Prime 3203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1601] }]) [cert1601]

theorem cert21157 : Nat.Prime 21157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 43] }])

theorem cert19214441 : Nat.Prime 19214441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 163, 421] }])

theorem cert614862113 : Nat.Prime 614862113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19214441] }]) [cert19214441]

theorem cert1229724227 : Nat.Prime 1229724227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 614862113] }]) [cert614862113]

theorem cert624414611295337 : Nat.Prime 624414611295337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 21157, 1229724227] }]) [cert21157, cert1229724227]

theorem cert3999999999957928823 : Nat.Prime 3999999999957928823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3203, 624414611295337] }]) [cert3203, cert624414611295337]

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert2819 : Nat.Prime 2819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1409] }]) [cert1409]

theorem cert69191 : Nat.Prime 69191 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 17, 37] }])

theorem cert415147 : Nat.Prime 415147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 69191] }]) [cert69191]

theorem cert5912262031391 : Nat.Prime 5912262031391 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 13, 23, 433, 415147] }]) [cert415147]

theorem cert118245240627821 : Nat.Prime 118245240627821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 5912262031391] }]) [cert5912262031391]

theorem cert3999999999957928789 : Nat.Prime 3999999999957928789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2819, 118245240627821] }]) [cert2819, cert118245240627821]

theorem cert3229 : Nat.Prime 3229 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 269] }])

theorem cert35677 : Nat.Prime 35677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 991] }])

theorem cert10321 : Nat.Prime 10321 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 43] }])

theorem cert13004461 : Nat.Prime 13004461 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 10321] }]) [cert10321]

theorem cert3999999999957928711 : Nat.Prime 3999999999957928711 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 89, 3229, 35677, 13004461] }]) [cert3229, cert35677, cert13004461]

theorem cert5657 : Nat.Prime 5657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 101] }])

theorem cert3903331 : Nat.Prime 3903331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23, 5657] }]) [cert5657]

theorem cert2739283 : Nat.Prime 2739283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 13, 29, 173] }])

theorem cert3971960351 : Nat.Prime 3971960351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 29, 2739283] }]) [cert2739283]

theorem cert3999999999957928699 : Nat.Prime 3999999999957928699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 3903331, 3971960351] }]) [cert3903331, cert3971960351]

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert302189 : Nat.Prime 302189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 2437] }]) [cert2437]

theorem cert163621 : Nat.Prime 163621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 101] }])

theorem cert152167531 : Nat.Prime 152167531 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 31, 163621] }]) [cert163621]

theorem cert3999999999957928693 : Nat.Prime 3999999999957928693 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 659, 302189, 152167531] }]) [cert302189, cert152167531]

theorem cert2153 : Nat.Prime 2153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 269] }])

theorem cert12919 : Nat.Prime 12919 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 2153] }]) [cert2153]

theorem cert1136299 : Nat.Prime 1136299 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 229, 827] }])

theorem cert3096391 : Nat.Prime 3096391 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11, 853] }])

theorem cert3999999999957928649 : Nat.Prime 3999999999957928649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 12919, 1136299, 3096391] }]) [cert12919, cert1136299, cert3096391]

theorem cert218320829 : Nat.Prime 218320829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47, 193, 547] }])

theorem cert39297749221 : Nat.Prime 39297749221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 218320829] }]) [cert218320829]

theorem cert2544529262059751 : Nat.Prime 2544529262059751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 37, 39297749221] }]) [cert39297749221]

theorem cert3999999999957928573 : Nat.Prime 3999999999957928573 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 131, 2544529262059751] }]) [cert2544529262059751]

theorem cert66697 : Nat.Prime 66697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 397] }])

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert2579 : Nat.Prime 2579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1289] }]) [cert1289]

theorem cert81398399 : Nat.Prime 81398399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 43, 367, 2579] }]) [cert2579]

theorem cert23529411764458403 : Nat.Prime 23529411764458403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 197, 66697, 81398399] }]) [cert66697, cert81398399]

theorem cert3999999999957928511 : Nat.Prime 3999999999957928511 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 17, 23529411764458403] }]) [cert23529411764458403]

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert1113481 : Nat.Prime 1113481 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 1031] }]) [cert1031]

theorem cert276151 : Nat.Prime 276151 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 263] }])

theorem cert1088587243 : Nat.Prime 1088587243 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 73, 276151] }]) [cert276151]

theorem cert6531523459 : Nat.Prime 6531523459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1088587243] }]) [cert1088587243]

theorem cert3999999999957928451 : Nat.Prime 3999999999957928451 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 11, 1113481, 6531523459] }]) [cert1113481, cert6531523459]

theorem cert6277 : Nat.Prime 6277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 523] }])

theorem cert251081 : Nat.Prime 251081 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 6277] }]) [cert6277]

theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])

theorem cert533134123 : Nat.Prime 533134123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 211, 373, 1129] }]) [cert1129]

theorem cert3999999999957928367 : Nat.Prime 3999999999957928367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 223, 251081, 533134123] }]) [cert251081, cert533134123]

theorem cert2063 : Nat.Prime 2063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1031] }]) [cert1031]

theorem cert3463 : Nat.Prime 3463 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 577] }])

theorem cert1009 : Nat.Prime 1009 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7] }])

theorem cert72253 : Nat.Prime 72253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])

theorem cert291613109 : Nat.Prime 291613109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1009, 72253] }]) [cert1009, cert72253]

theorem cert3999999999957928321 : Nat.Prime 3999999999957928321 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 2063, 3463, 291613109] }]) [cert2063, cert3463, cert291613109]

theorem cert6883 : Nat.Prime 6883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 37] }])

theorem cert7589 : Nat.Prime 7589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 271] }])

theorem cert60493 : Nat.Prime 60493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71] }])

theorem cert55895533 : Nat.Prime 55895533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 60493] }]) [cert60493]

theorem cert3999999999957928271 : Nat.Prime 3999999999957928271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 137, 6883, 7589, 55895533] }]) [cert6883, cert7589, cert55895533]

theorem cert2411 : Nat.Prime 2411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 241] }])

theorem cert151153 : Nat.Prime 151153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 67] }])

theorem cert17589821 : Nat.Prime 17589821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 41, 1129] }]) [cert1129]

theorem cert5488024153 : Nat.Prime 5488024153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 17589821] }]) [cert17589821]

theorem cert3999999999957928199 : Nat.Prime 3999999999957928199 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2411, 151153, 5488024153] }]) [cert2411, cert151153, cert5488024153]

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert13275739 : Nat.Prime 13275739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 509] }])

theorem cert2363081543 : Nat.Prime 2363081543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 89, 13275739] }]) [cert13275739]

theorem cert25625256252293 : Nat.Prime 25625256252293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2711, 2363081543] }]) [cert2711, cert2363081543]

theorem cert3999999999957928129 : Nat.Prime 3999999999957928129 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 271, 25625256252293] }]) [cert25625256252293]

theorem cert1373 : Nat.Prime 1373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7] }])

theorem cert26107 : Nat.Prime 26107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 229] }])

theorem cert29928177163 : Nat.Prime 29928177163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 23, 71, 26107] }]) [cert26107]

theorem cert18675182549713 : Nat.Prime 18675182549713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 29928177163] }]) [cert29928177163]

theorem cert51282051281511899 : Nat.Prime 51282051281511899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1373, 18675182549713] }]) [cert1373, cert18675182549713]

end Rolled12Anchors
