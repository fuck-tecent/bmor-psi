import Mathlib.Tactic.Primality
namespace Rolled06Anchors
theorem cert3593 : Nat.Prime 3593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 449] }])

theorem cert2069569 : Nat.Prime 2069569 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 3593] }]) [cert3593]

theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])

theorem cert1131259 : Nat.Prime 1131259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 167, 1129] }]) [cert1129]

theorem cert241596197077 : Nat.Prime 241596197077 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 13, 37, 1131259] }]) [cert1131259]

theorem cert1999999999953799253 : Nat.Prime 1999999999953799253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2069569, 241596197077] }]) [cert2069569, cert241596197077]

theorem cert3999999999907598507 : Nat.Prime 3999999999907598507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999953799253] }]) [cert1999999999953799253]

theorem cert176161 : Nat.Prime 176161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 367] }])

theorem cert7817 : Nat.Prime 7817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 977] }])

theorem cert67679587 : Nat.Prime 67679587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 37, 7817] }]) [cert7817]

theorem cert3999999999907598501 : Nat.Prime 3999999999907598501 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 61, 176161, 67679587] }]) [cert176161, cert67679587]

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert4713013 : Nat.Prime 4713013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 151] }])

theorem cert25526809531121 : Nat.Prime 25526809531121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 79, 857, 4713013] }]) [cert4713013]

theorem cert3999999999907598459 : Nat.Prime 3999999999907598459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 1667, 25526809531121] }]) [cert1667, cert25526809531121]

theorem cert19073 : Nat.Prime 19073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149] }])

theorem cert2351 : Nat.Prime 2351 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 47] }])

theorem cert3491 : Nat.Prime 3491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 349] }])

theorem cert49244047 : Nat.Prime 49244047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2351, 3491] }]) [cert2351, cert3491]

theorem cert96025891651 : Nat.Prime 96025891651 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 49244047] }]) [cert49244047]

theorem cert25641025640433323 : Nat.Prime 25641025640433323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19073, 96025891651] }]) [cert19073, cert96025891651]

theorem cert3999999999907598389 : Nat.Prime 3999999999907598389 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 25641025640433323] }]) [cert25641025640433323]

theorem cert10177 : Nat.Prime 10177 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 53] }])

theorem cert101771 : Nat.Prime 101771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 10177] }]) [cert10177]

theorem cert105649 : Nat.Prime 105649 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 31, 71] }])

theorem cert9137 : Nat.Prime 9137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 571] }])

theorem cert237563 : Nat.Prime 237563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 9137] }]) [cert9137]

theorem cert3999999999907598383 : Nat.Prime 3999999999907598383 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 29, 101771, 105649, 237563] }]) [cert101771, cert105649, cert237563]

theorem cert214541 : Nat.Prime 214541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 631] }])

theorem cert429083 : Nat.Prime 429083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 214541] }]) [cert214541]

theorem cert266031461 : Nat.Prime 266031461 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 31, 429083] }]) [cert429083]

theorem cert33211 : Nat.Prime 33211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 41] }])

theorem cert52207693 : Nat.Prime 52207693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 131, 33211] }]) [cert33211]

theorem cert313246159 : Nat.Prime 313246159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 52207693] }]) [cert52207693]

theorem cert166666666662816599 : Nat.Prime 166666666662816599 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 266031461, 313246159] }]) [cert266031461, cert313246159]

theorem cert3999999999907598377 : Nat.Prime 3999999999907598377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 166666666662816599] }]) [cert166666666662816599]

theorem cert7507 : Nat.Prime 7507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 139] }])

theorem cert52201 : Nat.Prime 52201 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 29] }])

theorem cert22593114811 : Nat.Prime 22593114811 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 229, 52201] }]) [cert52201]

theorem cert3999999999907598369 : Nat.Prime 3999999999907598369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 67, 7507, 22593114811] }]) [cert7507, cert22593114811]

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert90053 : Nat.Prime 90053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 479] }])

theorem cert2341379 : Nat.Prime 2341379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 90053] }]) [cert90053]

theorem cert280965481 : Nat.Prime 280965481 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 2341379] }]) [cert2341379]

theorem cert195551974777 : Nat.Prime 195551974777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 280965481] }]) [cert280965481]

theorem cert1955519747771 : Nat.Prime 1955519747771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 195551974777] }]) [cert195551974777]

theorem cert3999999999907598333 : Nat.Prime 3999999999907598333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433, 1181, 1955519747771] }]) [cert1181, cert1955519747771]

theorem cert144481 : Nat.Prime 144481 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 43] }])

theorem cert3178583 : Nat.Prime 3178583 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 144481] }]) [cert144481]

theorem cert3671 : Nat.Prime 3671 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 367] }])

theorem cert22027 : Nat.Prime 22027 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3671] }]) [cert3671]

theorem cert2599187 : Nat.Prime 2599187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 22027] }]) [cert22027]

theorem cert176744717 : Nat.Prime 176744717 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 2599187] }]) [cert2599187]

theorem cert3999999999907598321 : Nat.Prime 3999999999907598321 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 89, 3178583, 176744717] }]) [cert3178583, cert176744717]

theorem cert9973 : Nat.Prime 9973 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 277] }])

theorem cert29641 : Nat.Prime 29641 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13, 19] }])

theorem cert581912113 : Nat.Prime 581912113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 409, 29641] }]) [cert29641]

theorem cert3999999999907598251 : Nat.Prime 3999999999907598251 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 919, 9973, 581912113] }]) [cert9973, cert581912113]

theorem cert3999999999907598233 : Nat.Prime 3999999999907598233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 19073, 96025891651] }]) [cert19073, cert96025891651]

theorem cert2743933 : Nat.Prime 2743933 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 251, 911] }])

theorem cert20129 : Nat.Prime 20129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 37] }])

theorem cert38687939 : Nat.Prime 38687939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 20129] }]) [cert20129]

theorem cert3999999999907598161 : Nat.Prime 3999999999907598161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 157, 2743933, 38687939] }]) [cert2743933, cert38687939]

theorem cert2657 : Nat.Prime 2657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 83] }])

theorem cert526087 : Nat.Prime 526087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 2657] }]) [cert2657]

theorem cert7681 : Nat.Prime 7681 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5] }])

theorem cert977791301 : Nat.Prime 977791301 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 19, 67, 7681] }]) [cert7681]

theorem cert666666666651266353 : Nat.Prime 666666666651266353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 526087, 977791301] }]) [cert526087, cert977791301]

theorem cert3999999999907598119 : Nat.Prime 3999999999907598119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666651266353] }]) [cert666666666651266353]

theorem cert153763 : Nat.Prime 153763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 523] }])

theorem cert615053 : Nat.Prime 615053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 153763] }]) [cert153763]

theorem cert1230107 : Nat.Prime 1230107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 615053] }]) [cert615053]

theorem cert19141 : Nat.Prime 19141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 29] }])

theorem cert6948183001 : Nat.Prime 6948183001 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 11, 19141] }]) [cert19141]

theorem cert3999999999907598077 : Nat.Prime 3999999999907598077 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 1230107, 6948183001] }]) [cert1230107, cert6948183001]

theorem cert424961 : Nat.Prime 424961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 83] }])

theorem cert1043704217 : Nat.Prime 1043704217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 307, 424961] }]) [cert424961]

theorem cert3999999999907598047 : Nat.Prime 3999999999907598047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 109, 251, 631, 1043704217] }]) [cert1043704217]

theorem cert7589 : Nat.Prime 7589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 271] }])

theorem cert5471 : Nat.Prime 5471 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 547] }])

theorem cert306377 : Nat.Prime 306377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 5471] }]) [cert5471]

theorem cert3999999999907598023 : Nat.Prime 3999999999907598023 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 79, 401, 431, 7589, 306377] }]) [cert7589, cert306377]

theorem cert53939 : Nat.Prime 53939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 149, 181] }])

theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])

theorem cert5641 : Nat.Prime 5641 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 47] }])

theorem cert167966417 : Nat.Prime 167966417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1861, 5641] }]) [cert1861, cert5641]

theorem cert514985034523 : Nat.Prime 514985034523 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 73, 167966417] }]) [cert167966417]

theorem cert3999999999907597969 : Nat.Prime 3999999999907597969 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 53939, 514985034523] }]) [cert53939, cert514985034523]

theorem cert3067793 : Nat.Prime 3067793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 43] }])

theorem cert8831 : Nat.Prime 8831 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 883] }])

theorem cert27817651 : Nat.Prime 27817651 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 8831] }]) [cert8831]

theorem cert3999999999907597897 : Nat.Prime 3999999999907597897 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 7, 31, 3067793, 27817651] }]) [cert3067793, cert27817651]

theorem cert6133 : Nat.Prime 6133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 73] }])

theorem cert12689 : Nat.Prime 12689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 61] }])

theorem cert35832661470103 : Nat.Prime 35832661470103 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 7, 19, 577, 6133, 12689] }]) [cert6133, cert12689]

theorem cert3999999999907597891 : Nat.Prime 3999999999907597891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 61, 35832661470103] }]) [cert35832661470103]

theorem cert2377 : Nat.Prime 2377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])

theorem cert44640061 : Nat.Prime 44640061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 313, 2377] }]) [cert2377]

theorem cert8961938646361 : Nat.Prime 8961938646361 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 239, 44640061] }]) [cert44640061]

theorem cert3999999999907597853 : Nat.Prime 3999999999907597853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 241, 463, 8961938646361] }]) [cert8961938646361]

theorem cert7757 : Nat.Prime 7757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 277] }])

theorem cert1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])

theorem cert1275847 : Nat.Prime 1275847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 13, 1487] }]) [cert1487]

theorem cert3943 : Nat.Prime 3943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 73] }])

theorem cert4271 : Nat.Prime 4271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61] }])

theorem cert33681107 : Nat.Prime 33681107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3943, 4271] }]) [cert3943, cert4271]

theorem cert3999999999907597837 : Nat.Prime 3999999999907597837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7757, 1275847, 33681107] }]) [cert7757, cert1275847, cert33681107]

theorem cert2753 : Nat.Prime 2753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43] }])

theorem cert5507 : Nat.Prime 5507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2753] }]) [cert2753]

theorem cert56923 : Nat.Prime 56923 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53, 179] }])

theorem cert3999999999907597801 : Nat.Prime 3999999999907597801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 43, 47, 619, 5507, 56923] }]) [cert5507, cert56923]

theorem cert9689 : Nat.Prime 9689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 173] }])

theorem cert116269 : Nat.Prime 116269 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 9689] }]) [cert9689]

theorem cert465077 : Nat.Prime 465077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 116269] }]) [cert116269]

theorem cert1187 : Nat.Prime 1187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 593] }])

theorem cert196043 : Nat.Prime 196043 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 19, 67] }])

theorem cert392087 : Nat.Prime 392087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 196043] }]) [cert196043]

theorem cert430036316557 : Nat.Prime 430036316557 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 1187, 392087] }]) [cert1187, cert392087]

theorem cert3999999999907597781 : Nat.Prime 3999999999907597781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 465077, 430036316557] }]) [cert465077, cert430036316557]

theorem cert28477 : Nat.Prime 28477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 113] }])

theorem cert4717649 : Nat.Prime 4717649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 37, 613] }])

theorem cert7451 : Nat.Prime 7451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 149] }])

theorem cert4962367 : Nat.Prime 4962367 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 7451] }]) [cert7451]

theorem cert3999999999907597747 : Nat.Prime 3999999999907597747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 28477, 4717649, 4962367] }]) [cert28477, cert4717649, cert4962367]

theorem cert32369 : Nat.Prime 32369 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 17] }])

theorem cert1359499 : Nat.Prime 1359499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 32369] }]) [cert32369]

theorem cert2693 : Nat.Prime 2693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 673] }])

theorem cert5387 : Nat.Prime 5387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2693] }]) [cert2693]

theorem cert294226034731 : Nat.Prime 294226034731 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 97, 137, 5387] }]) [cert5387]

theorem cert3999999999907597691 : Nat.Prime 3999999999907597691 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 1359499, 294226034731] }]) [cert1359499, cert294226034731]

theorem cert4261 : Nat.Prime 4261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert765953 : Nat.Prime 765953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 17] }])

theorem cert26264528371 : Nat.Prime 26264528371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 127, 765953] }]) [cert765953]

theorem cert3999999999907597603 : Nat.Prime 3999999999907597603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 37, 4261, 26264528371] }]) [cert4261, cert26264528371]

theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])

theorem cert334381060649 : Nat.Prime 334381060649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 43, 53, 557, 1733] }]) [cert1733]

theorem cert3999999999907597601 : Nat.Prime 3999999999907597601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 787, 334381060649] }]) [cert334381060649]

theorem cert19751 : Nat.Prime 19751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 79] }])

theorem cert3527 : Nat.Prime 3527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 43] }])

theorem cert21163 : Nat.Prime 21163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3527] }]) [cert3527]

theorem cert634891 : Nat.Prime 634891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 21163] }]) [cert21163]

theorem cert13793103447957233 : Nat.Prime 13793103447957233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 23, 61, 19751, 634891] }]) [cert19751, cert634891]

theorem cert3999999999907597571 : Nat.Prime 3999999999907597571 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 29, 13793103447957233] }]) [cert13793103447957233]

theorem cert36313 : Nat.Prime 36313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 89] }])

theorem cert3603277 : Nat.Prime 3603277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101, 991] }])

theorem cert3999999999907597537 : Nat.Prime 3999999999907597537 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 179, 593, 36313, 3603277] }]) [cert36313, cert3603277]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert2027 : Nat.Prime 2027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1013] }]) [cert1013]

theorem cert12163 : Nat.Prime 12163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2027] }]) [cert2027]

theorem cert5051 : Nat.Prime 5051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 101] }])

theorem cert30307 : Nat.Prime 30307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5051] }]) [cert5051]

theorem cert13691 : Nat.Prime 13691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37] }])

theorem cert1752449 : Nat.Prime 1752449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13691] }]) [cert13691]

theorem cert54811038941977 : Nat.Prime 54811038941977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 30307, 1752449] }]) [cert30307, cert1752449]

theorem cert3999999999907597507 : Nat.Prime 3999999999907597507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 12163, 54811038941977] }]) [cert12163, cert54811038941977]

theorem cert9149869 : Nat.Prime 9149869 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 13, 19] }])

theorem cert548992141 : Nat.Prime 548992141 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 9149869] }]) [cert9149869]

theorem cert4511617414739 : Nat.Prime 4511617414739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 587, 548992141] }]) [cert548992141]

theorem cert79999999998151949 : Nat.Prime 79999999998151949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 31, 4511617414739] }]) [cert4511617414739]

theorem cert3999999999907597451 : Nat.Prime 3999999999907597451 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 79999999998151949] }]) [cert79999999998151949]

theorem cert5039 : Nat.Prime 5039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 229] }])

theorem cert10079 : Nat.Prime 10079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5039] }]) [cert5039]

theorem cert8184149 : Nat.Prime 8184149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 10079] }]) [cert10079]

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert232333 : Nat.Prime 232333 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 1019] }]) [cert1019]

theorem cert30203291 : Nat.Prime 30203291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 232333] }]) [cert232333]

theorem cert3999999999907597339 : Nat.Prime 3999999999907597339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 31, 8184149, 30203291] }]) [cert8184149, cert30203291]

theorem cert2129 : Nat.Prime 2129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19] }])

theorem cert472639 : Nat.Prime 472639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 2129] }]) [cert2129]

theorem cert4423 : Nat.Prime 4423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 67] }])

theorem cert30943309 : Nat.Prime 30943309 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 53, 4423] }]) [cert4423]

theorem cert6869414599 : Nat.Prime 6869414599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 30943309] }]) [cert30943309]

theorem cert151127121179 : Nat.Prime 151127121179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 6869414599] }]) [cert6869414599]

theorem cert3999999999907597337 : Nat.Prime 3999999999907597337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 472639, 151127121179] }]) [cert472639, cert151127121179]

theorem cert9941 : Nat.Prime 9941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 71] }])

theorem cert11197 : Nat.Prime 11197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert44789 : Nat.Prime 44789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11197] }]) [cert11197]

theorem cert2245942121 : Nat.Prime 2245942121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 29, 181, 563] }])

theorem cert1999999999953798659 : Nat.Prime 1999999999953798659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9941, 44789, 2245942121] }]) [cert9941, cert44789, cert2245942121]

theorem cert3999999999907597319 : Nat.Prime 3999999999907597319 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1999999999953798659] }]) [cert1999999999953798659]

theorem cert3389 : Nat.Prime 3389 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11] }])

theorem cert788993 : Nat.Prime 788993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 67] }])

theorem cert1577987 : Nat.Prime 1577987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 788993] }]) [cert788993]

theorem cert17987 : Nat.Prime 17987 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 23] }])

theorem cert93496427 : Nat.Prime 93496427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 113, 17987] }]) [cert17987]

theorem cert3999999999907597289 : Nat.Prime 3999999999907597289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3389, 1577987, 93496427] }]) [cert3389, cert1577987, cert93496427]

theorem cert5839 : Nat.Prime 5839 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 139] }])

theorem cert150847 : Nat.Prime 150847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 811] }])

theorem cert603389 : Nat.Prime 603389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 150847] }]) [cert150847]

theorem cert6704858569 : Nat.Prime 6704858569 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 463, 603389] }]) [cert603389]

theorem cert3999999999907597253 : Nat.Prime 3999999999907597253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41, 89, 5839, 6704858569] }]) [cert5839, cert6704858569]

theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])

theorem cert7879 : Nat.Prime 7879 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 101] }])

theorem cert2340614531 : Nat.Prime 2340614531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 61, 487, 7879] }]) [cert7879]

theorem cert379179554023 : Nat.Prime 379179554023 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2340614531] }]) [cert2340614531]

theorem cert3999999999907597117 : Nat.Prime 3999999999907597117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 797, 1103, 379179554023] }]) [cert1103, cert379179554023]

theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])

theorem cert13553 : Nat.Prime 13553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11] }])

theorem cert67211 : Nat.Prime 67211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 13, 47] }])

theorem cert403267 : Nat.Prime 403267 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67211] }]) [cert67211]

theorem cert6230475151 : Nat.Prime 6230475151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 103, 403267] }]) [cert403267]

theorem cert3999999999907597111 : Nat.Prime 3999999999907597111 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 1579, 13553, 6230475151] }]) [cert1579, cert13553, cert6230475151]

theorem cert3191 : Nat.Prime 3191 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 29] }])

theorem cert6262631 : Nat.Prime 6262631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 17, 197] }])

theorem cert6619 : Nat.Prime 6619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1103] }]) [cert1103]

theorem cert198571 : Nat.Prime 198571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 6619] }]) [cert6619]

theorem cert50039893 : Nat.Prime 50039893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 198571] }]) [cert198571]

theorem cert3999999999907597013 : Nat.Prime 3999999999907597013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3191, 6262631, 50039893] }]) [cert3191, cert6262631, cert50039893]

theorem cert14324441 : Nat.Prime 14324441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 163] }])

theorem cert28648883 : Nat.Prime 28648883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 14324441] }]) [cert14324441]

theorem cert44201 : Nat.Prime 44201 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13, 17] }])

theorem cert1591237 : Nat.Prime 1591237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 44201] }]) [cert44201]

theorem cert2908781237 : Nat.Prime 2908781237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 457, 1591237] }]) [cert1591237]

theorem cert3999999999907597009 : Nat.Prime 3999999999907597009 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 28648883, 2908781237] }]) [cert28648883, cert2908781237]

theorem cert1153 : Nat.Prime 1153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])

theorem cert87583 : Nat.Prime 87583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 1327] }]) [cert1327]

theorem cert1211798389 : Nat.Prime 1211798389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1153, 87583] }]) [cert1153, cert87583]

theorem cert508955323381 : Nat.Prime 508955323381 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 1211798389] }]) [cert1211798389]

theorem cert3999999999907596917 : Nat.Prime 3999999999907596917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 17, 19, 79, 508955323381] }]) [cert508955323381]

theorem cert8093 : Nat.Prime 8093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert43283 : Nat.Prime 43283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 19, 67] }])

theorem cert119964634423 : Nat.Prime 119964634423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 571, 809, 43283] }]) [cert43283]

theorem cert19417475727706781 : Nat.Prime 19417475727706781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 8093, 119964634423] }]) [cert8093, cert119964634423]

theorem cert3999999999907596887 : Nat.Prime 3999999999907596887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 103, 19417475727706781] }]) [cert19417475727706781]

theorem cert148339 : Nat.Prime 148339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 67] }])

theorem cert4180723 : Nat.Prime 4180723 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 13, 19, 31] }])

theorem cert2247105166717 : Nat.Prime 2247105166717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 953, 4180723] }]) [cert4180723]

theorem cert3999999999907596757 : Nat.Prime 3999999999907596757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 148339, 2247105166717] }]) [cert148339, cert2247105166717]

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert2143 : Nat.Prime 2143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17] }])

theorem cert90007 : Nat.Prime 90007 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 2143] }]) [cert2143]

theorem cert73805741 : Nat.Prime 73805741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 90007] }]) [cert90007]

theorem cert132961042411501 : Nat.Prime 132961042411501 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 1201, 73805741] }]) [cert1201, cert73805741]

theorem cert6116207950929047 : Nat.Prime 6116207950929047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 132961042411501] }]) [cert132961042411501]

theorem cert3999999999907596739 : Nat.Prime 3999999999907596739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 109, 6116207950929047] }]) [cert6116207950929047]

theorem cert3271 : Nat.Prime 3271 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 109] }])

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert2063 : Nat.Prime 2063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1031] }]) [cert1031]

theorem cert114883 : Nat.Prime 114883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 467] }])

theorem cert13587418050571 : Nat.Prime 13587418050571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 13, 2063, 114883] }]) [cert2063, cert114883]

theorem cert3999999999907596691 : Nat.Prime 3999999999907596691 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 3271, 13587418050571] }]) [cert3271, cert13587418050571]

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert36335311 : Nat.Prime 36335311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 103, 1069] }]) [cert1069]

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert10313 : Nat.Prime 10313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1289] }]) [cert1289]

theorem cert330017 : Nat.Prime 330017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 10313] }]) [cert10313]

theorem cert487105093 : Nat.Prime 487105093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 330017] }]) [cert330017]

theorem cert3999999999907596599 : Nat.Prime 3999999999907596599 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 113, 36335311, 487105093] }]) [cert36335311, cert487105093]

theorem cert6257 : Nat.Prime 6257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 23] }])

theorem cert6132479 : Nat.Prime 6132479 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 11, 17, 19, 863] }])

theorem cert750333335567 : Nat.Prime 750333335567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 131, 467, 6132479] }]) [cert6132479]

theorem cert3999999999907596589 : Nat.Prime 3999999999907596589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71, 6257, 750333335567] }]) [cert6257, cert750333335567]

theorem cert12037 : Nat.Prime 12037 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 59] }])

theorem cert8016643 : Nat.Prime 8016643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 12037] }]) [cert12037]

theorem cert4861 : Nat.Prime 4861 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert48611 : Nat.Prime 48611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 4861] }]) [cert4861]

theorem cert369054713 : Nat.Prime 369054713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 73, 48611] }]) [cert48611]

end Rolled06Anchors
