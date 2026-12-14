import Mathlib.Tactic.Primality
namespace Rolled07Anchors
theorem cert2347 : Nat.Prime 2347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert12011 : Nat.Prime 12011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1201] }]) [cert1201]

theorem cert24023 : Nat.Prime 24023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 12011] }]) [cert12011]

theorem cert38389963 : Nat.Prime 38389963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 677, 727] }])

theorem cert999999999978996787 : Nat.Prime 999999999978996787 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 2347, 24023, 38389963] }]) [cert2347, cert24023, cert38389963]

theorem cert3999999999915987149 : Nat.Prime 3999999999915987149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999978996787] }]) [cert999999999978996787]

theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert16831 : Nat.Prime 16831 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 17] }])

theorem cert74389485491 : Nat.Prime 74389485491 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 199, 2221, 16831] }]) [cert2221, cert16831]

theorem cert617283950604319 : Nat.Prime 617283950604319 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 461, 74389485491] }]) [cert74389485491]

theorem cert3999999999915987121 : Nat.Prime 3999999999915987121 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 617283950604319] }]) [cert617283950604319]

theorem cert1001197 : Nat.Prime 1001197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29, 137] }])

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert7678681 : Nat.Prime 7678681 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 61, 1049] }]) [cert1049]

theorem cert3999999999915987101 : Nat.Prime 3999999999915987101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 43, 1001197, 7678681] }]) [cert1001197, cert7678681]

theorem cert1597 : Nat.Prime 1597 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 19] }])

theorem cert931827461 : Nat.Prime 931827461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 61, 179, 251] }])

theorem cert973236009711919 : Nat.Prime 973236009711919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 109, 1597, 931827461] }]) [cert1597, cert931827461]

theorem cert3999999999915987091 : Nat.Prime 3999999999915987091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 137, 973236009711919] }]) [cert973236009711919]

theorem cert140897 : Nat.Prime 140897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 37] }])

theorem cert5113 : Nat.Prime 5113 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 71] }])

theorem cert54146671 : Nat.Prime 54146671 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 353, 5113] }]) [cert5113]

theorem cert2120890774080587 : Nat.Prime 2120890774080587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 140897, 54146671] }]) [cert140897, cert54146671]

theorem cert3999999999915987083 : Nat.Prime 3999999999915987083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 41, 2120890774080587] }]) [cert2120890774080587]

theorem cert26357 : Nat.Prime 26357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 599] }])

theorem cert333793 : Nat.Prime 333793 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 61] }])

theorem cert3337931 : Nat.Prime 3337931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 333793] }]) [cert333793]

theorem cert6675863 : Nat.Prime 6675863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3337931] }]) [cert3337931]

theorem cert75881170086049 : Nat.Prime 75881170086049 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 61, 647, 6675863] }]) [cert6675863]

theorem cert3999999999915986987 : Nat.Prime 3999999999915986987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 26357, 75881170086049] }]) [cert26357, cert75881170086049]

theorem cert4073 : Nat.Prime 4073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 509] }])

theorem cert8147 : Nat.Prime 8147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4073] }]) [cert4073]

theorem cert15121 : Nat.Prime 15121 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7] }])

theorem cert453631 : Nat.Prime 453631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 15121] }]) [cert15121]

theorem cert65437 : Nat.Prime 65437 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 19, 41] }])

theorem cert654371 : Nat.Prime 654371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 65437] }]) [cert65437]

theorem cert3999999999915986939 : Nat.Prime 3999999999915986939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 827, 8147, 453631, 654371] }]) [cert8147, cert453631, cert654371]

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert64441387 : Nat.Prime 64441387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 971, 1229] }]) [cert1229]

theorem cert15259720441601 : Nat.Prime 15259720441601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37, 64441387] }]) [cert64441387]

theorem cert999999999978996733 : Nat.Prime 999999999978996733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 127, 15259720441601] }]) [cert15259720441601]

theorem cert3999999999915986933 : Nat.Prime 3999999999915986933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999978996733] }]) [cert999999999978996733]

theorem cert3511 : Nat.Prime 3511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert35111 : Nat.Prime 35111 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 3511] }]) [cert3511]

theorem cert70223 : Nat.Prime 70223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 35111] }]) [cert35111]

theorem cert983123 : Nat.Prime 983123 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 70223] }]) [cert70223]

theorem cert5273 : Nat.Prime 5273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 659] }])

theorem cert4144579 : Nat.Prime 4144579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 131, 5273] }]) [cert5273]

theorem cert2713704206184523 : Nat.Prime 2713704206184523 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 983123, 4144579] }]) [cert983123, cert4144579]

theorem cert3999999999915986903 : Nat.Prime 3999999999915986903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 67, 2713704206184523] }]) [cert2713704206184523]

theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])

theorem cert6269 : Nat.Prime 6269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1567] }]) [cert1567]

theorem cert12539 : Nat.Prime 12539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6269] }]) [cert6269]

theorem cert551717 : Nat.Prime 551717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 12539] }]) [cert12539]

theorem cert7724039 : Nat.Prime 7724039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 551717] }]) [cert551717]

theorem cert14593 : Nat.Prime 14593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19] }])

theorem cert58367 : Nat.Prime 58367 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 11, 379] }])

theorem cert32366485979 : Nat.Prime 32366485979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 14593, 58367] }]) [cert14593, cert58367]

theorem cert3999999999915986897 : Nat.Prime 3999999999915986897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7724039, 32366485979] }]) [cert7724039, cert32366485979]

theorem cert762037 : Nat.Prime 762037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23, 251] }])

theorem cert65647 : Nat.Prime 65647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 521] }])

theorem cert218712039787 : Nat.Prime 218712039787 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 103, 599, 65647] }]) [cert65647]

theorem cert666666666652664477 : Nat.Prime 666666666652664477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 762037, 218712039787] }]) [cert762037, cert218712039787]

theorem cert3999999999915986863 : Nat.Prime 3999999999915986863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666652664477] }]) [cert666666666652664477]

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert8423 : Nat.Prime 8423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4211] }]) [cert4211]

theorem cert2631578947313149 : Nat.Prime 2631578947313149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 83, 239, 251, 8423] }]) [cert8423]

theorem cert10526315789252597 : Nat.Prime 10526315789252597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2631578947313149] }]) [cert2631578947313149]

theorem cert3999999999915986861 : Nat.Prime 3999999999915986861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 10526315789252597] }]) [cert10526315789252597]

theorem cert136943 : Nat.Prime 136943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 23, 229] }])

theorem cert3090924131 : Nat.Prime 3090924131 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 31, 37, 137, 281] }])

theorem cert3999999999915986851 : Nat.Prime 3999999999915986851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 136943, 3090924131] }]) [cert136943, cert3090924131]

theorem cert66571 : Nat.Prime 66571 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 317] }])

theorem cert39451 : Nat.Prime 39451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 263] }])

theorem cert3945101 : Nat.Prime 3945101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 39451] }]) [cert39451]

theorem cert1106194690242253 : Nat.Prime 1106194690242253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 66571, 3945101] }]) [cert66571, cert3945101]

theorem cert3999999999915986849 : Nat.Prime 3999999999915986849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113, 1106194690242253] }]) [cert1106194690242253]

theorem cert2341 : Nat.Prime 2341 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert11393 : Nat.Prime 11393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89] }])

theorem cert22787 : Nat.Prime 22787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11393] }]) [cert11393]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert1373 : Nat.Prime 1373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7] }])

theorem cert2067739 : Nat.Prime 2067739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 251, 1373] }]) [cert1373]

theorem cert6248707259 : Nat.Prime 6248707259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1511, 2067739] }]) [cert1511, cert2067739]

theorem cert12497414519 : Nat.Prime 12497414519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 6248707259] }]) [cert6248707259]

theorem cert3999999999915986839 : Nat.Prime 3999999999915986839 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2341, 22787, 12497414519] }]) [cert2341, cert22787, cert12497414519]

theorem cert1112953 : Nat.Prime 1112953 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 79, 587] }])

theorem cert293819593 : Nat.Prime 293819593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 1112953] }]) [cert1112953]

theorem cert366099212879 : Nat.Prime 366099212879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 89, 293819593] }]) [cert293819593]

theorem cert183049606439501 : Nat.Prime 183049606439501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 366099212879] }]) [cert366099212879]

theorem cert366099212879003 : Nat.Prime 366099212879003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 183049606439501] }]) [cert183049606439501]

theorem cert3999999999915986779 : Nat.Prime 3999999999915986779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 607, 366099212879003] }]) [cert366099212879003]

theorem cert1721 : Nat.Prime 1721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43] }])

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert887311446299021 : Nat.Prime 887311446299021 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 23, 727, 811, 1721, 1901] }]) [cert1721, cert1901]

theorem cert3999999999915986669 : Nat.Prime 3999999999915986669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 887311446299021] }]) [cert887311446299021]

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert116731 : Nat.Prime 116731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1297] }]) [cert1297]

theorem cert22709 : Nat.Prime 22709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 811] }])

theorem cert1070838080693 : Nat.Prime 1070838080693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 167, 967, 22709] }]) [cert22709]

theorem cert3999999999915986657 : Nat.Prime 3999999999915986657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 116731, 1070838080693] }]) [cert116731, cert1070838080693]

theorem cert34607 : Nat.Prime 34607 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 13] }])

theorem cert622927 : Nat.Prime 622927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 34607] }]) [cert34607]

theorem cert2003 : Nat.Prime 2003 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13] }])

theorem cert4007 : Nat.Prime 4007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2003] }]) [cert2003]

theorem cert22993 : Nat.Prime 22993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 479] }])

theorem cert737063609 : Nat.Prime 737063609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4007, 22993] }]) [cert4007, cert22993]

theorem cert111111111108777407 : Nat.Prime 111111111108777407 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 622927, 737063609] }]) [cert622927, cert737063609]

theorem cert3999999999915986653 : Nat.Prime 3999999999915986653 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 111111111108777407] }]) [cert111111111108777407]

theorem cert1352749 : Nat.Prime 1352749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 139, 811] }])

theorem cert165173 : Nat.Prime 165173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 347] }])

theorem cert1982077 : Nat.Prime 1982077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 165173] }]) [cert165173]

theorem cert1760084377 : Nat.Prime 1760084377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 1982077] }]) [cert1982077]

theorem cert3999999999915986641 : Nat.Prime 3999999999915986641 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 7, 1352749, 1760084377] }]) [cert1352749, cert1760084377]

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert38993 : Nat.Prime 38993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2437] }]) [cert2437]

theorem cert1619 : Nat.Prime 1619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 809] }])

theorem cert7549 : Nat.Prime 7549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 37] }])

theorem cert1117253 : Nat.Prime 1117253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 7549] }]) [cert7549]

theorem cert8548542900683 : Nat.Prime 8548542900683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 139, 1619, 1117253] }]) [cert1619, cert1117253]

theorem cert3999999999915986629 : Nat.Prime 3999999999915986629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 38993, 8548542900683] }]) [cert38993, cert8548542900683]

theorem cert2281 : Nat.Prime 2281 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19] }])

theorem cert6934241 : Nat.Prime 6934241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 2281] }]) [cert2281]

theorem cert4572369172991 : Nat.Prime 4572369172991 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 233, 283, 6934241] }]) [cert6934241]

theorem cert3999999999915986621 : Nat.Prime 3999999999915986621 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 31, 83, 4572369172991] }]) [cert4572369172991]

theorem cert2683 : Nat.Prime 2683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 149] }])

theorem cert10733 : Nat.Prime 10733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2683] }]) [cert2683]

theorem cert21467 : Nat.Prime 21467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10733] }]) [cert10733]

theorem cert1753 : Nat.Prime 1753 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 73] }])

theorem cert7013 : Nat.Prime 7013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1753] }]) [cert1753]

theorem cert19229647 : Nat.Prime 19229647 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 457, 7013] }]) [cert7013]

theorem cert672043010738573 : Nat.Prime 672043010738573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 37, 21467, 19229647] }]) [cert21467, cert19229647]

theorem cert41666666665791527 : Nat.Prime 41666666665791527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 672043010738573] }]) [cert672043010738573]

theorem cert3999999999915986593 : Nat.Prime 3999999999915986593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41666666665791527] }]) [cert41666666665791527]

theorem cert4261 : Nat.Prime 4261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert90073 : Nat.Prime 90073 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 139] }])

theorem cert360293 : Nat.Prime 360293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 90073] }]) [cert90073]

theorem cert26661683 : Nat.Prime 26661683 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 360293] }]) [cert360293]

theorem cert159970099 : Nat.Prime 159970099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 26661683] }]) [cert26661683]

theorem cert8179591102069 : Nat.Prime 8179591102069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4261, 159970099] }]) [cert4261, cert159970099]

theorem cert3999999999915986519 : Nat.Prime 3999999999915986519 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 17, 19, 757, 8179591102069] }]) [cert8179591102069]

theorem cert3999999999915986497 : Nat.Prime 3999999999915986497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 672043010738573] }]) [cert672043010738573]

theorem cert2357 : Nat.Prime 2357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 31] }])

theorem cert1456627 : Nat.Prime 1456627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103, 2357] }]) [cert2357]

theorem cert4759 : Nat.Prime 4759 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 61] }])

theorem cert15952169 : Nat.Prime 15952169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 419, 4759] }]) [cert4759]

theorem cert127617353 : Nat.Prime 127617353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 15952169] }]) [cert15952169]

theorem cert3999999999915986459 : Nat.Prime 3999999999915986459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 53, 1456627, 127617353] }]) [cert1456627, cert127617353]

theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])

theorem cert3467 : Nat.Prime 3467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1733] }]) [cert1733]

theorem cert2593 : Nat.Prime 2593 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3] }])

theorem cert422613632873 : Nat.Prime 422613632873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97, 139, 1511, 2593] }]) [cert1511, cert2593]

theorem cert3999999999915986431 : Nat.Prime 3999999999915986431 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 7, 13, 3467, 422613632873] }]) [cert3467, cert422613632873]

theorem cert2337613 : Nat.Prime 2337613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 2347] }]) [cert2347]

theorem cert179067060610439 : Nat.Prime 179067060610439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 11, 13, 83, 461, 2337613] }]) [cert2337613]

theorem cert3999999999915986383 : Nat.Prime 3999999999915986383 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 73, 179067060610439] }]) [cert179067060610439]

theorem cert3559 : Nat.Prime 3559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 593] }])

theorem cert2017 : Nat.Prime 2017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7] }])

theorem cert8069 : Nat.Prime 8069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2017] }]) [cert2017]

theorem cert580969 : Nat.Prime 580969 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 8069] }]) [cert8069]

theorem cert469422953 : Nat.Prime 469422953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101, 580969] }]) [cert580969]

theorem cert290697674412499 : Nat.Prime 290697674412499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 3559, 469422953] }]) [cert3559, cert469422953]

theorem cert124999999997374571 : Nat.Prime 124999999997374571 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 43, 290697674412499] }]) [cert290697674412499]

theorem cert3999999999915986273 : Nat.Prime 3999999999915986273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 124999999997374571] }]) [cert124999999997374571]

theorem cert1205411 : Nat.Prime 1205411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 149, 809] }])

theorem cert42283 : Nat.Prime 42283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29] }])

theorem cert8118337 : Nat.Prime 8118337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 42283] }]) [cert42283]

theorem cert3999999999915986251 : Nat.Prime 3999999999915986251 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 109, 1205411, 8118337] }]) [cert1205411, cert8118337]

theorem cert1151 : Nat.Prime 1151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 23] }])

theorem cert3299 : Nat.Prime 3299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 97] }])

theorem cert8190697 : Nat.Prime 8190697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 101, 109] }])

theorem cert54042218807 : Nat.Prime 54042218807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3299, 8190697] }]) [cert3299, cert8190697]

theorem cert3999999999915986243 : Nat.Prime 3999999999915986243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 37, 79, 1151, 54042218807] }]) [cert1151, cert54042218807]

theorem cert4909 : Nat.Prime 4909 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 409] }])

theorem cert7333 : Nat.Prime 7333 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 47] }])

theorem cert29333 : Nat.Prime 29333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7333] }]) [cert7333]

theorem cert3413 : Nat.Prime 3413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 853] }])

theorem cert68261 : Nat.Prime 68261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3413] }]) [cert3413]

theorem cert136523 : Nat.Prime 136523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 68261] }]) [cert68261]

theorem cert2514907111853 : Nat.Prime 2514907111853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 157, 29333, 136523] }]) [cert29333, cert136523]

theorem cert74074074072518263 : Nat.Prime 74074074072518263 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 4909, 2514907111853] }]) [cert4909, cert2514907111853]

theorem cert3999999999915986203 : Nat.Prime 3999999999915986203 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 74074074072518263] }]) [cert74074074072518263]

theorem cert7907 : Nat.Prime 7907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 67] }])

theorem cert34649 : Nat.Prime 34649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 61, 71] }])

theorem cert116074151 : Nat.Prime 116074151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 67, 34649] }]) [cert34649]

theorem cert101216659673 : Nat.Prime 101216659673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 109, 116074151] }]) [cert116074151]

theorem cert3999999999915986179 : Nat.Prime 3999999999915986179 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 17, 7907, 101216659673] }]) [cert7907, cert101216659673]

theorem cert326309 : Nat.Prime 326309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 97] }])

theorem cert82229869 : Nat.Prime 82229869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 326309] }]) [cert326309]

theorem cert7729607687 : Nat.Prime 7729607687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 47, 82229869] }]) [cert82229869]

theorem cert18690191387167 : Nat.Prime 18690191387167 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 31, 7729607687] }]) [cert7729607687]

theorem cert74760765548669 : Nat.Prime 74760765548669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18690191387167] }]) [cert18690191387167]

theorem cert3999999999915986177 : Nat.Prime 3999999999915986177 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 19, 74760765548669] }]) [cert74760765548669]

theorem cert4003 : Nat.Prime 4003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 29] }])

theorem cert24019 : Nat.Prime 24019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4003] }]) [cert4003]

theorem cert7351 : Nat.Prime 7351 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7] }])

theorem cert366079801 : Nat.Prime 366079801 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 83, 7351] }]) [cert7351]

theorem cert3999999999915986167 : Nat.Prime 3999999999915986167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 127, 199, 24019, 366079801] }]) [cert24019, cert366079801]

theorem cert1867 : Nat.Prime 1867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert18671 : Nat.Prime 18671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 1867] }]) [cert1867]

theorem cert13297 : Nat.Prime 13297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 277] }])

theorem cert25929151 : Nat.Prime 25929151 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 13, 13297] }]) [cert13297]

theorem cert259291511 : Nat.Prime 259291511 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 25929151] }]) [cert25929151]

theorem cert4667247199 : Nat.Prime 4667247199 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 259291511] }]) [cert259291511]

theorem cert3999999999915986159 : Nat.Prime 3999999999915986159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 59, 389, 18671, 4667247199] }]) [cert18671, cert4667247199]

theorem cert5987 : Nat.Prime 5987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 73] }])

theorem cert10427 : Nat.Prime 10427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 401] }])

theorem cert11621 : Nat.Prime 11621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 83] }])

theorem cert152676930421 : Nat.Prime 152676930421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 10427, 11621] }]) [cert10427, cert11621]

theorem cert3999999999915986153 : Nat.Prime 3999999999915986153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 547, 5987, 152676930421] }]) [cert5987, cert152676930421]

theorem cert8431 : Nat.Prime 8431 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 281] }])

theorem cert21569 : Nat.Prime 21569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 337] }])

theorem cert11259019 : Nat.Prime 11259019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 21569] }]) [cert21569]

theorem cert2758369582849 : Nat.Prime 2758369582849 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 11, 29, 11259019] }]) [cert11259019]

theorem cert3999999999915986069 : Nat.Prime 3999999999915986069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 8431, 2758369582849] }]) [cert8431, cert2758369582849]

theorem cert3739 : Nat.Prime 3739 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 89] }])

theorem cert55849368221 : Nat.Prime 55849368221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 67, 71, 157, 3739] }]) [cert3739]

theorem cert3999999999915986063 : Nat.Prime 3999999999915986063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 31, 163, 373, 55849368221] }]) [cert55849368221]

theorem cert2467 : Nat.Prime 2467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137] }])

theorem cert2050717 : Nat.Prime 2050717 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 73, 2341] }]) [cert2341]

theorem cert5405405405291873 : Nat.Prime 5405405405291873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 173, 193, 2467, 2050717] }]) [cert2467, cert2050717]

theorem cert3999999999915986021 : Nat.Prime 3999999999915986021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37, 5405405405291873] }]) [cert5405405405291873]

theorem cert518611 : Nat.Prime 518611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 59, 293] }])

theorem cert2287 : Nat.Prime 2287 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 127] }])

theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert1756511 : Nat.Prime 1756511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 23, 1091] }]) [cert1091]

theorem cert96411375769 : Nat.Prime 96411375769 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 2287, 1756511] }]) [cert2287, cert1756511]

theorem cert3856455030761 : Nat.Prime 3856455030761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 96411375769] }]) [cert96411375769]

theorem cert3999999999915985943 : Nat.Prime 3999999999915985943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 518611, 3856455030761] }]) [cert518611, cert3856455030761]

theorem cert119429 : Nat.Prime 119429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 409] }])

theorem cert955433 : Nat.Prime 955433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 119429] }]) [cert119429]

theorem cert996967 : Nat.Prime 996967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 97, 571] }])

theorem cert1511401973 : Nat.Prime 1511401973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 379, 996967] }]) [cert996967]

theorem cert3999999999915985931 : Nat.Prime 3999999999915985931 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 277, 955433, 1511401973] }]) [cert955433, cert1511401973]

theorem cert6161179 : Nat.Prime 6161179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 449, 2287] }]) [cert2287]

theorem cert24644717 : Nat.Prime 24644717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6161179] }]) [cert6161179]

theorem cert40063 : Nat.Prime 40063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 607] }])

theorem cert84401 : Nat.Prime 84401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 211] }])

theorem cert168803 : Nat.Prime 168803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 84401] }]) [cert84401]

theorem cert337607 : Nat.Prime 337607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 168803] }]) [cert168803]

theorem cert27051098483 : Nat.Prime 27051098483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 40063, 337607] }]) [cert40063, cert337607]

theorem cert3999999999915985867 : Nat.Prime 3999999999915985867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 24644717, 27051098483] }]) [cert24644717, cert27051098483]

theorem cert3229 : Nat.Prime 3229 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 269] }])

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert1122077549 : Nat.Prime 1122077549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 269, 883, 1181] }]) [cert1181]

theorem cert2173913043432601 : Nat.Prime 2173913043432601 := by
  primality (cert := .witnesses [.lucas { root := 37, primeFactors := [2, 3, 5, 3229, 1122077549] }]) [cert3229, cert1122077549]

theorem cert3999999999915985841 : Nat.Prime 3999999999915985841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 23, 2173913043432601] }]) [cert2173913043432601]

theorem cert32957 : Nat.Prime 32957 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 7, 11, 107] }])

theorem cert1747 : Nat.Prime 1747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97] }])

theorem cert59399 : Nat.Prime 59399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 17, 1747] }]) [cert1747]

theorem cert118799 : Nat.Prime 118799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 59399] }]) [cert59399]

theorem cert1489 : Nat.Prime 1489 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31] }])

theorem cert14891 : Nat.Prime 14891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1489] }]) [cert1489]

theorem cert476513 : Nat.Prime 476513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 14891] }]) [cert14891]

theorem cert3999999999915985697 : Nat.Prime 3999999999915985697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 67, 32957, 118799, 476513] }]) [cert32957, cert118799, cert476513]

end Rolled07Anchors
