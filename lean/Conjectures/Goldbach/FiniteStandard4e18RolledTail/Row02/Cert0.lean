import Mathlib.Tactic.Primality
namespace Rolled02Anchors
theorem cert6414803 : Nat.Prime 6414803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 73, 829] }])

theorem cert5701 : Nat.Prime 5701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert851854823 : Nat.Prime 851854823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13, 821, 5701] }]) [cert5701]

theorem cert3999999999874044109 : Nat.Prime 3999999999874044109 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 61, 6414803, 851854823] }]) [cert6414803, cert851854823]

theorem cert56827 : Nat.Prime 56827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 41] }])

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert10354453 : Nat.Prime 10354453 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 821, 1051] }]) [cert1051]

theorem cert62126719 : Nat.Prime 62126719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 10354453] }]) [cert10354453]

theorem cert3999999999874044097 : Nat.Prime 3999999999874044097 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 281, 56827, 62126719] }]) [cert56827, cert62126719]

theorem cert1489 : Nat.Prime 1489 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31] }])

theorem cert845753 : Nat.Prime 845753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71, 1489] }]) [cert1489]

theorem cert6521 : Nat.Prime 6521 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 163] }])

theorem cert3260501 : Nat.Prime 3260501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 6521] }]) [cert6521]

theorem cert215193067 : Nat.Prime 215193067 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 3260501] }]) [cert3260501]

theorem cert3999999999874044079 : Nat.Prime 3999999999874044079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 37, 845753, 215193067] }]) [cert845753, cert215193067]

theorem cert1609 : Nat.Prime 1609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67] }])

theorem cert5147 : Nat.Prime 5147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 83] }])

theorem cert24517 : Nat.Prime 24517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 227] }])

theorem cert686083729 : Nat.Prime 686083729 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 53, 24517] }]) [cert24517]

theorem cert3999999999874043969 : Nat.Prime 3999999999874043969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1609, 5147, 686083729] }]) [cert1609, cert5147, cert686083729]

theorem cert198031 : Nat.Prime 198031 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 23, 41] }])

theorem cert407547799 : Nat.Prime 407547799 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 198031] }]) [cert198031]

theorem cert533413 : Nat.Prime 533413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 449] }])

theorem cert21336521 : Nat.Prime 21336521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 533413] }]) [cert533413]

theorem cert4907399831 : Nat.Prime 4907399831 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 23, 21336521] }]) [cert21336521]

theorem cert3999999999874043939 : Nat.Prime 3999999999874043939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 407547799, 4907399831] }]) [cert407547799, cert4907399831]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert2099 : Nat.Prime 2099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1049] }]) [cert1049]

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert2063 : Nat.Prime 2063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1031] }]) [cert1031]

theorem cert4127 : Nat.Prime 4127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2063] }]) [cert2063]

theorem cert7606691 : Nat.Prime 7606691 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 13, 643] }])

theorem cert3999999999874043873 : Nat.Prime 3999999999874043873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 271, 2099, 4127, 7606691] }]) [cert2099, cert4127, cert7606691]

theorem cert3823 : Nat.Prime 3823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13] }])

theorem cert3800063 : Nat.Prime 3800063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 71, 3823] }]) [cert3823]

theorem cert1187 : Nat.Prime 1187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 593] }])

theorem cert3289419149 : Nat.Prime 3289419149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 83, 491, 1187] }]) [cert1187]

theorem cert199999999993702193 : Nat.Prime 199999999993702193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3800063, 3289419149] }]) [cert3800063, cert3289419149]

theorem cert3999999999874043861 : Nat.Prime 3999999999874043861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199999999993702193] }]) [cert199999999993702193]

theorem cert4937 : Nat.Prime 4937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 617] }])

theorem cert217229 : Nat.Prime 217229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 4937] }]) [cert4937]

theorem cert3313 : Nat.Prime 3313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23] }])

theorem cert616219 : Nat.Prime 616219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 3313] }]) [cert3313]

theorem cert9433962263853877 : Nat.Prime 9433962263853877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 839, 217229, 616219] }]) [cert217229, cert616219]

theorem cert3999999999874043849 : Nat.Prime 3999999999874043849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53, 9433962263853877] }]) [cert9433962263853877]

theorem cert1848569 : Nat.Prime 1848569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 269, 859] }])

theorem cert9521 : Nat.Prime 9521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 17] }])

theorem cert604441 : Nat.Prime 604441 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23, 73] }])

theorem cert11509765523 : Nat.Prime 11509765523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9521, 604441] }]) [cert9521, cert604441]

theorem cert23019531047 : Nat.Prime 23019531047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11509765523] }]) [cert11509765523]

theorem cert3999999999874043843 : Nat.Prime 3999999999874043843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 1848569, 23019531047] }]) [cert1848569, cert23019531047]

theorem cert1777 : Nat.Prime 1777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37] }])

theorem cert7109 : Nat.Prime 7109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1777] }]) [cert1777]

theorem cert24120001 : Nat.Prime 24120001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 67] }])

theorem cert17318160719 : Nat.Prime 17318160719 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 359, 24120001] }]) [cert24120001]

theorem cert3999999999874043791 : Nat.Prime 3999999999874043791 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 19, 7109, 17318160719] }]) [cert7109, cert17318160719]

theorem cert10267 : Nat.Prime 10267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 59] }])

theorem cert1721 : Nat.Prime 1721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43] }])

theorem cert42841 : Nat.Prime 42841 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 7, 17] }])

theorem cert5898348881 : Nat.Prime 5898348881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1721, 42841] }]) [cert1721, cert42841]

theorem cert11796697763 : Nat.Prime 11796697763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5898348881] }]) [cert5898348881]

theorem cert3999999999874043747 : Nat.Prime 3999999999874043747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 337, 10267, 11796697763] }]) [cert10267, cert11796697763]

theorem cert107441 : Nat.Prime 107441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 79] }])

theorem cert214883 : Nat.Prime 214883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107441] }]) [cert107441]

theorem cert12918319 : Nat.Prime 12918319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 23, 43, 311] }])

theorem cert155019829 : Nat.Prime 155019829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 12918319] }]) [cert12918319]

theorem cert1265822784770267 : Nat.Prime 1265822784770267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 214883, 155019829] }]) [cert214883, cert155019829]

theorem cert199999999993702187 : Nat.Prime 199999999993702187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 1265822784770267] }]) [cert1265822784770267]

theorem cert3999999999874043741 : Nat.Prime 3999999999874043741 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 199999999993702187] }]) [cert199999999993702187]

theorem cert1697 : Nat.Prime 1697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53] }])

theorem cert62921 : Nat.Prime 62921 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 11, 13] }])

theorem cert392850127663921 : Nat.Prime 392850127663921 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 83, 191, 547, 62921] }]) [cert62921]

theorem cert3999999999874043623 : Nat.Prime 3999999999874043623 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1697, 392850127663921] }]) [cert1697, cert392850127663921]

theorem cert1429 : Nat.Prime 1429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17] }])

theorem cert329704597 : Nat.Prime 329704597 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 17, 29, 1429] }]) [cert1429]

theorem cert4001 : Nat.Prime 4001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert866576591 : Nat.Prime 866576591 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 179, 4001] }]) [cert4001]

theorem cert3999999999874043579 : Nat.Prime 3999999999874043579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 329704597, 866576591] }]) [cert329704597, cert866576591]

theorem cert16493 : Nat.Prime 16493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 31] }])

theorem cert32987 : Nat.Prime 32987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 16493] }]) [cert16493]

theorem cert5431141 : Nat.Prime 5431141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 13, 211] }])

theorem cert127918132391239 : Nat.Prime 127918132391239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 17, 32987, 5431141] }]) [cert32987, cert5431141]

theorem cert3999999999874043531 : Nat.Prime 3999999999874043531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53, 59, 127918132391239] }]) [cert127918132391239]

theorem cert11677 : Nat.Prime 11677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 139] }])

theorem cert157411 : Nat.Prime 157411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 53] }])

theorem cert694444444422577 : Nat.Prime 694444444422577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 463, 11677, 157411] }]) [cert11677, cert157411]

theorem cert3999999999874043521 : Nat.Prime 3999999999874043521 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 694444444422577] }]) [cert694444444422577]

theorem cert129919 : Nat.Prime 129919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59, 367] }])

theorem cert63298549 : Nat.Prime 63298549 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 293, 353] }])

theorem cert632985491 : Nat.Prime 632985491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 63298549] }]) [cert63298549]

theorem cert1265970983 : Nat.Prime 1265970983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 632985491] }]) [cert632985491]

theorem cert2531941967 : Nat.Prime 2531941967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1265970983] }]) [cert1265970983]

theorem cert15394207159361 : Nat.Prime 15394207159361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 2531941967] }]) [cert2531941967]

theorem cert3999999999874043519 : Nat.Prime 3999999999874043519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 129919, 15394207159361] }]) [cert129919, cert15394207159361]

theorem cert5441 : Nat.Prime 5441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert32647 : Nat.Prime 32647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5441] }]) [cert5441]

theorem cert12517 : Nat.Prime 12517 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 149] }])

theorem cert200273 : Nat.Prime 200273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 12517] }]) [cert12517]

theorem cert2403277 : Nat.Prime 2403277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 200273] }]) [cert200273]

theorem cert3999999999874043509 : Nat.Prime 3999999999874043509 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 41, 113, 131, 32647, 2403277] }]) [cert32647, cert2403277]

theorem cert7873 : Nat.Prime 7873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41] }])

theorem cert22777 : Nat.Prime 22777 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 73] }])

theorem cert48112267087 : Nat.Prime 48112267087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17, 59, 22777] }]) [cert22777]

theorem cert4545454545311413 : Nat.Prime 4545454545311413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7873, 48112267087] }]) [cert7873, cert48112267087]

theorem cert3999999999874043441 : Nat.Prime 3999999999874043441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 4545454545311413] }]) [cert4545454545311413]

theorem cert971563 : Nat.Prime 971563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 193, 839] }])

theorem cert7349 : Nat.Prime 7349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 167] }])

theorem cert20149 : Nat.Prime 20149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 73] }])

theorem cert98025650663 : Nat.Prime 98025650663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 331, 7349, 20149] }]) [cert7349, cert20149]

theorem cert3999999999874043299 : Nat.Prime 3999999999874043299 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 971563, 98025650663] }]) [cert971563, cert98025650663]

theorem cert1493 : Nat.Prime 1493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373] }])

theorem cert472369 : Nat.Prime 472369 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 757] }])

theorem cert4715187359 : Nat.Prime 4715187359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 23, 31, 472369] }]) [cert472369]

theorem cert133958472869191 : Nat.Prime 133958472869191 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 947, 4715187359] }]) [cert4715187359]

theorem cert3999999999874043261 : Nat.Prime 3999999999874043261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1493, 133958472869191] }]) [cert1493, cert133958472869191]

theorem cert1931 : Nat.Prime 1931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])

theorem cert11587 : Nat.Prime 11587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1931] }]) [cert1931]

theorem cert260406239 : Nat.Prime 260406239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 17, 661, 11587] }]) [cert11587]

theorem cert16145186819 : Nat.Prime 16145186819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 260406239] }]) [cert260406239]

theorem cert70037820420823 : Nat.Prime 70037820420823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241, 16145186819] }]) [cert16145186819]

theorem cert3999999999874043177 : Nat.Prime 3999999999874043177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 59, 70037820420823] }]) [cert70037820420823]

theorem cert1973 : Nat.Prime 1973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])

theorem cert30389 : Nat.Prime 30389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 107] }])

theorem cert911671 : Nat.Prime 911671 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 30389] }]) [cert30389]

theorem cert2647 : Nat.Prime 2647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7] }])

theorem cert10589 : Nat.Prime 10589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2647] }]) [cert2647]

theorem cert21179 : Nat.Prime 21179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10589] }]) [cert10589]

theorem cert26473751 : Nat.Prime 26473751 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 21179] }]) [cert21179]

theorem cert3999999999874043173 : Nat.Prime 3999999999874043173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1973, 911671, 26473751] }]) [cert1973, cert911671, cert26473751]

theorem cert8243 : Nat.Prime 8243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 317] }])

theorem cert40087 : Nat.Prime 40087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 131] }])

theorem cert3999999999874043161 : Nat.Prime 3999999999874043161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 67, 173, 967, 8243, 40087] }]) [cert8243, cert40087]

theorem cert37511 : Nat.Prime 37511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 31] }])

theorem cert54090863 : Nat.Prime 54090863 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 103, 37511] }]) [cert37511]

theorem cert3029088329 : Nat.Prime 3029088329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 54090863] }]) [cert54090863]

theorem cert42407236607 : Nat.Prime 42407236607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 3029088329] }]) [cert3029088329]

theorem cert3999999999874043069 : Nat.Prime 3999999999874043069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 83, 787, 42407236607] }]) [cert42407236607]

theorem cert2411 : Nat.Prime 2411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 241] }])

theorem cert2719 : Nat.Prime 2719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151] }])

theorem cert296990933 : Nat.Prime 296990933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 47, 83, 2719] }]) [cert2719]

theorem cert15752993068187 : Nat.Prime 15752993068187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2411, 296990933] }]) [cert2411, cert296990933]

theorem cert3999999999874043041 : Nat.Prime 3999999999874043041 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 23, 15752993068187] }]) [cert15752993068187]

theorem cert4243 : Nat.Prime 4243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 101] }])

theorem cert2621 : Nat.Prime 2621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 131] }])

theorem cert1415341 : Nat.Prime 1415341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 2621] }]) [cert2621]

theorem cert8107144015051 : Nat.Prime 8107144015051 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 4243, 1415341] }]) [cert4243, cert1415341]

theorem cert3999999999874042993 : Nat.Prime 3999999999874042993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 541, 8107144015051] }]) [cert8107144015051]

theorem cert12503 : Nat.Prime 12503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 47] }])

theorem cert825199 : Nat.Prime 825199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 12503] }]) [cert12503]

theorem cert5604481 : Nat.Prime 5604481 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 139] }])

theorem cert32315437447 : Nat.Prime 32315437447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 5604481] }]) [cert5604481]

theorem cert3999999999874042951 : Nat.Prime 3999999999874042951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 825199, 32315437447] }]) [cert825199, cert32315437447]

theorem cert6131 : Nat.Prime 6131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 613] }])

theorem cert662149 : Nat.Prime 662149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6131] }]) [cert6131]

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert121187137 : Nat.Prime 121187137 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 37, 2437] }]) [cert2437]

theorem cert32478152717 : Nat.Prime 32478152717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 121187137] }]) [cert121187137]

theorem cert3999999999874042939 : Nat.Prime 3999999999874042939 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 31, 662149, 32478152717] }]) [cert662149, cert32478152717]

theorem cert18149 : Nat.Prime 18149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 349] }])

theorem cert36299 : Nat.Prime 36299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18149] }]) [cert18149]

theorem cert37861 : Nat.Prime 37861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 631] }])

theorem cert866231 : Nat.Prime 866231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 29, 103] }])

theorem cert1732463 : Nat.Prime 1732463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 866231] }]) [cert866231]

theorem cert131185563287 : Nat.Prime 131185563287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37861, 1732463] }]) [cert37861, cert1732463]

theorem cert3999999999874042921 : Nat.Prime 3999999999874042921 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 36299, 131185563287] }]) [cert36299, cert131185563287]

theorem cert392351 : Nat.Prime 392351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 19, 59] }])

theorem cert3999999999874042903 : Nat.Prime 3999999999874042903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 47, 83, 163, 223, 521, 392351] }]) [cert392351]

theorem cert3191 : Nat.Prime 3191 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 29] }])

theorem cert861571 : Nat.Prime 861571 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 3191] }]) [cert3191]

theorem cert2237 : Nat.Prime 2237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43] }])

theorem cert98429 : Nat.Prime 98429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2237] }]) [cert2237]

theorem cert92720119 : Nat.Prime 92720119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 157, 98429] }]) [cert98429]

theorem cert319539862587797 : Nat.Prime 319539862587797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 861571, 92720119] }]) [cert861571, cert92720119]

theorem cert3999999999874042847 : Nat.Prime 3999999999874042847 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 569, 319539862587797] }]) [cert319539862587797]

theorem cert19483 : Nat.Prime 19483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 191] }])

theorem cert44123 : Nat.Prime 44123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 1697] }]) [cert1697]

theorem cert2929681777873 : Nat.Prime 2929681777873 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 71, 19483, 44123] }]) [cert19483, cert44123]

theorem cert123046634670667 : Nat.Prime 123046634670667 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 2929681777873] }]) [cert2929681777873]

theorem cert3999999999874042837 : Nat.Prime 3999999999874042837 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 43, 123046634670667] }]) [cert123046634670667]

theorem cert930301 : Nat.Prime 930301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 443] }])

theorem cert14062283 : Nat.Prime 14062283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 31, 73, 239] }])

theorem cert7678006519 : Nat.Prime 7678006519 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 14062283] }]) [cert14062283]

theorem cert1999999999937021321 : Nat.Prime 1999999999937021321 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 930301, 7678006519] }]) [cert930301, cert7678006519]

theorem cert3999999999874042643 : Nat.Prime 3999999999874042643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999937021321] }]) [cert1999999999937021321]

theorem cert1047311 : Nat.Prime 1047311 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 9521] }]) [cert9521]

theorem cert2094623 : Nat.Prime 2094623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1047311] }]) [cert1047311]

theorem cert26497 : Nat.Prime 26497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23] }])

theorem cert142553861 : Nat.Prime 142553861 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 269, 26497] }]) [cert26497]

theorem cert3999999999874042589 : Nat.Prime 3999999999874042589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 197, 2094623, 142553861] }]) [cert2094623, cert142553861]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert5585683 : Nat.Prime 5585683 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 919, 1013] }]) [cert1013]

theorem cert5839 : Nat.Prime 5839 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 139] }])

theorem cert360219589 : Nat.Prime 360219589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 97, 5839] }]) [cert5839]

theorem cert1999999999937021279 : Nat.Prime 1999999999937021279 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 7, 71, 5585683, 360219589] }]) [cert5585683, cert360219589]

theorem cert3999999999874042559 : Nat.Prime 3999999999874042559 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 1999999999937021279] }]) [cert1999999999937021279]

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert109451 : Nat.Prime 109451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 199] }])

theorem cert3283531 : Nat.Prime 3283531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 109451] }]) [cert109451]

theorem cert63401489933017 : Nat.Prime 63401489933017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 571, 1409, 3283531] }]) [cert1409, cert3283531]

theorem cert3999999999874042531 : Nat.Prime 3999999999874042531 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 701, 63401489933017] }]) [cert63401489933017]

theorem cert1303 : Nat.Prime 1303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert40801 : Nat.Prime 40801 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 17] }])

theorem cert2069 : Nat.Prime 2069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47] }])

theorem cert25837673 : Nat.Prime 25837673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 223, 2069] }]) [cert2069]

theorem cert3999999999874042529 : Nat.Prime 3999999999874042529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 1303, 40801, 25837673] }]) [cert1303, cert40801, cert25837673]

theorem cert9497 : Nat.Prime 9497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1187] }]) [cert1187]

theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert25763 : Nat.Prime 25763 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 1171] }]) [cert1171]

theorem cert37843681 : Nat.Prime 37843681 := by
  primality (cert := .witnesses [.lucas { root := 33, primeFactors := [2, 3, 5, 7, 1609] }]) [cert1609]

theorem cert3999999999874042513 : Nat.Prime 3999999999874042513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 9497, 25763, 37843681] }]) [cert9497, cert25763, cert37843681]

theorem cert5581 : Nat.Prime 5581 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 31] }])

theorem cert21721253 : Nat.Prime 21721253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 139, 5581] }]) [cert5581]

theorem cert15661 : Nat.Prime 15661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])

theorem cert40561991 : Nat.Prime 40561991 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 37, 15661] }]) [cert15661]

theorem cert3999999999874042421 : Nat.Prime 3999999999874042421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 227, 21721253, 40561991] }]) [cert21721253, cert40561991]

theorem cert6337 : Nat.Prime 6337 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert6359 : Nat.Prime 6359 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 11, 17] }])

theorem cert572311 : Nat.Prime 572311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 6359] }]) [cert6359]

theorem cert9349 : Nat.Prime 9349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 41] }])

theorem cert4880179 : Nat.Prime 4880179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 9349] }]) [cert9349]

theorem cert3999999999874042379 : Nat.Prime 3999999999874042379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 6337, 572311, 4880179] }]) [cert6337, cert572311, cert4880179]

theorem cert4241 : Nat.Prime 4241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 53] }])

theorem cert763381 : Nat.Prime 763381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 4241] }]) [cert4241]

theorem cert6062771903 : Nat.Prime 6062771903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 19, 763381] }]) [cert763381]

theorem cert1782454939483 : Nat.Prime 1782454939483 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 6062771903] }]) [cert6062771903]

theorem cert3999999999874042369 : Nat.Prime 3999999999874042369 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 487, 1782454939483] }]) [cert1782454939483]

theorem cert2347 : Nat.Prime 2347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])

theorem cert14083 : Nat.Prime 14083 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2347] }]) [cert2347]

theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])

theorem cert3467 : Nat.Prime 3467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1733] }]) [cert1733]

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert509731 : Nat.Prime 509731 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 13, 1307] }]) [cert1307]

theorem cert24741323279 : Nat.Prime 24741323279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 3467, 509731] }]) [cert3467, cert509731]

theorem cert3999999999874042361 : Nat.Prime 3999999999874042361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 41, 14083, 24741323279] }]) [cert14083, cert24741323279]

theorem cert1889 : Nat.Prime 1889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59] }])

theorem cert7117753 : Nat.Prime 7117753 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 157, 1889] }]) [cert1889]

theorem cert56533 : Nat.Prime 56533 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 673] }])

theorem cert698974013 : Nat.Prime 698974013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 281, 56533] }]) [cert56533]

theorem cert3999999999874042357 : Nat.Prime 3999999999874042357 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 67, 7117753, 698974013] }]) [cert7117753, cert698974013]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert39359 : Nat.Prime 39359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 1789] }]) [cert1789]

theorem cert236813 : Nat.Prime 236813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 811] }])

theorem cert37282891469 : Nat.Prime 37282891469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 39359, 236813] }]) [cert39359, cert236813]

theorem cert7380073800505613 : Nat.Prime 7380073800505613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 41, 71, 37282891469] }]) [cert37282891469]

theorem cert3999999999874042247 : Nat.Prime 3999999999874042247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 271, 7380073800505613] }]) [cert7380073800505613]

theorem cert181459 : Nat.Prime 181459 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 593] }])

theorem cert2357 : Nat.Prime 2357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 31] }])

theorem cert117001481 : Nat.Prime 117001481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 17, 73, 2357] }]) [cert2357]

theorem cert164504082287 : Nat.Prime 164504082287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 37, 117001481] }]) [cert117001481]

theorem cert3999999999874042223 : Nat.Prime 3999999999874042223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 181459, 164504082287] }]) [cert181459, cert164504082287]

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert69078781 : Nat.Prime 69078781 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 359, 1069] }]) [cert1069]

theorem cert63727 : Nat.Prime 63727 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 19, 43] }])

theorem cert723811267 : Nat.Prime 723811267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 631, 63727] }]) [cert63727]

theorem cert499999999984255271 : Nat.Prime 499999999984255271 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 69078781, 723811267] }]) [cert69078781, cert723811267]

theorem cert3999999999874042169 : Nat.Prime 3999999999874042169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999984255271] }]) [cert499999999984255271]

theorem cert1367 : Nat.Prime 1367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 683] }])

end Rolled02Anchors
