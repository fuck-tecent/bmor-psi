import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row05.Cert1
namespace Rolled05Anchors
theorem cert3424657534160279 : Nat.Prime 3424657534160279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 45833, 221066107] }]) [cert45833, cert221066107]

theorem cert27397260273282233 : Nat.Prime 27397260273282233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3424657534160279] }]) [cert3424657534160279]

theorem cert3999999999899206019 : Nat.Prime 3999999999899206019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 27397260273282233] }]) [cert27397260273282233]

theorem cert6947 : Nat.Prime 6947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 151] }])

theorem cert29723 : Nat.Prime 29723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 193] }])

theorem cert713353 : Nat.Prime 713353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29723] }]) [cert29723]

theorem cert1489 : Nat.Prime 1489 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31] }])

theorem cert3668897 : Nat.Prime 3668897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 1489] }]) [cert1489]

theorem cert3999999999899205941 : Nat.Prime 3999999999899205941 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 6947, 713353, 3668897] }]) [cert6947, cert713353, cert3668897]

theorem cert7591 : Nat.Prime 7591 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 23] }])

theorem cert11059 : Nat.Prime 11059 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 97] }])

theorem cert3709 : Nat.Prime 3709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])

theorem cert4072483 : Nat.Prime 4072483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 3709] }]) [cert3709]

theorem cert3999999999899205901 : Nat.Prime 3999999999899205901 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 13, 7591, 11059, 4072483] }]) [cert7591, cert11059, cert4072483]

theorem cert4019 : Nat.Prime 4019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41] }])

theorem cert7893317 : Nat.Prime 7893317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 491, 4019] }]) [cert4019]

theorem cert666666666649867643 : Nat.Prime 666666666649867643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 17, 79, 151, 1721, 7893317] }]) [cert1721, cert7893317]

theorem cert3999999999899205859 : Nat.Prime 3999999999899205859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 666666666649867643] }]) [cert666666666649867643]

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert17122139 : Nat.Prime 17122139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 659, 1181] }]) [cert1181]

theorem cert34244279 : Nat.Prime 34244279 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 17122139] }]) [cert17122139]

theorem cert2836243 : Nat.Prime 2836243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 991] }])

theorem cert187192039 : Nat.Prime 187192039 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 2836243] }]) [cert2836243]

theorem cert166666666662466907 : Nat.Prime 166666666662466907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 34244279, 187192039] }]) [cert34244279, cert187192039]

theorem cert3999999999899205769 : Nat.Prime 3999999999899205769 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 166666666662466907] }]) [cert166666666662466907]

theorem cert83431 : Nat.Prime 83431 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 103] }])

theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])

theorem cert6679 : Nat.Prime 6679 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 53] }])

theorem cert20023643 : Nat.Prime 20023643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1499, 6679] }]) [cert1499, cert6679]

theorem cert295949443541 : Nat.Prime 295949443541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 739, 20023643] }]) [cert20023643]

theorem cert3999999999899205703 : Nat.Prime 3999999999899205703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 83431, 295949443541] }]) [cert83431, cert295949443541]

theorem cert14797 : Nat.Prime 14797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137] }])

theorem cert7546471 : Nat.Prime 7546471 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 14797] }]) [cert14797]

theorem cert301858841 : Nat.Prime 301858841 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7546471] }]) [cert7546471]

theorem cert670016750401877 : Nat.Prime 670016750401877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 643, 863, 301858841] }]) [cert301858841]

theorem cert3999999999899205691 : Nat.Prime 3999999999899205691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 199, 670016750401877] }]) [cert670016750401877]

theorem cert24611 : Nat.Prime 24611 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 23, 107] }])

theorem cert1378217 : Nat.Prime 1378217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 24611] }]) [cert24611]

theorem cert499999999987400711 : Nat.Prime 499999999987400711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 19, 67, 83, 181, 271, 1378217] }]) [cert1378217]

theorem cert3999999999899205689 : Nat.Prime 3999999999899205689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999987400711] }]) [cert499999999987400711]

theorem cert1213 : Nat.Prime 1213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert123727 : Nat.Prime 123727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 1213] }]) [cert1213]

theorem cert15206819 : Nat.Prime 15206819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 23, 41, 733] }])

theorem cert3999999999899205611 : Nat.Prime 3999999999899205611 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 11, 251, 123727, 15206819] }]) [cert123727, cert15206819]

theorem cert9437 : Nat.Prime 9437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 337] }])

theorem cert39929 : Nat.Prime 39929 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 23, 31] }])

theorem cert7267079 : Nat.Prime 7267079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 13, 39929] }]) [cert39929]

theorem cert14534159 : Nat.Prime 14534159 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 7267079] }]) [cert7267079]

theorem cert191967172073 : Nat.Prime 191967172073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 127, 14534159] }]) [cert14534159]

theorem cert21739130434234813 : Nat.Prime 21739130434234813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 9437, 191967172073] }]) [cert9437, cert191967172073]

theorem cert3999999999899205593 : Nat.Prime 3999999999899205593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 21739130434234813] }]) [cert21739130434234813]

theorem cert63803 : Nat.Prime 63803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 23, 73] }])

theorem cert122501761 : Nat.Prime 122501761 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 63803] }]) [cert63803]

theorem cert92683 : Nat.Prime 92683 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 271] }])

theorem cert168312329 : Nat.Prime 168312329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 227, 92683] }]) [cert92683]

theorem cert3999999999899205587 : Nat.Prime 3999999999899205587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 97, 122501761, 168312329] }]) [cert122501761, cert168312329]

theorem cert180001 : Nat.Prime 180001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert199799489 : Nat.Prime 199799489 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 59, 7559] }]) [cert7559]

theorem cert3999999999899205559 : Nat.Prime 3999999999899205559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 167, 180001, 199799489] }]) [cert180001, cert199799489]

theorem cert18803 : Nat.Prime 18803 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 79] }])

theorem cert6029 : Nat.Prime 6029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 137] }])

theorem cert180871 : Nat.Prime 180871 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 6029] }]) [cert6029]

theorem cert2170453 : Nat.Prime 2170453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 180871] }]) [cert180871]

theorem cert5209 : Nat.Prime 5209 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 31] }])

theorem cert583409 : Nat.Prime 583409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 5209] }]) [cert5209]

theorem cert8167727 : Nat.Prime 8167727 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 583409] }]) [cert583409]

theorem cert3999999999899205517 : Nat.Prime 3999999999899205517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 18803, 2170453, 8167727] }]) [cert18803, cert2170453, cert8167727]

theorem cert6709 : Nat.Prime 6709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 43] }])

theorem cert28729 : Nat.Prime 28729 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 7, 19] }])

theorem cert89591 : Nat.Prime 89591 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 17, 31] }])

theorem cert3999999999899205343 : Nat.Prime 3999999999899205343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 757, 6709, 28729, 89591] }]) [cert6709, cert28729, cert89591]

theorem cert2609 : Nat.Prime 2609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163] }])

theorem cert114797 : Nat.Prime 114797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2609] }]) [cert2609]

theorem cert6887821 : Nat.Prime 6887821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 114797] }]) [cert114797]

theorem cert14639 : Nat.Prime 14639 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 13, 563] }])

theorem cert2927801 : Nat.Prime 2927801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 14639] }]) [cert14639]

theorem cert901762709 : Nat.Prime 901762709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 2927801] }]) [cert2927801]

theorem cert3999999999899205317 : Nat.Prime 3999999999899205317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 6887821, 901762709] }]) [cert6887821, cert901762709]

theorem cert17239 : Nat.Prime 17239 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 17] }])

theorem cert689561 : Nat.Prime 689561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17239] }]) [cert17239]

theorem cert13791221 : Nat.Prime 13791221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 689561] }]) [cert689561]

theorem cert3999999999899205271 : Nat.Prime 3999999999899205271 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 23, 103, 277, 1637, 13791221] }]) [cert1637, cert13791221]

theorem cert2458921 : Nat.Prime 2458921 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 31, 661] }])

theorem cert10429 : Nat.Prime 10429 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 79] }])

theorem cert3761 : Nat.Prime 3761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47] }])

theorem cert30089 : Nat.Prime 30089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3761] }]) [cert3761]

theorem cert627596363 : Nat.Prime 627596363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10429, 30089] }]) [cert10429, cert30089]

theorem cert3999999999899205217 : Nat.Prime 3999999999899205217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2458921, 627596363] }]) [cert2458921, cert627596363]

theorem cert6247 : Nat.Prime 6247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 347] }])

theorem cert8308511 : Nat.Prime 8308511 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7, 19, 6247] }]) [cert6247]

theorem cert24181 : Nat.Prime 24181 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 13, 31] }])

theorem cert1467786701 : Nat.Prime 1467786701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 607, 24181] }]) [cert24181]

theorem cert3999999999899205209 : Nat.Prime 3999999999899205209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 8308511, 1467786701] }]) [cert8308511, cert1467786701]

theorem cert3373 : Nat.Prime 3373 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 281] }])

theorem cert8231 : Nat.Prime 8231 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 823] }])

theorem cert214007 : Nat.Prime 214007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 8231] }]) [cert8231]

theorem cert1712057 : Nat.Prime 1712057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 214007] }]) [cert214007]

theorem cert2055817500917 : Nat.Prime 2055817500917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 89, 3373, 1712057] }]) [cert3373, cert1712057]

theorem cert3999999999899205067 : Nat.Prime 3999999999899205067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 479, 677, 2055817500917] }]) [cert2055817500917]

theorem cert3049 : Nat.Prime 3049 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 127] }])

theorem cert12197 : Nat.Prime 12197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3049] }]) [cert3049]

theorem cert97577 : Nat.Prime 97577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 12197] }]) [cert12197]

theorem cert1667947 : Nat.Prime 1667947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 151, 263] }])

theorem cert325506528839 : Nat.Prime 325506528839 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 97577, 1667947] }]) [cert97577, cert1667947]

theorem cert3999999999899205061 : Nat.Prime 3999999999899205061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 43, 433, 325506528839] }]) [cert325506528839]

theorem cert175277 : Nat.Prime 175277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 1511] }]) [cert1511]

theorem cert15401 : Nat.Prime 15401 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 11] }])

theorem cert52501 : Nat.Prime 52501 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7] }])

theorem cert6468543209 : Nat.Prime 6468543209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 15401, 52501] }]) [cert15401, cert52501]

theorem cert11410510220677 : Nat.Prime 11410510220677 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 6468543209] }]) [cert6468543209]

theorem cert3999999999899205059 : Nat.Prime 3999999999899205059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 175277, 11410510220677] }]) [cert175277, cert11410510220677]

theorem cert7349 : Nat.Prime 7349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 167] }])

theorem cert440941 : Nat.Prime 440941 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7349] }]) [cert7349]

theorem cert280513 : Nat.Prime 280513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 487] }])

theorem cert11781547 : Nat.Prime 11781547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 280513] }]) [cert280513]

theorem cert20779868462909 : Nat.Prime 20779868462909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 440941, 11781547] }]) [cert440941, cert11781547]

theorem cert3999999999899205047 : Nat.Prime 3999999999899205047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 109, 883, 20779868462909] }]) [cert20779868462909]

theorem cert4987 : Nat.Prime 4987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 277] }])

theorem cert1735477 : Nat.Prime 1735477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 4987] }]) [cert4987]

theorem cert31238587 : Nat.Prime 31238587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1735477] }]) [cert1735477]

theorem cert1871 : Nat.Prime 1871 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

theorem cert22453 : Nat.Prime 22453 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1871] }]) [cert1871]

theorem cert2667640931 : Nat.Prime 2667640931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109, 22453] }]) [cert22453]

theorem cert5335281863 : Nat.Prime 5335281863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2667640931] }]) [cert2667640931]

theorem cert10670563727 : Nat.Prime 10670563727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5335281863] }]) [cert5335281863]

theorem cert3999999999899204989 : Nat.Prime 3999999999899204989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31238587, 10670563727] }]) [cert31238587, cert10670563727]

theorem cert2897 : Nat.Prime 2897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 181] }])

theorem cert23917 : Nat.Prime 23917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1993] }]) [cert1993]

theorem cert2910077059 : Nat.Prime 2910077059 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 2897, 23917] }]) [cert2897, cert23917]

theorem cert29411764705141213 : Nat.Prime 29411764705141213 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 101, 269, 2910077059] }]) [cert2910077059]

theorem cert3999999999899204969 : Nat.Prime 3999999999899204969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 29411764705141213] }]) [cert29411764705141213]

theorem cert3433 : Nat.Prime 3433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 13] }])

theorem cert3491 : Nat.Prime 3491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 349] }])

theorem cert2411 : Nat.Prime 2411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 241] }])

theorem cert166880788621 : Nat.Prime 166880788621 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 13, 1811, 2411] }]) [cert1811, cert2411]

theorem cert3999999999899204927 : Nat.Prime 3999999999899204927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3433, 3491, 166880788621] }]) [cert3433, cert3491, cert166880788621]

theorem cert3833 : Nat.Prime 3833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 479] }])

theorem cert164268780517 : Nat.Prime 164268780517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 71, 3833] }]) [cert3833]

theorem cert3558718861120289 : Nat.Prime 3558718861120289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 677, 164268780517] }]) [cert164268780517]

theorem cert3999999999899204837 : Nat.Prime 3999999999899204837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 281, 3558718861120289] }]) [cert3558718861120289]

theorem cert19121 : Nat.Prime 19121 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 239] }])

theorem cert49681 : Nat.Prime 49681 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 23] }])

theorem cert3775757 : Nat.Prime 3775757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 49681] }]) [cert49681]

theorem cert3194290423 : Nat.Prime 3194290423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47, 3775757] }]) [cert3775757]

theorem cert3999999999899204671 : Nat.Prime 3999999999899204671 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 37, 59, 19121, 3194290423] }]) [cert19121, cert3194290423]

theorem cert7549 : Nat.Prime 7549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 37] }])

theorem cert105503 : Nat.Prime 105503 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 17, 29, 107] }])

theorem cert807592337059 : Nat.Prime 807592337059 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 7549, 105503] }]) [cert7549, cert105503]

theorem cert3999999999899204647 : Nat.Prime 3999999999899204647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 859, 807592337059] }]) [cert807592337059]

theorem cert50291 : Nat.Prime 50291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 107] }])

theorem cert22429787 : Nat.Prime 22429787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 223, 50291] }]) [cert50291]

theorem cert670381473857 : Nat.Prime 670381473857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 467, 22429787] }]) [cert22429787]

theorem cert1976284584930437 : Nat.Prime 1976284584930437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 67, 670381473857] }]) [cert670381473857]

theorem cert3999999999899204489 : Nat.Prime 3999999999899204489 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23, 1976284584930437] }]) [cert1976284584930437]

theorem cert4951 : Nat.Prime 4951 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11] }])

theorem cert6991 : Nat.Prime 6991 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 233] }])

theorem cert24971 : Nat.Prime 24971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 227] }])

theorem cert299653 : Nat.Prime 299653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 24971] }]) [cert24971]

theorem cert13784039 : Nat.Prime 13784039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 299653] }]) [cert299653]

theorem cert3999999999899204417 : Nat.Prime 3999999999899204417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131, 4951, 6991, 13784039] }]) [cert4951, cert6991, cert13784039]

theorem cert8941 : Nat.Prime 8941 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 149] }])

theorem cert6337 : Nat.Prime 6337 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert11888213 : Nat.Prime 11888213 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 67, 6337] }]) [cert6337]

theorem cert23776427 : Nat.Prime 23776427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11888213] }]) [cert11888213]

theorem cert1188821351 : Nat.Prime 1188821351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 23776427] }]) [cert23776427]

theorem cert9510570809 : Nat.Prime 9510570809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1188821351] }]) [cert1188821351]

theorem cert2796107817847 : Nat.Prime 2796107817847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 9510570809] }]) [cert9510570809]

theorem cert3999999999899204321 : Nat.Prime 3999999999899204321 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 8941, 2796107817847] }]) [cert8941, cert2796107817847]

theorem cert17989 : Nat.Prime 17989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1499] }]) [cert1499]

theorem cert1972099 : Nat.Prime 1972099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])

theorem cert177488911 : Nat.Prime 177488911 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1972099] }]) [cert1972099]

theorem cert8519467729 : Nat.Prime 8519467729 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 177488911] }]) [cert177488911]

theorem cert399999999989920411 : Nat.Prime 399999999989920411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29, 17989, 8519467729] }]) [cert17989, cert8519467729]

theorem cert3999999999899204111 : Nat.Prime 3999999999899204111 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 399999999989920411] }]) [cert399999999989920411]

end Rolled05Anchors
