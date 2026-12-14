import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row12.Cert0
namespace Rolled12Anchors
theorem cert3999999999957928123 : Nat.Prime 3999999999957928123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 51282051281511899] }]) [cert51282051281511899]

theorem cert5441 : Nat.Prime 5441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert194863 : Nat.Prime 194863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 691] }])

theorem cert6625343 : Nat.Prime 6625343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 194863] }]) [cert194863]

theorem cert2663387887 : Nat.Prime 2663387887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 6625343] }]) [cert6625343]

theorem cert3999999999957928009 : Nat.Prime 3999999999957928009 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 7, 31, 53, 5441, 2663387887] }]) [cert5441, cert2663387887]

theorem cert82567 : Nat.Prime 82567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 139] }])

theorem cert73009357 : Nat.Prime 73009357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 29, 41, 43] }])

theorem cert7885010557 : Nat.Prime 7885010557 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 73009357] }]) [cert73009357]

theorem cert3999999999957927937 : Nat.Prime 3999999999957927937 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 82567, 7885010557] }]) [cert82567, cert7885010557]

theorem cert12101 : Nat.Prime 12101 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11] }])

theorem cert26263 : Nat.Prime 26263 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1459] }]) [cert1459]

theorem cert4813 : Nat.Prime 4813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 401] }])

theorem cert2185103 : Nat.Prime 2185103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 227, 4813] }]) [cert4813]

theorem cert4590988807121 : Nat.Prime 4590988807121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 26263, 2185103] }]) [cert26263, cert2185103]

theorem cert3999999999957927913 : Nat.Prime 3999999999957927913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 12101, 4590988807121] }]) [cert12101, cert4590988807121]

theorem cert247691 : Nat.Prime 247691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 31, 47] }])

theorem cert885961 : Nat.Prime 885961 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23, 107] }])

theorem cert108499 : Nat.Prime 108499 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 13, 107] }])

theorem cert3037973 : Nat.Prime 3037973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 108499] }]) [cert108499]

theorem cert3999999999957927739 : Nat.Prime 3999999999957927739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 247691, 885961, 3037973] }]) [cert247691, cert885961, cert3037973]

theorem cert3037 : Nat.Prime 3037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23] }])

theorem cert18223 : Nat.Prime 18223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3037] }]) [cert3037]

theorem cert218677 : Nat.Prime 218677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 18223] }]) [cert18223]

theorem cert5741 : Nat.Prime 5741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 41] }])

theorem cert183713 : Nat.Prime 183713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5741] }]) [cert5741]

theorem cert157993181 : Nat.Prime 157993181 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43, 183713] }]) [cert183713]

theorem cert5687754517 : Nat.Prime 5687754517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 157993181] }]) [cert157993181]

theorem cert4572954631669 : Nat.Prime 4572954631669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 5687754517] }]) [cert5687754517]

theorem cert3999999999957927653 : Nat.Prime 3999999999957927653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 218677, 4572954631669] }]) [cert218677, cert4572954631669]

theorem cert23473 : Nat.Prime 23473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 163] }])

theorem cert4643 : Nat.Prime 4643 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 211] }])

theorem cert22271 : Nat.Prime 22271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17, 131] }])

theorem cert5377021157 : Nat.Prime 5377021157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 4643, 22271] }]) [cert4643, cert22271]

theorem cert3999999999957927613 : Nat.Prime 3999999999957927613 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19, 139, 23473, 5377021157] }]) [cert23473, cert5377021157]

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert170263 : Nat.Prime 170263 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1051] }]) [cert1051]

theorem cert442061 : Nat.Prime 442061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 31] }])

theorem cert391551110141 : Nat.Prime 391551110141 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 67, 661, 442061] }]) [cert442061]

theorem cert2349306660847 : Nat.Prime 2349306660847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 391551110141] }]) [cert391551110141]

theorem cert3999999999957927611 : Nat.Prime 3999999999957927611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 170263, 2349306660847] }]) [cert170263, cert2349306660847]

theorem cert38903 : Nat.Prime 38903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 367] }])

theorem cert233419 : Nat.Prime 233419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 38903] }]) [cert38903]

theorem cert42569 : Nat.Prime 42569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 313] }])

theorem cert5769887399 : Nat.Prime 5769887399 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 11, 61, 101, 42569] }]) [cert42569]

theorem cert3999999999957927571 : Nat.Prime 3999999999957927571 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11, 233419, 5769887399] }]) [cert233419, cert5769887399]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert48313 : Nat.Prime 48313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 61] }])

theorem cert1993 : Nat.Prime 1993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert59791 : Nat.Prime 59791 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1993] }]) [cert1993]

theorem cert1357773251852657 : Nat.Prime 1357773251852657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 1013, 48313, 59791] }]) [cert1013, cert48313, cert59791]

theorem cert3999999999957927523 : Nat.Prime 3999999999957927523 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 491, 1357773251852657] }]) [cert1357773251852657]

theorem cert6263 : Nat.Prime 6263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 101] }])

theorem cert162839 : Nat.Prime 162839 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 13, 6263] }]) [cert6263]

theorem cert4902787 : Nat.Prime 4902787 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 167, 233] }])

theorem cert49027871 : Nat.Prime 49027871 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 4902787] }]) [cert4902787]

theorem cert3999999999957927457 : Nat.Prime 3999999999957927457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 307, 162839, 49027871] }]) [cert162839, cert49027871]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])

theorem cert2207 : Nat.Prime 2207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1103] }]) [cert1103]

theorem cert29581 : Nat.Prime 29581 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17, 29] }])

theorem cert177487 : Nat.Prime 177487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29581] }]) [cert29581]

theorem cert20681 : Nat.Prime 20681 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 47] }])

theorem cert2853979 : Nat.Prime 2853979 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 23, 20681] }]) [cert20681]

theorem cert3999999999957927359 : Nat.Prime 3999999999957927359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1789, 2207, 177487, 2853979] }]) [cert1789, cert2207, cert177487, cert2853979]

theorem cert35911 : Nat.Prime 35911 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 7, 19] }])

theorem cert2237 : Nat.Prime 2237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43] }])

theorem cert3872157521 : Nat.Prime 3872157521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 11, 281, 2237] }]) [cert2237]

theorem cert3999999999957927347 : Nat.Prime 3999999999957927347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 757, 35911, 3872157521] }]) [cert35911, cert3872157521]

theorem cert28151 : Nat.Prime 28151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 563] }])

theorem cert9053753 : Nat.Prime 9053753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 73, 419] }])

theorem cert236031340711 : Nat.Prime 236031340711 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11, 79, 9053753] }]) [cert9053753]

theorem cert3999999999957927323 : Nat.Prime 3999999999957927323 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 43, 28151, 236031340711] }]) [cert28151, cert236031340711]

theorem cert14347 : Nat.Prime 14347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 797] }])

theorem cert516493 : Nat.Prime 516493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 14347] }]) [cert14347]

theorem cert3098959 : Nat.Prime 3098959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 516493] }]) [cert516493]

theorem cert12395837 : Nat.Prime 12395837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3098959] }]) [cert3098959]

theorem cert18773 : Nat.Prime 18773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 19] }])

theorem cert9686869 : Nat.Prime 9686869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 18773] }]) [cert18773]

theorem cert6722687087 : Nat.Prime 6722687087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 347, 9686869] }]) [cert9686869]

theorem cert3999999999957927313 : Nat.Prime 3999999999957927313 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 12395837, 6722687087] }]) [cert12395837, cert6722687087]

theorem cert165559 : Nat.Prime 165559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 673] }])

theorem cert353879 : Nat.Prime 353879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 23, 157] }])

theorem cert47419787 : Nat.Prime 47419787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 353879] }]) [cert353879]

theorem cert249999999997370453 : Nat.Prime 249999999997370453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 419, 165559, 47419787] }]) [cert165559, cert47419787]

theorem cert499999999994740907 : Nat.Prime 499999999994740907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 249999999997370453] }]) [cert249999999997370453]

theorem cert3999999999957927257 : Nat.Prime 3999999999957927257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999994740907] }]) [cert499999999994740907]

theorem cert1973 : Nat.Prime 1973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])

theorem cert9341 : Nat.Prime 9341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 467] }])

theorem cert1283 : Nat.Prime 1283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 641] }])

theorem cert164424149 : Nat.Prime 164424149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 199, 1283] }]) [cert1283]

theorem cert3999999999957927241 : Nat.Prime 3999999999957927241 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 1973, 9341, 164424149] }]) [cert1973, cert9341, cert164424149]

theorem cert140659 : Nat.Prime 140659 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17, 197] }])

theorem cert32497 : Nat.Prime 32497 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 677] }])

theorem cert174737 : Nat.Prime 174737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 67, 163] }])

theorem cert45427426313 : Nat.Prime 45427426313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 32497, 174737] }]) [cert32497, cert174737]

theorem cert3999999999957927143 : Nat.Prime 3999999999957927143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 313, 140659, 45427426313] }]) [cert140659, cert45427426313]

theorem cert23581 : Nat.Prime 23581 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 131] }])

theorem cert1123 : Nat.Prime 1123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert52143137 : Nat.Prime 52143137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1123, 1451] }]) [cert1123, cert1451]

theorem cert3999999999957927029 : Nat.Prime 3999999999957927029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 223, 521, 23581, 52143137] }]) [cert23581, cert52143137]

theorem cert50527 : Nat.Prime 50527 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 401] }])

theorem cert16946141 : Nat.Prime 16946141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 673, 1259] }]) [cert1259]

theorem cert33892283 : Nat.Prime 33892283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 16946141] }]) [cert16946141]

theorem cert232839984211 : Nat.Prime 232839984211 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 229, 33892283] }]) [cert33892283]

theorem cert3999999999957926981 : Nat.Prime 3999999999957926981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 50527, 232839984211] }]) [cert50527, cert232839984211]

theorem cert22303 : Nat.Prime 22303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 59] }])

theorem cert7192529 : Nat.Prime 7192529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 149, 431] }])

theorem cert254097319270609 : Nat.Prime 254097319270609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 22303, 7192529] }]) [cert22303, cert7192529]

theorem cert3999999999957926879 : Nat.Prime 3999999999957926879 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 17, 463, 254097319270609] }]) [cert254097319270609]

theorem cert2539 : Nat.Prime 2539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])

theorem cert2719 : Nat.Prime 2719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151] }])

theorem cert27191 : Nat.Prime 27191 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 5, 2719] }]) [cert2719]

theorem cert34722222221857 : Nat.Prime 34722222221857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 31, 2539, 27191] }]) [cert2539, cert27191]

theorem cert8888888888795393 : Nat.Prime 8888888888795393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 34722222221857] }]) [cert34722222221857]

theorem cert3999999999957926851 : Nat.Prime 3999999999957926851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 8888888888795393] }]) [cert8888888888795393]

theorem cert60139 : Nat.Prime 60139 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 257] }])

theorem cert3643 : Nat.Prime 3643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 607] }])

theorem cert21859 : Nat.Prime 21859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3643] }]) [cert3643]

theorem cert61585721473 : Nat.Prime 61585721473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 23, 29, 21859] }]) [cert21859]

theorem cert66666666665965447 : Nat.Prime 66666666665965447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 60139, 61585721473] }]) [cert60139, cert61585721473]

theorem cert3999999999957926821 : Nat.Prime 3999999999957926821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 66666666665965447] }]) [cert66666666665965447]

theorem cert139291 : Nat.Prime 139291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 4643] }]) [cert4643]

theorem cert8389 : Nat.Prime 8389 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 233] }])

theorem cert810478069 : Nat.Prime 810478069 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 83, 97, 8389] }]) [cert8389]

theorem cert3241912277 : Nat.Prime 3241912277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 810478069] }]) [cert810478069]

theorem cert3999999999957926807 : Nat.Prime 3999999999957926807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 103, 139291, 3241912277] }]) [cert139291, cert3241912277]

theorem cert7069 : Nat.Prime 7069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 31] }])

theorem cert1272421 : Nat.Prime 1272421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7069] }]) [cert7069]

theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])

theorem cert6364621 : Nat.Prime 6364621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 1861] }]) [cert1861]

theorem cert178209389 : Nat.Prime 178209389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 6364621] }]) [cert6364621]

theorem cert356418779 : Nat.Prime 356418779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 178209389] }]) [cert178209389]

theorem cert14969588719 : Nat.Prime 14969588719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 356418779] }]) [cert356418779]

theorem cert3999999999957926791 : Nat.Prime 3999999999957926791 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 1272421, 14969588719] }]) [cert1272421, cert14969588719]

theorem cert1877 : Nat.Prime 1877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67] }])

theorem cert385573 : Nat.Prime 385573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23, 127] }])

theorem cert2313439 : Nat.Prime 2313439 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 385573] }]) [cert385573]

theorem cert106297895173 : Nat.Prime 106297895173 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 547, 2313439] }]) [cert2313439]

theorem cert3999999999957926609 : Nat.Prime 3999999999957926609 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 179, 1877, 106297895173] }]) [cert1877, cert106297895173]

theorem cert962497 : Nat.Prime 962497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 557] }])

theorem cert115499641 : Nat.Prime 115499641 := by
  primality (cert := .witnesses [.lucas { root := 43, primeFactors := [2, 3, 5, 962497] }]) [cert962497]

theorem cert8315974153 : Nat.Prime 8315974153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 115499641] }]) [cert115499641]

theorem cert17094017093837293 : Nat.Prime 17094017093837293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 2719, 8315974153] }]) [cert2719, cert8315974153]

theorem cert3999999999957926563 : Nat.Prime 3999999999957926563 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17094017093837293] }]) [cert17094017093837293]

theorem cert2531 : Nat.Prime 2531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 23] }])

theorem cert169483 : Nat.Prime 169483 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 601] }])

theorem cert267863 : Nat.Prime 267863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 53] }])

theorem cert817168046923 : Nat.Prime 817168046923 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 169483, 267863] }]) [cert169483, cert267863]

theorem cert3999999999957926543 : Nat.Prime 3999999999957926543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 967, 2531, 817168046923] }]) [cert2531, cert817168046923]

theorem cert1531 : Nat.Prime 1531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17] }])

theorem cert1553 : Nat.Prime 1553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97] }])

theorem cert180881017 : Nat.Prime 180881017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 211, 1553] }]) [cert1553]

theorem cert21343960007 : Nat.Prime 21343960007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 180881017] }]) [cert180881017]

theorem cert3999999999957926537 : Nat.Prime 3999999999957926537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13, 107, 1531, 21343960007] }]) [cert1531, cert21343960007]

theorem cert13619 : Nat.Prime 13619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 619] }])

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert3562939 : Nat.Prime 3562939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 131, 1511] }]) [cert1511]

theorem cert3999999999957926483 : Nat.Prime 3999999999957926483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 37, 233, 683, 13619, 3562939] }]) [cert13619, cert3562939]

theorem cert8243 : Nat.Prime 8243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 317] }])

theorem cert16487 : Nat.Prime 16487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 8243] }]) [cert8243]

theorem cert1213 : Nat.Prime 1213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert3512849 : Nat.Prime 3512849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 181, 1213] }]) [cert1213]

theorem cert20929554343 : Nat.Prime 20929554343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 331, 3512849] }]) [cert3512849]

theorem cert1758082564813 : Nat.Prime 1758082564813 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 20929554343] }]) [cert20929554343]

theorem cert3999999999957926479 : Nat.Prime 3999999999957926479 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 16487, 1758082564813] }]) [cert16487, cert1758082564813]

theorem cert2069 : Nat.Prime 2069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47] }])

theorem cert36217 : Nat.Prime 36217 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 503] }])

theorem cert29173 : Nat.Prime 29173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 17] }])

theorem cert1050229 : Nat.Prime 1050229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29173] }]) [cert29173]

theorem cert3999999999957926477 : Nat.Prime 3999999999957926477 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97, 131, 2069, 36217, 1050229] }]) [cert2069, cert36217, cert1050229]

theorem cert1913 : Nat.Prime 1913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])

theorem cert5197 : Nat.Prime 5197 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 433] }])

theorem cert1040041601653127 : Nat.Prime 1040041601653127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 97, 101, 281, 1913, 5197] }]) [cert1913, cert5197]

theorem cert3999999999957926443 : Nat.Prime 3999999999957926443 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 641, 1040041601653127] }]) [cert1040041601653127]

theorem cert32371 : Nat.Prime 32371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 83] }])

theorem cert34519 : Nat.Prime 34519 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 523] }])

theorem cert790219 : Nat.Prime 790219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 13, 307] }])

theorem cert3999999999957926431 : Nat.Prime 3999999999957926431 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 151, 32371, 34519, 790219] }]) [cert32371, cert34519, cert790219]

theorem cert7873 : Nat.Prime 7873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41] }])

theorem cert173207 : Nat.Prime 173207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 7873] }]) [cert7873]

theorem cert33967 : Nat.Prime 33967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 37] }])

theorem cert17119369 : Nat.Prime 17119369 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 33967] }]) [cert33967]

theorem cert2621231979002573 : Nat.Prime 2621231979002573 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 17, 173207, 17119369] }]) [cert173207, cert17119369]

theorem cert3999999999957926399 : Nat.Prime 3999999999957926399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 109, 2621231979002573] }]) [cert2621231979002573]

theorem cert1151 : Nat.Prime 1151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 23] }])

theorem cert1231 : Nat.Prime 1231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])

theorem cert72073 : Nat.Prime 72073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 13] }])

theorem cert63347410183 : Nat.Prime 63347410183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17, 1231, 72073] }]) [cert1231, cert72073]

theorem cert3999999999957926381 : Nat.Prime 3999999999957926381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 211, 1151, 63347410183] }]) [cert1151, cert63347410183]

theorem cert3079 : Nat.Prime 3079 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19] }])

theorem cert17359 : Nat.Prime 17359 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 263] }])

theorem cert5521 : Nat.Prime 5521 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 23] }])

theorem cert75307 : Nat.Prime 75307 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 163] }])

theorem cert12473098411 : Nat.Prime 12473098411 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 5521, 75307] }]) [cert5521, cert75307]

theorem cert3999999999957926227 : Nat.Prime 3999999999957926227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3079, 17359, 12473098411] }]) [cert3079, cert17359, cert12473098411]

theorem cert23333 : Nat.Prime 23333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 307] }])

theorem cert3313 : Nat.Prime 3313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23] }])

theorem cert4463 : Nat.Prime 4463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 97] }])

theorem cert2040456823 : Nat.Prime 2040456823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 3313, 4463] }]) [cert3313, cert4463]

theorem cert963095620457 : Nat.Prime 963095620457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59, 2040456823] }]) [cert2040456823]

theorem cert3999999999957926219 : Nat.Prime 3999999999957926219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 89, 23333, 963095620457] }]) [cert23333, cert963095620457]

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert478913 : Nat.Prime 478913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1069] }]) [cert1069]

theorem cert1282569242693 : Nat.Prime 1282569242693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 607, 1103, 478913] }]) [cert1103, cert478913]

theorem cert2565138485387 : Nat.Prime 2565138485387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1282569242693] }]) [cert1282569242693]

theorem cert3999999999957926191 : Nat.Prime 3999999999957926191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 59, 881, 2565138485387] }]) [cert2565138485387]

theorem cert5443 : Nat.Prime 5443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 907] }])

theorem cert21773 : Nat.Prime 21773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5443] }]) [cert5443]

theorem cert61979 : Nat.Prime 61979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 233] }])

theorem cert34708241 : Nat.Prime 34708241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 61979] }]) [cert61979]

theorem cert3022810125173 : Nat.Prime 3022810125173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21773, 34708241] }]) [cert21773, cert34708241]

theorem cert3999999999957926057 : Nat.Prime 3999999999957926057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 251, 659, 3022810125173] }]) [cert3022810125173]

theorem cert242521 : Nat.Prime 242521 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 43, 47] }])

theorem cert1455127 : Nat.Prime 1455127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 242521] }]) [cert242521]

theorem cert3999999999957926017 : Nat.Prime 3999999999957926017 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 19, 173, 233, 719, 1455127] }]) [cert1455127]

theorem cert2647 : Nat.Prime 2647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7] }])

theorem cert39841 : Nat.Prime 39841 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 83] }])

theorem cert1583 : Nat.Prime 1583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 113] }])

theorem cert3167 : Nat.Prime 3167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1583] }]) [cert1583]

theorem cert266029 : Nat.Prime 266029 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 3167] }]) [cert3167]

theorem cert1064117 : Nat.Prime 1064117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 266029] }]) [cert266029]

theorem cert142591679 : Nat.Prime 142591679 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 67, 1064117] }]) [cert1064117]

theorem cert3999999999957925979 : Nat.Prime 3999999999957925979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 2647, 39841, 142591679] }]) [cert2647, cert39841, cert142591679]

theorem cert1493 : Nat.Prime 1493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373] }])

theorem cert3559 : Nat.Prime 3559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 593] }])

theorem cert4396813 : Nat.Prime 4396813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 3079] }]) [cert3079]

theorem cert3999999999957925973 : Nat.Prime 3999999999957925973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 1493, 1861, 3559, 4396813] }]) [cert1493, cert1861, cert3559, cert4396813]

theorem cert1663 : Nat.Prime 1663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 277] }])

theorem cert69847 : Nat.Prime 69847 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 1663] }]) [cert1663]

theorem cert37991 : Nat.Prime 37991 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 29, 131] }])

theorem cert310766381 : Nat.Prime 310766381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 409, 37991] }]) [cert37991]

theorem cert3999999999957925961 : Nat.Prime 3999999999957925961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 271, 69847, 310766381] }]) [cert69847, cert310766381]

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert8803 : Nat.Prime 8803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163] }])

theorem cert1453 : Nat.Prime 1453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert581201 : Nat.Prime 581201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1453] }]) [cert1453]

theorem cert3487207 : Nat.Prime 3487207 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 581201] }]) [cert581201]

theorem cert35714285713910053 : Nat.Prime 35714285713910053 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 1901, 8803, 3487207] }]) [cert1901, cert8803, cert3487207]

theorem cert3999999999957925937 : Nat.Prime 3999999999957925937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 35714285713910053] }]) [cert35714285713910053]

theorem cert2081 : Nat.Prime 2081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])

theorem cert16649 : Nat.Prime 16649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2081] }]) [cert2081]

theorem cert10061 : Nat.Prime 10061 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 503] }])

theorem cert20123 : Nat.Prime 20123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10061] }]) [cert10061]

theorem cert123289 : Nat.Prime 123289 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 467] }])

theorem cert14885667283 : Nat.Prime 14885667283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 20123, 123289] }]) [cert20123, cert123289]

theorem cert7434944237840011 : Nat.Prime 7434944237840011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 16649, 14885667283] }]) [cert16649, cert14885667283]

theorem cert3999999999957925919 : Nat.Prime 3999999999957925919 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 269, 7434944237840011] }]) [cert7434944237840011]

theorem cert11863 : Nat.Prime 11863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 659] }])

theorem cert6373 : Nat.Prime 6373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59] }])

theorem cert38239 : Nat.Prime 38239 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 6373] }]) [cert6373]

theorem cert970505821 : Nat.Prime 970505821 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 47, 38239] }]) [cert38239]

theorem cert3999999999957925891 : Nat.Prime 3999999999957925891 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 37, 313, 11863, 970505821] }]) [cert11863, cert970505821]

theorem cert74587 : Nat.Prime 74587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 401] }])

theorem cert14621 : Nat.Prime 14621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 43] }])

theorem cert7719889 : Nat.Prime 7719889 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 14621] }]) [cert14621]

end Rolled12Anchors
