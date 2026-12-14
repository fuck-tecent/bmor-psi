import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row09.Cert0
namespace Rolled09Anchors
theorem cert8991377 : Nat.Prime 8991377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 561961] }]) [cert561961]

theorem cert719310161 : Nat.Prime 719310161 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 8991377] }]) [cert8991377]

theorem cert3999999999932762213 : Nat.Prime 3999999999932762213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1061, 1310293, 719310161] }]) [cert1061, cert1310293, cert719310161]

theorem cert1128151 : Nat.Prime 1128151 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 23, 109] }])

theorem cert14533 : Nat.Prime 14533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 173] }])

theorem cert755717 : Nat.Prime 755717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 14533] }]) [cert14533]

theorem cert42209817319 : Nat.Prime 42209817319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 29, 107, 755717] }]) [cert755717]

theorem cert3999999999932762197 : Nat.Prime 3999999999932762197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1128151, 42209817319] }]) [cert1128151, cert42209817319]

theorem cert15679 : Nat.Prime 15679 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 67] }])

theorem cert336273121 : Nat.Prime 336273121 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 31] }])

theorem cert6052916179 : Nat.Prime 6052916179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 336273121] }]) [cert336273121]

theorem cert3999999999932762069 : Nat.Prime 3999999999932762069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 257, 15679, 6052916179] }]) [cert15679, cert6052916179]

theorem cert6577 : Nat.Prime 6577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 137] }])

theorem cert27741787 : Nat.Prime 27741787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 37, 6577] }]) [cert6577]

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert6053 : Nat.Prime 6053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 89] }])

theorem cert1716509741 : Nat.Prime 1716509741 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 1289, 6053] }]) [cert1289, cert6053]

theorem cert3999999999932762029 : Nat.Prime 3999999999932762029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 27741787, 1716509741] }]) [cert27741787, cert1716509741]

theorem cert15667 : Nat.Prime 15667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 373] }])

theorem cert156671 : Nat.Prime 156671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 15667] }]) [cert15667]

theorem cert313343 : Nat.Prime 313343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 156671] }]) [cert156671]

theorem cert1987 : Nat.Prime 1987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])

theorem cert67559 : Nat.Prime 67559 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 17, 1987] }]) [cert1987]

theorem cert135119 : Nat.Prime 135119 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 67559] }]) [cert67559]

theorem cert270239 : Nat.Prime 270239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 135119] }]) [cert135119]

theorem cert16754819 : Nat.Prime 16754819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 270239] }]) [cert270239]

theorem cert3999999999932761969 : Nat.Prime 3999999999932761969 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 11, 13, 37, 313343, 16754819] }]) [cert313343, cert16754819]

theorem cert2833 : Nat.Prime 2833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59] }])

theorem cert30781 : Nat.Prime 30781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert184687 : Nat.Prime 184687 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 30781] }]) [cert30781]

theorem cert1108123 : Nat.Prime 1108123 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 184687] }]) [cert184687]

theorem cert2801 : Nat.Prime 2801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7] }])

theorem cert1966303 : Nat.Prime 1966303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 2801] }]) [cert2801]

theorem cert111111111109243387 : Nat.Prime 111111111109243387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2833, 1108123, 1966303] }]) [cert2833, cert1108123, cert1966303]

theorem cert3999999999932761933 : Nat.Prime 3999999999932761933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 111111111109243387] }]) [cert111111111109243387]

theorem cert30661 : Nat.Prime 30661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 73] }])

theorem cert3853 : Nat.Prime 3853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107] }])

theorem cert46237 : Nat.Prime 46237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3853] }]) [cert3853]

theorem cert184949 : Nat.Prime 184949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 46237] }]) [cert46237]

theorem cert21743148190061 : Nat.Prime 21743148190061 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 113, 4729, 184949] }]) [cert4729, cert184949]

theorem cert3999999999932761927 : Nat.Prime 3999999999932761927 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 30661, 21743148190061] }]) [cert30661, cert21743148190061]

theorem cert18757 : Nat.Prime 18757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 521] }])

theorem cert112543 : Nat.Prime 112543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 18757] }]) [cert18757]

theorem cert1125431 : Nat.Prime 1125431 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 112543] }]) [cert112543]

theorem cert518237 : Nat.Prime 518237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43, 131] }])

theorem cert19693007 : Nat.Prime 19693007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 518237] }]) [cert518237]

theorem cert3702285317 : Nat.Prime 3702285317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 19693007] }]) [cert19693007]

theorem cert3999999999932761921 : Nat.Prime 3999999999932761921 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 1125431, 3702285317] }]) [cert1125431, cert3702285317]

theorem cert3821 : Nat.Prime 3821 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 191] }])

theorem cert7643 : Nat.Prime 7643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3821] }]) [cert3821]

theorem cert2558321 : Nat.Prime 2558321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 113, 283] }])

theorem cert305343511445249 : Nat.Prime 305343511445249 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 61, 7643, 2558321] }]) [cert7643, cert2558321]

theorem cert3999999999932761901 : Nat.Prime 3999999999932761901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 131, 305343511445249] }]) [cert305343511445249]

theorem cert1831 : Nat.Prime 1831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert266447 : Nat.Prime 266447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 127, 1049] }]) [cert1049]

theorem cert2395209580798061 : Nat.Prime 2395209580798061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 23, 821, 1831, 266447] }]) [cert1831, cert266447]

theorem cert3999999999932761871 : Nat.Prime 3999999999932761871 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 167, 2395209580798061] }]) [cert2395209580798061]

theorem cert7583 : Nat.Prime 7583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 223] }])

theorem cert18445681 : Nat.Prime 18445681 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 11, 17, 137] }])

theorem cert205411103617 : Nat.Prime 205411103617 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 18445681] }]) [cert18445681]

theorem cert3999999999932761849 : Nat.Prime 3999999999932761849 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 107, 7583, 205411103617] }]) [cert7583, cert205411103617]

theorem cert2339 : Nat.Prime 2339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 167] }])

theorem cert12799009 : Nat.Prime 12799009 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19, 2339] }]) [cert2339]

theorem cert406247 : Nat.Prime 406247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 229, 887] }])

theorem cert76374437 : Nat.Prime 76374437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 406247] }]) [cert406247]

theorem cert3999999999932761837 : Nat.Prime 3999999999932761837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 12799009, 76374437] }]) [cert12799009, cert76374437]

theorem cert177763 : Nat.Prime 177763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 43, 53] }])

theorem cert1663 : Nat.Prime 1663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 277] }])

theorem cert119737 : Nat.Prime 119737 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 1663] }]) [cert1663]

theorem cert718423 : Nat.Prime 718423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 119737] }]) [cert119737]

theorem cert5108361109961 : Nat.Prime 5108361109961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 177763, 718423] }]) [cert177763, cert718423]

theorem cert3999999999932761831 : Nat.Prime 3999999999932761831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 43, 607, 5108361109961] }]) [cert5108361109961]

theorem cert7499 : Nat.Prime 7499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 163] }])

theorem cert17497 : Nat.Prime 17497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert10259 : Nat.Prime 10259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 223] }])

theorem cert90730597 : Nat.Prime 90730597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 67, 10259] }]) [cert10259]

theorem cert3999999999932761777 : Nat.Prime 3999999999932761777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 7499, 17497, 90730597] }]) [cert7499, cert17497, cert90730597]

theorem cert45569 : Nat.Prime 45569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89] }])

theorem cert91139 : Nat.Prime 91139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 45569] }]) [cert45569]

theorem cert9421 : Nat.Prime 9421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 157] }])

theorem cert16981 : Nat.Prime 16981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 283] }])

theorem cert3134928907597 : Nat.Prime 3134928907597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 71, 9421, 16981] }]) [cert9421, cert16981]

theorem cert3999999999932761763 : Nat.Prime 3999999999932761763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 91139, 3134928907597] }]) [cert91139, cert3134928907597]

theorem cert2069 : Nat.Prime 2069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47] }])

theorem cert7933 : Nat.Prime 7933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 661] }])

theorem cert22037 : Nat.Prime 22037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 787] }])

theorem cert1598721023154581 : Nat.Prime 1598721023154581 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 17, 2069, 7933, 22037] }]) [cert2069, cert7933, cert22037]

theorem cert3999999999932761663 : Nat.Prime 3999999999932761663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 139, 1598721023154581] }]) [cert1598721023154581]

theorem cert1583 : Nat.Prime 1583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 113] }])

theorem cert1931123 : Nat.Prime 1931123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 89, 571] }])

theorem cert17011 : Nat.Prime 17011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7] }])

theorem cert21808103 : Nat.Prime 21808103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 641, 17011] }]) [cert17011]

theorem cert3999999999932761621 : Nat.Prime 3999999999932761621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1583, 1931123, 21808103] }]) [cert1583, cert1931123, cert21808103]

theorem cert2663 : Nat.Prime 2663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11] }])

theorem cert1759 : Nat.Prime 1759 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 293] }])

theorem cert218117 : Nat.Prime 218117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 1759] }]) [cert1759]

theorem cert785221201 : Nat.Prime 785221201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 218117] }]) [cert218117]

theorem cert13176011752781 : Nat.Prime 13176011752781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 839, 785221201] }]) [cert785221201]

theorem cert3999999999932761543 : Nat.Prime 3999999999932761543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 2663, 13176011752781] }]) [cert2663, cert13176011752781]

theorem cert12959 : Nat.Prime 12959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 19, 31] }])

theorem cert25919 : Nat.Prime 25919 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 12959] }]) [cert12959]

theorem cert51839 : Nat.Prime 51839 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 25919] }]) [cert25919]

theorem cert7237 : Nat.Prime 7237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67] }])

theorem cert130267 : Nat.Prime 130267 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7237] }]) [cert7237]

theorem cert129745933 : Nat.Prime 129745933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 130267] }]) [cert130267]

theorem cert3999999999932761493 : Nat.Prime 3999999999932761493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 157, 947, 51839, 129745933] }]) [cert51839, cert129745933]

theorem cert54877 : Nat.Prime 54877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 269] }])

theorem cert9791 : Nat.Prime 9791 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 89] }])

theorem cert19583 : Nat.Prime 19583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 9791] }]) [cert9791]

theorem cert391661 : Nat.Prime 391661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19583] }]) [cert19583]

theorem cert140989 : Nat.Prime 140989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 379] }])

theorem cert3101759 : Nat.Prime 3101759 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 140989] }]) [cert140989]

theorem cert3999999999932761381 : Nat.Prime 3999999999932761381 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 54877, 391661, 3101759] }]) [cert54877, cert391661, cert3101759]

theorem cert50849 : Nat.Prime 50849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 227] }])

theorem cert8627 : Nat.Prime 8627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 227] }])

theorem cert224303 : Nat.Prime 224303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 8627] }]) [cert8627]

theorem cert48981494717 : Nat.Prime 48981494717 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 709, 224303] }]) [cert224303]

theorem cert3999999999932761199 : Nat.Prime 3999999999932761199 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 11, 73, 50849, 48981494717] }]) [cert50849, cert48981494717]

theorem cert3011 : Nat.Prime 3011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 43] }])

theorem cert19081 : Nat.Prime 19081 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 53] }])

theorem cert4197821 : Nat.Prime 4197821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 19081] }]) [cert19081]

theorem cert8395643 : Nat.Prime 8395643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4197821] }]) [cert4197821]

theorem cert340309681804727 : Nat.Prime 340309681804727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 127, 3011, 8395643] }]) [cert3011, cert8395643]

theorem cert3999999999932761159 : Nat.Prime 3999999999932761159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 653, 340309681804727] }]) [cert340309681804727]

theorem cert14369 : Nat.Prime 14369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 449] }])

theorem cert4177 : Nat.Prime 4177 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29] }])

theorem cert1779403 : Nat.Prime 1779403 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71, 4177] }]) [cert4177]

theorem cert1319 : Nat.Prime 1319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659] }])

theorem cert1862429 : Nat.Prime 1862429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 353, 1319] }]) [cert1319]

theorem cert3724859 : Nat.Prime 3724859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1862429] }]) [cert1862429]

theorem cert3999999999932761147 : Nat.Prime 3999999999932761147 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 14369, 1779403, 3724859] }]) [cert14369, cert1779403, cert3724859]

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert195193 : Nat.Prime 195193 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2711] }]) [cert2711]

theorem cert22409 : Nat.Prime 22409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2801] }]) [cert2801]

theorem cert44819 : Nat.Prime 44819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 22409] }]) [cert22409]

theorem cert45177553 : Nat.Prime 45177553 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 44819] }]) [cert44819]

theorem cert180710213 : Nat.Prime 180710213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 45177553] }]) [cert45177553]

theorem cert7407407407282891 : Nat.Prime 7407407407282891 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 195193, 180710213] }]) [cert195193, cert180710213]

theorem cert3999999999932761141 : Nat.Prime 3999999999932761141 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7407407407282891] }]) [cert7407407407282891]

theorem cert3433 : Nat.Prime 3433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 13] }])

theorem cert20599 : Nat.Prime 20599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3433] }]) [cert3433]

theorem cert205991 : Nat.Prime 205991 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 20599] }]) [cert20599]

theorem cert82856819 : Nat.Prime 82856819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 41, 97, 947] }])

theorem cert52199795971 : Nat.Prime 52199795971 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 82856819] }]) [cert82856819]

theorem cert3999999999932761093 : Nat.Prime 3999999999932761093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 205991, 52199795971] }]) [cert205991, cert52199795971]

theorem cert20681 : Nat.Prime 20681 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 47] }])

theorem cert3759757 : Nat.Prime 3759757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 13, 313] }])

theorem cert15039029 : Nat.Prime 15039029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3759757] }]) [cert3759757]

theorem cert15971448799 : Nat.Prime 15971448799 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 59, 15039029] }]) [cert15039029]

theorem cert3999999999932761091 : Nat.Prime 3999999999932761091 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 173, 20681, 15971448799] }]) [cert20681, cert15971448799]

theorem cert1753 : Nat.Prime 1753 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 73] }])

theorem cert7013 : Nat.Prime 7013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1753] }]) [cert1753]

theorem cert1312139 : Nat.Prime 1312139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 743, 883] }])

theorem cert138170860979 : Nat.Prime 138170860979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 1423, 1312139] }]) [cert1423, cert1312139]

theorem cert3999999999932761057 : Nat.Prime 3999999999932761057 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 43, 7013, 138170860979] }]) [cert7013, cert138170860979]

theorem cert2621 : Nat.Prime 2621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 131] }])

theorem cert260461 : Nat.Prime 260461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1447] }]) [cert1447]

theorem cert45692353383893 : Nat.Prime 45692353383893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 577, 2621, 260461] }]) [cert2621, cert260461]

theorem cert3999999999932761007 : Nat.Prime 3999999999932761007 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 13, 37, 45692353383893] }]) [cert45692353383893]

theorem cert8209 : Nat.Prime 8209 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19] }])

theorem cert33199 : Nat.Prime 33199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 503] }])

theorem cert1951 : Nat.Prime 1951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])

theorem cert4491203 : Nat.Prime 4491203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1151, 1951] }]) [cert1151, cert1951]

theorem cert7338625703 : Nat.Prime 7338625703 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 19, 43, 4491203] }]) [cert4491203]

theorem cert3999999999932760947 : Nat.Prime 3999999999932760947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8209, 33199, 7338625703] }]) [cert8209, cert33199, cert7338625703]

theorem cert3999999999932760853 : Nat.Prime 3999999999932760853 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 53, 131, 149, 102673, 149441] }]) [cert102673, cert149441]

theorem cert4673 : Nat.Prime 4673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 73] }])

theorem cert7949 : Nat.Prime 7949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1987] }]) [cert1987]

theorem cert6581 : Nat.Prime 6581 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7, 47] }])

theorem cert13163 : Nat.Prime 13163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6581] }]) [cert6581]

theorem cert342239 : Nat.Prime 342239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 13163] }]) [cert13163]

theorem cert3999999999932760739 : Nat.Prime 3999999999932760739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 229, 4673, 7949, 342239] }]) [cert4673, cert7949, cert342239]

theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])

theorem cert483869 : Nat.Prime 483869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 1571] }]) [cert1571]

theorem cert156773557 : Nat.Prime 156773557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 483869] }]) [cert483869]

theorem cert3999999999932760617 : Nat.Prime 3999999999932760617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 389, 607, 1039, 156773557] }]) [cert1039, cert156773557]

theorem cert14221 : Nat.Prime 14221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79] }])

theorem cert6803 : Nat.Prime 6803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 179] }])

theorem cert56696203 : Nat.Prime 56696203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 463, 6803] }]) [cert6803]

theorem cert3999999999932760589 : Nat.Prime 3999999999932760589 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 83, 293, 14221, 56696203] }]) [cert14221, cert56696203]

theorem cert4139 : Nat.Prime 4139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2069] }]) [cert2069]

theorem cert1873 : Nat.Prime 1873 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13] }])

theorem cert11239 : Nat.Prime 11239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1873] }]) [cert1873]

theorem cert68927 : Nat.Prime 68927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 13, 241] }])

theorem cert1549341107 : Nat.Prime 1549341107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11239, 68927] }]) [cert11239, cert68927]

theorem cert46480233211 : Nat.Prime 46480233211 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1549341107] }]) [cert1549341107]

theorem cert3999999999932760569 : Nat.Prime 3999999999932760569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 113, 4139, 46480233211] }]) [cert4139, cert46480233211]

theorem cert6113 : Nat.Prime 6113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 191] }])

theorem cert379007 : Nat.Prime 379007 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 31, 6113] }]) [cert6113]

theorem cert350202469 : Nat.Prime 350202469 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 11, 379007] }]) [cert379007]

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert713872751 : Nat.Prime 713872751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 19, 137, 1097] }]) [cert1097]

theorem cert5710982009 : Nat.Prime 5710982009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 713872751] }]) [cert713872751]

theorem cert3999999999932760443 : Nat.Prime 3999999999932760443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 350202469, 5710982009] }]) [cert350202469, cert5710982009]

theorem cert6011 : Nat.Prime 6011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 601] }])

theorem cert30881 : Nat.Prime 30881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 193] }])

theorem cert43451 : Nat.Prime 43451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 79] }])

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert6199 : Nat.Prime 6199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1033] }]) [cert1033]

theorem cert61991 : Nat.Prime 61991 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 6199] }]) [cert6199]

theorem cert123983 : Nat.Prime 123983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 61991] }]) [cert61991]

theorem cert3999999999932760413 : Nat.Prime 3999999999932760413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6011, 30881, 43451, 123983] }]) [cert6011, cert30881, cert43451, cert123983]

theorem cert211049 : Nat.Prime 211049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 31, 37] }])

theorem cert2954687 : Nat.Prime 2954687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 211049] }]) [cert211049]

theorem cert53184367 : Nat.Prime 53184367 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 2954687] }]) [cert2954687]

theorem cert58715541169 : Nat.Prime 58715541169 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 23, 53184367] }]) [cert53184367]

theorem cert7380073800613949 : Nat.Prime 7380073800613949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67, 58715541169] }]) [cert58715541169]

theorem cert3999999999932760359 : Nat.Prime 3999999999932760359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 271, 7380073800613949] }]) [cert7380073800613949]

theorem cert26641 : Nat.Prime 26641 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 37] }])

theorem cert1427 : Nat.Prime 1427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31] }])

theorem cert222613 : Nat.Prime 222613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 1427] }]) [cert1427]

theorem cert17993540318723 : Nat.Prime 17993540318723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 41, 26641, 222613] }]) [cert26641, cert222613]

theorem cert3999999999932760347 : Nat.Prime 3999999999932760347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 2711, 17993540318723] }]) [cert2711, cert17993540318723]

theorem cert17477 : Nat.Prime 17477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 257] }])

theorem cert22901 : Nat.Prime 22901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 229] }])

theorem cert3299 : Nat.Prime 3299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 97] }])

theorem cert138559 : Nat.Prime 138559 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 3299] }]) [cert3299]

theorem cert15518609 : Nat.Prime 15518609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 138559] }]) [cert138559]

theorem cert3999999999932760293 : Nat.Prime 3999999999932760293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 17477, 22901, 15518609] }]) [cert17477, cert22901, cert15518609]

theorem cert16564397 : Nat.Prime 16564397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 167, 181] }])

theorem cert19092487 : Nat.Prime 19092487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 233, 1951] }]) [cert1951]

theorem cert3894867349 : Nat.Prime 3894867349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 19092487] }]) [cert19092487]

theorem cert3999999999932760287 : Nat.Prime 3999999999932760287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 16564397, 3894867349] }]) [cert16564397, cert3894867349]

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert2830963 : Nat.Prime 2830963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 1307] }]) [cert1307]

theorem cert45295409 : Nat.Prime 45295409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2830963] }]) [cert2830963]

theorem cert634135727 : Nat.Prime 634135727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 45295409] }]) [cert45295409]

theorem cert8877900179 : Nat.Prime 8877900179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 634135727] }]) [cert634135727]

theorem cert639208812889 : Nat.Prime 639208812889 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 8877900179] }]) [cert8877900179]

theorem cert4115226337379383 : Nat.Prime 4115226337379383 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 37, 639208812889] }]) [cert639208812889]

theorem cert3999999999932760277 : Nat.Prime 3999999999932760277 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 4115226337379383] }]) [cert4115226337379383]

theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])

theorem cert21023 : Nat.Prime 21023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 457] }])

theorem cert161271217141 : Nat.Prime 161271217141 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 59, 197, 21023] }]) [cert21023]

theorem cert3999999999932760259 : Nat.Prime 3999999999932760259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1069, 1289, 161271217141] }]) [cert1069, cert1289, cert161271217141]

theorem cert552259 : Nat.Prime 552259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 487] }])

theorem cert18461 : Nat.Prime 18461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 71] }])

theorem cert36923 : Nat.Prime 36923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18461] }]) [cert18461]

theorem cert4209223 : Nat.Prime 4209223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 36923] }]) [cert36923]

theorem cert3999999999932760181 : Nat.Prime 3999999999932760181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17, 241, 552259, 4209223] }]) [cert552259, cert4209223]

theorem cert122323 : Nat.Prime 122323 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 29, 37] }])

theorem cert30517 : Nat.Prime 30517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2543] }]) [cert2543]

theorem cert95401 : Nat.Prime 95401 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 53] }])

theorem cert66971503 : Nat.Prime 66971503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 95401] }]) [cert95401]

theorem cert267886013 : Nat.Prime 267886013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 66971503] }]) [cert66971503]

theorem cert16350154917443 : Nat.Prime 16350154917443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 30517, 267886013] }]) [cert30517, cert267886013]

theorem cert3999999999932760179 : Nat.Prime 3999999999932760179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 122323, 16350154917443] }]) [cert122323, cert16350154917443]

theorem cert18773 : Nat.Prime 18773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 19] }])

theorem cert1187 : Nat.Prime 1187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 593] }])

theorem cert315743 : Nat.Prime 315743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 1187] }]) [cert1187]

theorem cert481192333 : Nat.Prime 481192333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 127, 315743] }]) [cert315743]

theorem cert986444282651 : Nat.Prime 986444282651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 481192333] }]) [cert481192333]

theorem cert3999999999932760169 : Nat.Prime 3999999999932760169 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 18773, 986444282651] }]) [cert18773, cert986444282651]

theorem cert3637 : Nat.Prime 3637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert393721 : Nat.Prime 393721 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 193] }])

theorem cert660683 : Nat.Prime 660683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 59, 509] }])

theorem cert520249542887 : Nat.Prime 520249542887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 393721, 660683] }]) [cert393721, cert660683]

theorem cert3999999999932760167 : Nat.Prime 3999999999932760167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 151, 3637, 520249542887] }]) [cert3637, cert520249542887]

end Rolled09Anchors
