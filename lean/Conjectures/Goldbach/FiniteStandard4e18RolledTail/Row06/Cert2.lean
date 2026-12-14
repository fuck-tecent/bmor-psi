import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row06.Cert1
namespace Rolled06Anchors
theorem cert1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])

theorem cert20107 : Nat.Prime 20107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1117] }]) [cert1117]

theorem cert80429 : Nat.Prime 80429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 20107] }]) [cert20107]

theorem cert1038660107 : Nat.Prime 1038660107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 587, 80429] }]) [cert80429]

theorem cert3999999999907594649 : Nat.Prime 3999999999907594649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 4657, 14767, 1038660107] }]) [cert4657, cert14767, cert1038660107]

theorem cert14071 : Nat.Prime 14071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 67] }])

theorem cert38821 : Nat.Prime 38821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 647] }])

theorem cert388211 : Nat.Prime 388211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 38821] }]) [cert38821]

theorem cert422373569 : Nat.Prime 422373569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 388211] }]) [cert388211]

theorem cert5913229967 : Nat.Prime 5913229967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 422373569] }]) [cert422373569]

theorem cert3999999999907594619 : Nat.Prime 3999999999907594619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43, 14071, 5913229967] }]) [cert14071, cert5913229967]

theorem cert6577 : Nat.Prime 6577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 137] }])

theorem cert9891809 : Nat.Prime 9891809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47, 6577] }]) [cert6577]

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert26972717 : Nat.Prime 26972717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2437, 2767] }]) [cert2437, cert2767]

theorem cert3999999999907594577 : Nat.Prime 3999999999907594577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 937, 9891809, 26972717] }]) [cert9891809, cert26972717]

theorem cert46351 : Nat.Prime 46351 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 103] }])

theorem cert114532609 : Nat.Prime 114532609 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 19, 47, 167] }])

theorem cert8017282631 : Nat.Prime 8017282631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 114532609] }]) [cert114532609]

theorem cert16034565263 : Nat.Prime 16034565263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 8017282631] }]) [cert8017282631]

theorem cert3999999999907594567 : Nat.Prime 3999999999907594567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 23, 46351, 16034565263] }]) [cert46351, cert16034565263]

theorem cert386723 : Nat.Prime 386723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 1201] }]) [cert1201]

theorem cert27127 : Nat.Prime 27127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 137] }])

theorem cert47446425097 : Nat.Prime 47446425097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 29, 359, 27127] }]) [cert27127]

theorem cert3999999999907594559 : Nat.Prime 3999999999907594559 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 109, 386723, 47446425097] }]) [cert386723, cert47446425097]

theorem cert28568651 : Nat.Prime 28568651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 127, 409] }])

theorem cert5407 : Nat.Prime 5407 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 53] }])

theorem cert32443 : Nat.Prime 32443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5407] }]) [cert5407]

theorem cert31534597 : Nat.Prime 31534597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 32443] }]) [cert32443]

theorem cert189207583 : Nat.Prime 189207583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31534597] }]) [cert31534597]

theorem cert3999999999907594421 : Nat.Prime 3999999999907594421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37, 28568651, 189207583] }]) [cert28568651, cert189207583]

theorem cert2749 : Nat.Prime 2749 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 229] }])

theorem cert930071 : Nat.Prime 930071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17, 5471] }]) [cert5471]

theorem cert42754227323239 : Nat.Prime 42754227323239 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 929, 2749, 930071] }]) [cert2749, cert930071]

theorem cert3999999999907594363 : Nat.Prime 3999999999907594363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 503, 42754227323239] }]) [cert42754227323239]

theorem cert1217 : Nat.Prime 1217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19] }])

theorem cert1249 : Nat.Prime 1249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13] }])

theorem cert2347 : Nat.Prime 2347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])

theorem cert3999999999907594273 : Nat.Prime 3999999999907594273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 479, 659, 1217, 1249, 2347] }]) [cert1217, cert1249, cert2347]

theorem cert95257 : Nat.Prime 95257 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7] }])

theorem cert7901 : Nat.Prime 7901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 79] }])

theorem cert15803 : Nat.Prime 15803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7901] }]) [cert7901]

theorem cert10904071 : Nat.Prime 10904071 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 23, 15803] }]) [cert15803]

theorem cert1499702309057 : Nat.Prime 1499702309057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 307, 10904071] }]) [cert10904071]

theorem cert285714285707685299 : Nat.Prime 285714285707685299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 95257, 1499702309057] }]) [cert95257, cert1499702309057]

theorem cert3999999999907594187 : Nat.Prime 3999999999907594187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 285714285707685299] }]) [cert285714285707685299]

theorem cert2339 : Nat.Prime 2339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 167] }])

theorem cert18713 : Nat.Prime 18713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2339] }]) [cert2339]

theorem cert6823 : Nat.Prime 6823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 379] }])

theorem cert301617539 : Nat.Prime 301617539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31, 6823] }]) [cert6823]

theorem cert3619410469 : Nat.Prime 3619410469 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 301617539] }]) [cert301617539]

theorem cert3999999999907594027 : Nat.Prime 3999999999907594027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 193, 18713, 3619410469] }]) [cert18713, cert3619410469]

theorem cert4987 : Nat.Prime 4987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 277] }])

theorem cert8663 : Nat.Prime 8663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 61, 71] }])

theorem cert17327 : Nat.Prime 17327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 8663] }]) [cert8663]

theorem cert529307 : Nat.Prime 529307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 383, 691] }])

theorem cert2893192063 : Nat.Prime 2893192063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 911, 529307] }]) [cert529307]

theorem cert11572768253 : Nat.Prime 11572768253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2893192063] }]) [cert2893192063]

theorem cert3999999999907593989 : Nat.Prime 3999999999907593989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4987, 17327, 11572768253] }]) [cert4987, cert17327, cert11572768253]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert12589 : Nat.Prime 12589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1049] }]) [cert1049]

theorem cert3371 : Nat.Prime 3371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 337] }])

theorem cert39226877471 : Nat.Prime 39226877471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 59, 163, 3371] }]) [cert3371]

theorem cert3999999999907593901 : Nat.Prime 3999999999907593901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 12589, 39226877471] }]) [cert12589, cert39226877471]

theorem cert264113 : Nat.Prime 264113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 971] }])

theorem cert254076707 : Nat.Prime 254076707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 37, 264113] }]) [cert264113]

theorem cert871080139352699 : Nat.Prime 871080139352699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 31, 457, 254076707] }]) [cert254076707]

theorem cert3999999999907593809 : Nat.Prime 3999999999907593809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 41, 871080139352699] }]) [cert871080139352699]

theorem cert7621 : Nat.Prime 7621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 127] }])

theorem cert2897 : Nat.Prime 2897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 181] }])

theorem cert3490051 : Nat.Prime 3490051 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 53, 439] }])

theorem cert1273945396123 : Nat.Prime 1273945396123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 2897, 3490051] }]) [cert2897, cert3490051]

theorem cert3999999999907593797 : Nat.Prime 3999999999907593797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 7621, 1273945396123] }]) [cert7621, cert1273945396123]

theorem cert34182751 : Nat.Prime 34182751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 17, 383] }])

theorem cert58450591 : Nat.Prime 58450591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 17, 23, 151] }])

theorem cert3999999999907593683 : Nat.Prime 3999999999907593683 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13, 34182751, 58450591] }]) [cert34182751, cert58450591]

theorem cert6271 : Nat.Prime 6271 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11, 19] }])

theorem cert978277 : Nat.Prime 978277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 6271] }]) [cert6271]

theorem cert3913109 : Nat.Prime 3913109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 978277] }]) [cert978277]

theorem cert2953 : Nat.Prime 2953 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 41] }])

theorem cert28703 : Nat.Prime 28703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 127] }])

theorem cert2542798771 : Nat.Prime 2542798771 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 2953, 28703] }]) [cert2953, cert28703]

theorem cert3999999999907593679 : Nat.Prime 3999999999907593679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 67, 3913109, 2542798771] }]) [cert3913109, cert2542798771]

theorem cert31393777 : Nat.Prime 31393777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 29, 1187] }]) [cert1187]

theorem cert502300433 : Nat.Prime 502300433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31393777] }]) [cert31393777]

theorem cert1139601139574813 : Nat.Prime 1139601139574813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 577, 983, 502300433] }]) [cert502300433]

theorem cert3999999999907593631 : Nat.Prime 3999999999907593631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 1139601139574813] }]) [cert1139601139574813]

theorem cert17477 : Nat.Prime 17477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 257] }])

theorem cert18061 : Nat.Prime 18061 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 43] }])

theorem cert2617 : Nat.Prime 2617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 109] }])

theorem cert340211 : Nat.Prime 340211 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 2617] }]) [cert2617]

theorem cert198002803 : Nat.Prime 198002803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97, 340211] }]) [cert340211]

theorem cert3168044849 : Nat.Prime 3168044849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 198002803] }]) [cert198002803]

theorem cert3999999999907593413 : Nat.Prime 3999999999907593413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17477, 18061, 3168044849] }]) [cert17477, cert18061, cert3168044849]

theorem cert1266371 : Nat.Prime 1266371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 79, 229] }])

theorem cert5059 : Nat.Prime 5059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 281] }])

theorem cert50591 : Nat.Prime 50591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 5059] }]) [cert5059]

theorem cert607093 : Nat.Prime 607093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 50591] }]) [cert50591]

theorem cert22243887521 : Nat.Prime 22243887521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 229, 607093] }]) [cert607093]

theorem cert3999999999907593323 : Nat.Prime 3999999999907593323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 1266371, 22243887521] }]) [cert1266371, cert22243887521]

theorem cert42643 : Nat.Prime 42643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 103] }])

theorem cert255859 : Nat.Prime 255859 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 42643] }]) [cert42643]

theorem cert6073 : Nat.Prime 6073 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 23] }])

theorem cert58189 : Nat.Prime 58189 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 373] }])

theorem cert7816805349641 : Nat.Prime 7816805349641 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 79, 6073, 58189] }]) [cert6073, cert58189]

theorem cert3999999999907593239 : Nat.Prime 3999999999907593239 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 255859, 7816805349641] }]) [cert255859, cert7816805349641]

theorem cert2719 : Nat.Prime 2719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151] }])

theorem cert141241 : Nat.Prime 141241 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 11, 107] }])

theorem cert36440179 : Nat.Prime 36440179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 141241] }]) [cert141241]

theorem cert1020325013 : Nat.Prime 1020325013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 36440179] }]) [cert36440179]

theorem cert16645582262083 : Nat.Prime 16645582262083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2719, 1020325013] }]) [cert2719, cert1020325013]

theorem cert3999999999907593233 : Nat.Prime 3999999999907593233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 653, 16645582262083] }]) [cert16645582262083]

theorem cert1283 : Nat.Prime 1283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 641] }])

theorem cert1427 : Nat.Prime 1427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31] }])

theorem cert18541 : Nat.Prime 18541 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 103] }])

theorem cert29458879 : Nat.Prime 29458879 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 881, 5573] }]) [cert5573]

theorem cert3999999999907593197 : Nat.Prime 3999999999907593197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1283, 1427, 18541, 29458879] }]) [cert1283, cert1427, cert18541, cert29458879]

theorem cert6803 : Nat.Prime 6803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 179] }])

theorem cert18373814521 : Nat.Prime 18373814521 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 71, 317, 6803] }]) [cert6803]

theorem cert293981032337 : Nat.Prime 293981032337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 18373814521] }]) [cert18373814521]

theorem cert172860847014157 : Nat.Prime 172860847014157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 293981032337] }]) [cert293981032337]

theorem cert3999999999907592981 : Nat.Prime 3999999999907592981 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 89, 172860847014157] }]) [cert172860847014157]

theorem cert19301 : Nat.Prime 19301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])

theorem cert38603 : Nat.Prime 38603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19301] }]) [cert19301]

theorem cert36677058499061 : Nat.Prime 36677058499061 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 29, 101, 331, 38603] }]) [cert38603]

theorem cert15037593984615011 : Nat.Prime 15037593984615011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 36677058499061] }]) [cert36677058499061]

theorem cert3999999999907592927 : Nat.Prime 3999999999907592927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 15037593984615011] }]) [cert15037593984615011]

theorem cert21001 : Nat.Prime 21001 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7] }])

theorem cert3631 : Nat.Prime 3631 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 11] }])

theorem cert2444142293 : Nat.Prime 2444142293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 19, 521, 3631] }]) [cert3631]

theorem cert999999999976898227 : Nat.Prime 999999999976898227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 191, 21001, 2444142293] }]) [cert21001, cert2444142293]

theorem cert3999999999907592909 : Nat.Prime 3999999999907592909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999976898227] }]) [cert999999999976898227]

theorem cert26387 : Nat.Prime 26387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 167] }])

theorem cert162966113 : Nat.Prime 162966113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 193, 26387] }]) [cert26387]

theorem cert37727307023953 : Nat.Prime 37727307023953 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 13, 53, 162966113] }]) [cert162966113]

theorem cert3999999999907592873 : Nat.Prime 3999999999907592873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 457, 37727307023953] }]) [cert37727307023953]

theorem cert1399 : Nat.Prime 1399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 233] }])

theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])

theorem cert2999 : Nat.Prime 2999 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 1499] }]) [cert1499]

theorem cert59981 : Nat.Prime 59981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2999] }]) [cert2999]

theorem cert35573269 : Nat.Prime 35573269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 929, 3191] }]) [cert3191]

theorem cert3999999999907592741 : Nat.Prime 3999999999907592741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 67, 1399, 59981, 35573269] }]) [cert1399, cert59981, cert35573269]

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert42989 : Nat.Prime 42989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 977] }])

theorem cert4672897196153729 : Nat.Prime 4672897196153729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 277, 1051, 2917, 42989] }]) [cert1051, cert2917, cert42989]

theorem cert9345794392307459 : Nat.Prime 9345794392307459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4672897196153729] }]) [cert4672897196153729]

theorem cert3999999999907592453 : Nat.Prime 3999999999907592453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 9345794392307459] }]) [cert9345794392307459]

theorem cert8647 : Nat.Prime 8647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 131] }])

theorem cert67120400573 : Nat.Prime 67120400573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 59, 1061, 8647] }]) [cert1061, cert8647]

theorem cert3225806451538381 : Nat.Prime 3225806451538381 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 89, 67120400573] }]) [cert67120400573]

theorem cert3999999999907592441 : Nat.Prime 3999999999907592441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 31, 3225806451538381] }]) [cert3225806451538381]

theorem cert77527 : Nat.Prime 77527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 73] }])

theorem cert478999 : Nat.Prime 478999 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 23, 89] }])

theorem cert4789991 : Nat.Prime 4789991 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 478999] }]) [cert478999]

theorem cert296340198541087 : Nat.Prime 296340198541087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 19, 77527, 4789991] }]) [cert77527, cert4789991]

theorem cert3999999999907592327 : Nat.Prime 3999999999907592327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 397, 296340198541087] }]) [cert296340198541087]

end Rolled06Anchors
