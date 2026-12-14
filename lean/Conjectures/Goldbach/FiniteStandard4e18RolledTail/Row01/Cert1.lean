import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row01.Cert0
namespace Rolled01Anchors
theorem cert48259 : Nat.Prime 48259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 383] }])

theorem cert2605987 : Nat.Prime 2605987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 48259] }]) [cert48259]

theorem cert41695793 : Nat.Prime 41695793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2605987] }]) [cert2605987]

theorem cert3999999999865652987 : Nat.Prime 3999999999865652987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 181, 318137, 41695793] }]) [cert318137, cert41695793]

theorem cert4028491 : Nat.Prime 4028491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 2633] }]) [cert2633]

theorem cert24170947 : Nat.Prime 24170947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4028491] }]) [cert4028491]

theorem cert563697857929207 : Nat.Prime 563697857929207 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 11, 13, 353, 24170947] }]) [cert24170947]

theorem cert3999999999865652873 : Nat.Prime 3999999999865652873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 887, 563697857929207] }]) [cert563697857929207]

theorem cert1549 : Nat.Prime 1549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])

theorem cert6197 : Nat.Prime 6197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1549] }]) [cert1549]

theorem cert161123 : Nat.Prime 161123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 6197] }]) [cert6197]

theorem cert322247 : Nat.Prime 322247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 161123] }]) [cert161123]

theorem cert1951 : Nat.Prime 1951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])

theorem cert4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 439] }])

theorem cert2068806433091 : Nat.Prime 2068806433091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 31, 41, 1951, 4391] }]) [cert1951, cert4391]

theorem cert3999999999865652863 : Nat.Prime 3999999999865652863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 322247, 2068806433091] }]) [cert322247, cert2068806433091]

theorem cert8803 : Nat.Prime 8803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163] }])

theorem cert16607 : Nat.Prime 16607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 23] }])

theorem cert8447 : Nat.Prime 8447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 103] }])

theorem cert67577 : Nat.Prime 67577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 8447] }]) [cert8447]

theorem cert3292685135227 : Nat.Prime 3292685135227 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 163, 16607, 67577] }]) [cert16607, cert67577]

theorem cert3999999999865652779 : Nat.Prime 3999999999865652779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 8803, 3292685135227] }]) [cert8803, cert3292685135227]

theorem cert5039 : Nat.Prime 5039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 229] }])

theorem cert222016092607 : Nat.Prime 222016092607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 83, 383, 5039] }]) [cert5039]

theorem cert892060660094927 : Nat.Prime 892060660094927 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 41, 222016092607] }]) [cert222016092607]

theorem cert3999999999865652669 : Nat.Prime 3999999999865652669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 59, 892060660094927] }]) [cert892060660094927]

theorem cert41269 : Nat.Prime 41269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 181] }])

theorem cert420967 : Nat.Prime 420967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 257] }])

theorem cert462337 : Nat.Prime 462337 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 43] }])

theorem cert3999999999865652599 : Nat.Prime 3999999999865652599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 83, 41269, 420967, 462337] }]) [cert41269, cert420967, cert462337]

theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])

theorem cert672641 : Nat.Prime 672641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1051] }]) [cert1051]

theorem cert145643 : Nat.Prime 145643 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 101, 103] }])

theorem cert342552337 : Nat.Prime 342552337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 145643] }]) [cert145643]

theorem cert9591465437 : Nat.Prime 9591465437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 342552337] }]) [cert342552337]

theorem cert1999999999932826271 : Nat.Prime 1999999999932826271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 31, 672641, 9591465437] }]) [cert672641, cert9591465437]

theorem cert3999999999865652543 : Nat.Prime 3999999999865652543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1999999999932826271] }]) [cert1999999999932826271]

theorem cert3067 : Nat.Prime 3067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 73] }])

theorem cert67003 : Nat.Prime 67003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 859] }])

theorem cert268013 : Nat.Prime 268013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67003] }]) [cert67003]

theorem cert35201 : Nat.Prime 35201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11] }])

theorem cert281609 : Nat.Prime 281609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 35201] }]) [cert35201]

theorem cert5632181 : Nat.Prime 5632181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 281609] }]) [cert281609]

theorem cert45057449 : Nat.Prime 45057449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5632181] }]) [cert5632181]

theorem cert3999999999865652533 : Nat.Prime 3999999999865652533 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3067, 268013, 45057449] }]) [cert3067, cert268013, cert45057449]

theorem cert119881 : Nat.Prime 119881 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 37] }])

theorem cert4993 : Nat.Prime 4993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13] }])

theorem cert109847 : Nat.Prime 109847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 4993] }]) [cert4993]

theorem cert27805351417 : Nat.Prime 27805351417 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 53, 199, 109847] }]) [cert109847]

theorem cert3999999999865652401 : Nat.Prime 3999999999865652401 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 119881, 27805351417] }]) [cert119881, cert27805351417]

theorem cert29311 : Nat.Prime 29311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 977] }])

theorem cert35279 : Nat.Prime 35279 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 31, 569] }])

theorem cert22091 : Nat.Prime 22091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47] }])

theorem cert265093 : Nat.Prime 265093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 22091] }]) [cert22091]

theorem cert50897857 : Nat.Prime 50897857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 265093] }]) [cert265093]

theorem cert3591250994207 : Nat.Prime 3591250994207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 35279, 50897857] }]) [cert35279, cert50897857]

theorem cert3999999999865652327 : Nat.Prime 3999999999865652327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29311, 3591250994207] }]) [cert29311, cert3591250994207]

theorem cert7919 : Nat.Prime 7919 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 37, 107] }])

theorem cert1192883 : Nat.Prime 1192883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 349, 1709] }]) [cert1709]

theorem cert381825124080341 : Nat.Prime 381825124080341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 47, 7919, 1192883] }]) [cert7919, cert1192883]

theorem cert3999999999865652317 : Nat.Prime 3999999999865652317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97, 381825124080341] }]) [cert381825124080341]

theorem cert17449 : Nat.Prime 17449 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 727] }])

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert1418147 : Nat.Prime 1418147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373, 1901] }]) [cert1901]

theorem cert36871823 : Nat.Prime 36871823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 1418147] }]) [cert1418147]

theorem cert104199771799 : Nat.Prime 104199771799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 157, 36871823] }]) [cert36871823]

theorem cert3999999999865652201 : Nat.Prime 3999999999865652201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 17449, 104199771799] }]) [cert17449, cert104199771799]

theorem cert3359 : Nat.Prime 3359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 73] }])

theorem cert1551859 : Nat.Prime 1551859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 3359] }]) [cert3359]

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert20189189 : Nat.Prime 20189189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 107, 1097] }]) [cert1097]

theorem cert3999999999865652171 : Nat.Prime 3999999999865652171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 751, 1551859, 20189189] }]) [cert1551859, cert20189189]

theorem cert10079 : Nat.Prime 10079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5039] }]) [cert5039]

theorem cert47501 : Nat.Prime 47501 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19] }])

theorem cert4783 : Nat.Prime 4783 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 797] }])

theorem cert2114087 : Nat.Prime 2114087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 17, 4783] }]) [cert4783]

theorem cert219865049 : Nat.Prime 219865049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 2114087] }]) [cert2114087]

theorem cert3999999999865652099 : Nat.Prime 3999999999865652099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 10079, 47501, 219865049] }]) [cert10079, cert47501, cert219865049]

theorem cert2551 : Nat.Prime 2551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert3767 : Nat.Prime 3767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 269] }])

theorem cert4217 : Nat.Prime 4217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 31] }])

theorem cert4967 : Nat.Prime 4967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 191] }])

theorem cert29803 : Nat.Prime 29803 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 4967] }]) [cert4967]

theorem cert754075507 : Nat.Prime 754075507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4217, 29803] }]) [cert4217, cert29803]

theorem cert3999999999865652089 : Nat.Prime 3999999999865652089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 23, 2551, 3767, 754075507] }]) [cert2551, cert3767, cert754075507]

theorem cert3200191 : Nat.Prime 3200191 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 311] }])

theorem cert2411 : Nat.Prime 2411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 241] }])

theorem cert27529 : Nat.Prime 27529 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 31, 37] }])

theorem cert2920386437 : Nat.Prime 2920386437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2411, 27529] }]) [cert2411, cert27529]

theorem cert3999999999865651877 : Nat.Prime 3999999999865651877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 3200191, 2920386437] }]) [cert3200191, cert2920386437]

theorem cert698729 : Nat.Prime 698729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 167, 523] }])

theorem cert13513 : Nat.Prime 13513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 563] }])

theorem cert2567471 : Nat.Prime 2567471 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 19, 13513] }]) [cert13513]

theorem cert20539769 : Nat.Prime 20539769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2567471] }]) [cert2567471]

theorem cert401848503100829 : Nat.Prime 401848503100829 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 698729, 20539769] }]) [cert698729, cert20539769]

theorem cert3999999999865651867 : Nat.Prime 3999999999865651867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 79, 401848503100829] }]) [cert401848503100829]

theorem cert1223 : Nat.Prime 1223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])

theorem cert2447 : Nat.Prime 2447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1223] }]) [cert1223]

theorem cert2251 : Nat.Prime 2251 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert171077 : Nat.Prime 171077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 2251] }]) [cert2251]

theorem cert1111573 : Nat.Prime 1111573 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 401] }])

theorem cert3999999999865651853 : Nat.Prime 3999999999865651853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 307, 2447, 171077, 1111573] }]) [cert2447, cert171077, cert1111573]

theorem cert1061 : Nat.Prime 1061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53] }])

theorem cert2027 : Nat.Prime 2027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1013] }]) [cert1013]

theorem cert3803 : Nat.Prime 3803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901] }]) [cert1901]

theorem cert7607 : Nat.Prime 7607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3803] }]) [cert3803]

theorem cert39011054171 : Nat.Prime 39011054171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 23, 2027, 7607] }]) [cert2027, cert7607]

theorem cert3999999999865651841 : Nat.Prime 3999999999865651841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 151, 1061, 39011054171] }]) [cert1061, cert39011054171]

theorem cert9001 : Nat.Prime 9001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert64453 : Nat.Prime 64453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 131] }])

theorem cert386719 : Nat.Prime 386719 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 64453] }]) [cert64453]

theorem cert3867191 : Nat.Prime 3867191 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 386719] }]) [cert386719]

theorem cert2096203147169 : Nat.Prime 2096203147169 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 13, 1303, 3867191] }]) [cert1303, cert3867191]

theorem cert3999999999865651829 : Nat.Prime 3999999999865651829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 9001, 2096203147169] }]) [cert9001, cert2096203147169]

theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert103049 : Nat.Prime 103049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1171] }]) [cert1171]

theorem cert11747587 : Nat.Prime 11747587 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 103049] }]) [cert103049]

theorem cert1481 : Nat.Prime 1481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37] }])

theorem cert2963 : Nat.Prime 2963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1481] }]) [cert1481]

theorem cert694888687 : Nat.Prime 694888687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 101, 2963] }]) [cert2963]

theorem cert3999999999865651811 : Nat.Prime 3999999999865651811 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 11747587, 694888687] }]) [cert11747587, cert694888687]

theorem cert156882311 : Nat.Prime 156882311 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 13, 23, 71, 739] }])

theorem cert313764623 : Nat.Prime 313764623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 156882311] }]) [cert156882311]

theorem cert627529247 : Nat.Prime 627529247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 313764623] }]) [cert313764623]

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert10331 : Nat.Prime 10331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1033] }]) [cert1033]

theorem cert20663 : Nat.Prime 20663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 10331] }]) [cert10331]

theorem cert1062367483 : Nat.Prime 1062367483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 19, 41, 20663] }]) [cert20663]

theorem cert3999999999865651807 : Nat.Prime 3999999999865651807 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 627529247, 1062367483] }]) [cert627529247, cert1062367483]

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert23789 : Nat.Prime 23789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 313] }])

theorem cert6311 : Nat.Prime 6311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 631] }])

theorem cert4922581 : Nat.Prime 4922581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 6311] }]) [cert6311]

theorem cert3999999999865651739 : Nat.Prime 3999999999865651739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 37, 1447, 23789, 4922581] }]) [cert1447, cert23789, cert4922581]

theorem cert8053 : Nat.Prime 8053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 61] }])

theorem cert20641 : Nat.Prime 20641 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 43] }])

theorem cert9978891451 : Nat.Prime 9978891451 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 293, 20641] }]) [cert20641]

theorem cert3999999999865651729 : Nat.Prime 3999999999865651729 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 61, 8053, 9978891451] }]) [cert8053, cert9978891451]

theorem cert46769 : Nat.Prime 46769 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 79] }])

theorem cert3367369 : Nat.Prime 3367369 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 46769] }]) [cert46769]

theorem cert172756109 : Nat.Prime 172756109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 37, 577] }])

theorem cert3999999999865651597 : Nat.Prime 3999999999865651597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 191, 3367369, 172756109] }]) [cert3367369, cert172756109]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert5209 : Nat.Prime 5209 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 31] }])

theorem cert659488409 : Nat.Prime 659488409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137, 683, 881] }])

theorem cert3999999999865651591 : Nat.Prime 3999999999865651591 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 37, 1049, 5209, 659488409] }]) [cert1049, cert5209, cert659488409]

theorem cert1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])

theorem cert8923 : Nat.Prime 8923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1487] }]) [cert1487]

theorem cert19861 : Nat.Prime 19861 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 331] }])

theorem cert64507971893 : Nat.Prime 64507971893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 8923, 19861] }]) [cert8923, cert19861]

theorem cert384467512482281 : Nat.Prime 384467512482281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 149, 64507971893] }]) [cert64507971893]

theorem cert222222222214758419 : Nat.Prime 222222222214758419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 384467512482281] }]) [cert384467512482281]

theorem cert3999999999865651543 : Nat.Prime 3999999999865651543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 222222222214758419] }]) [cert222222222214758419]

theorem cert400681 : Nat.Prime 400681 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 53] }])

theorem cert12422360248029973 : Nat.Prime 12422360248029973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 29, 73, 769, 400681] }]) [cert400681]

theorem cert3999999999865651307 : Nat.Prime 3999999999865651307 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 23, 12422360248029973] }]) [cert12422360248029973]

theorem cert3491 : Nat.Prime 3491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 349] }])

theorem cert6983 : Nat.Prime 6983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3491] }]) [cert3491]

theorem cert139661 : Nat.Prime 139661 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 6983] }]) [cert6983]

theorem cert3391 : Nat.Prime 3391 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 113] }])

theorem cert434471 : Nat.Prime 434471 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 23, 1889] }]) [cert1889]

theorem cert8839746967 : Nat.Prime 8839746967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3391, 434471] }]) [cert3391, cert434471]

theorem cert35358987869 : Nat.Prime 35358987869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8839746967] }]) [cert8839746967]

theorem cert3999999999865651291 : Nat.Prime 3999999999865651291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 139661, 35358987869] }]) [cert139661, cert35358987869]

theorem cert18973 : Nat.Prime 18973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 31] }])

theorem cert17906565617 : Nat.Prime 17906565617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 61, 967, 18973] }]) [cert18973]

theorem cert107439393703 : Nat.Prime 107439393703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17906565617] }]) [cert17906565617]

theorem cert3999999999865651277 : Nat.Prime 3999999999865651277 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 67, 73, 173, 107439393703] }]) [cert107439393703]

theorem cert8863 : Nat.Prime 8863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 211] }])

theorem cert1193 : Nat.Prime 1193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149] }])

theorem cert1453 : Nat.Prime 1453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert5813 : Nat.Prime 5813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1453] }]) [cert1453]

theorem cert63687229 : Nat.Prime 63687229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 83, 5813] }]) [cert5813]

theorem cert15043815111007 : Nat.Prime 15043815111007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 1193, 63687229] }]) [cert1193, cert63687229]

theorem cert3999999999865651231 : Nat.Prime 3999999999865651231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 8863, 15043815111007] }]) [cert8863, cert15043815111007]

theorem cert6551 : Nat.Prime 6551 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 131] }])

theorem cert13103 : Nat.Prime 13103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 6551] }]) [cert6551]

theorem cert64621 : Nat.Prime 64621 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 359] }])

theorem cert3659 : Nat.Prime 3659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 59] }])

theorem cert33743299 : Nat.Prime 33743299 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 53, 3659] }]) [cert3659]

theorem cert3999999999865651181 : Nat.Prime 3999999999865651181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13103, 64621, 33743299] }]) [cert13103, cert64621, cert33743299]

theorem cert8443 : Nat.Prime 8443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 67] }])

theorem cert131759 : Nat.Prime 131759 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 53, 113] }])

theorem cert263519 : Nat.Prime 263519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 131759] }]) [cert131759]

theorem cert8887 : Nat.Prime 8887 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1481] }]) [cert1481]

theorem cert2115107 : Nat.Prime 2115107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17, 8887] }]) [cert8887]

theorem cert3999999999865651151 : Nat.Prime 3999999999865651151 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 17, 8443, 263519, 2115107] }]) [cert8443, cert263519, cert2115107]

theorem cert25537 : Nat.Prime 25537 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 19] }])

theorem cert8886877 : Nat.Prime 8886877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 25537] }]) [cert25537]

theorem cert56167 : Nat.Prime 56167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 23, 37] }])

theorem cert224669 : Nat.Prime 224669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 56167] }]) [cert56167]

theorem cert1415414701 : Nat.Prime 1415414701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 224669] }]) [cert224669]

theorem cert3999999999865651087 : Nat.Prime 3999999999865651087 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 53, 8886877, 1415414701] }]) [cert8886877, cert1415414701]

theorem cert14153 : Nat.Prime 14153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 61] }])

theorem cert63311 : Nat.Prime 63311 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 13, 487] }])

theorem cert119233 : Nat.Prime 119233 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 23] }])

theorem cert90585125557 : Nat.Prime 90585125557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 63311, 119233] }]) [cert63311, cert119233]

theorem cert2564102564016443 : Nat.Prime 2564102564016443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 14153, 90585125557] }]) [cert14153, cert90585125557]

theorem cert3999999999865651081 : Nat.Prime 3999999999865651081 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13, 2564102564016443] }]) [cert2564102564016443]

theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])

theorem cert46889 : Nat.Prime 46889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5861] }]) [cert5861]

theorem cert1567405493 : Nat.Prime 1567405493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 137, 46889] }]) [cert46889]

theorem cert3999999999865651043 : Nat.Prime 3999999999865651043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 43, 653, 1567, 1567405493] }]) [cert1567, cert1567405493]

theorem cert1439 : Nat.Prime 1439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 719] }])

theorem cert2879 : Nat.Prime 2879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1439] }]) [cert1439]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert4373 : Nat.Prime 4373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1093] }]) [cert1093]

theorem cert8747 : Nat.Prime 8747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4373] }]) [cert4373]

theorem cert437351 : Nat.Prime 437351 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 8747] }]) [cert8747]

theorem cert108463049 : Nat.Prime 108463049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 437351] }]) [cert437351]

theorem cert63077553850343 : Nat.Prime 63077553850343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 101, 2879, 108463049] }]) [cert2879, cert108463049]

theorem cert3999999999865651003 : Nat.Prime 3999999999865651003 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 271, 63077553850343] }]) [cert63077553850343]

theorem cert3919 : Nat.Prime 3919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 653] }])

theorem cert1217 : Nat.Prime 1217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19] }])

theorem cert7082941 : Nat.Prime 7082941 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 97, 1217] }]) [cert1217]

theorem cert42497647 : Nat.Prime 42497647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7082941] }]) [cert7082941]

theorem cert4681965769991 : Nat.Prime 4681965769991 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 23, 479, 42497647] }]) [cert42497647]

theorem cert3999999999865650923 : Nat.Prime 3999999999865650923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 3919, 4681965769991] }]) [cert3919, cert4681965769991]

theorem cert35087719297067113 : Nat.Prime 35087719297067113 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 53, 163222988059] }]) [cert163222988059]

theorem cert3999999999865650883 : Nat.Prime 3999999999865650883 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 35087719297067113] }]) [cert35087719297067113]

theorem cert12613 : Nat.Prime 12613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1051] }]) [cert1051]

theorem cert3373 : Nat.Prime 3373 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 281] }])

theorem cert4621 : Nat.Prime 4621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 11] }])

theorem cert24003414821 : Nat.Prime 24003414821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11, 3373, 4621] }]) [cert3373, cert4621]

theorem cert3999999999865650877 : Nat.Prime 3999999999865650877 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367, 12613, 24003414821] }]) [cert12613, cert24003414821]

theorem cert17737 : Nat.Prime 17737 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 739] }])

theorem cert10216513 : Nat.Prime 10216513 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17737] }]) [cert17737]

theorem cert1459 : Nat.Prime 1459 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3] }])

theorem cert22362521 : Nat.Prime 22362521 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 727, 769] }])

theorem cert65253836279 : Nat.Prime 65253836279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1459, 22362521] }]) [cert1459, cert22362521]

theorem cert3999999999865650763 : Nat.Prime 3999999999865650763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 10216513, 65253836279] }]) [cert10216513, cert65253836279]

theorem cert1973 : Nat.Prime 1973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])

theorem cert3947 : Nat.Prime 3947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1973] }]) [cert1973]

theorem cert3581 : Nat.Prime 3581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 179] }])

theorem cert1181731 : Nat.Prime 1181731 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 11, 3581] }]) [cert3581]

theorem cert77994247 : Nat.Prime 77994247 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 1181731] }]) [cert1181731]

theorem cert4523666327 : Nat.Prime 4523666327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 29, 77994247] }]) [cert77994247]

theorem cert3999999999865650733 : Nat.Prime 3999999999865650733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 127, 3947, 4523666327] }]) [cert3947, cert4523666327]

theorem cert6079 : Nat.Prime 6079 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert59999 : Nat.Prime 59999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 131, 229] }])

theorem cert31319479 : Nat.Prime 31319479 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 29, 59999] }]) [cert59999]

theorem cert2284693354093 : Nat.Prime 2284693354093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6079, 31319479] }]) [cert6079, cert31319479]

theorem cert3999999999865650727 : Nat.Prime 3999999999865650727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 41, 647, 2284693354093] }]) [cert2284693354093]

theorem cert1583 : Nat.Prime 1583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 113] }])

theorem cert769339 : Nat.Prime 769339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1583] }]) [cert1583]

theorem cert21541493 : Nat.Prime 21541493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 769339] }]) [cert769339]

theorem cert449303 : Nat.Prime 449303 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 67, 479] }])

theorem cert898607 : Nat.Prime 898607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 449303] }]) [cert449303]

theorem cert663171967 : Nat.Prime 663171967 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 41, 898607] }]) [cert898607]

theorem cert46422037691 : Nat.Prime 46422037691 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 663171967] }]) [cert663171967]

theorem cert3999999999865650653 : Nat.Prime 3999999999865650653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21541493, 46422037691] }]) [cert21541493, cert46422037691]

theorem cert29881 : Nat.Prime 29881 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 83] }])

theorem cert5261 : Nat.Prime 5261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 263] }])

theorem cert3514349 : Nat.Prime 3514349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 167, 5261] }]) [cert5261]

theorem cert7028699 : Nat.Prime 7028699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3514349] }]) [cert3514349]

theorem cert168688777 : Nat.Prime 168688777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7028699] }]) [cert7028699]

theorem cert3999999999865650647 : Nat.Prime 3999999999865650647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 619, 641, 29881, 168688777] }]) [cert29881, cert168688777]

theorem cert63857 : Nat.Prime 63857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 307] }])

theorem cert143039681 : Nat.Prime 143039681 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 63857] }]) [cert63857]

end Rolled01Anchors
