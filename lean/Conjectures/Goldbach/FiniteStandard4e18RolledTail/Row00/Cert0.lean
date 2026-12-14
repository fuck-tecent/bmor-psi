import Mathlib.Tactic.Primality
namespace Rolled00Anchors
theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert3803 : Nat.Prime 3803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901] }]) [cert1901]

theorem cert7607 : Nat.Prime 7607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3803] }]) [cert3803]

theorem cert1475759 : Nat.Prime 1475759 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 97, 7607] }]) [cert7607]

theorem cert1301619439 : Nat.Prime 1301619439 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 1475759] }]) [cert1475759]

theorem cert854587 : Nat.Prime 854587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 197, 241] }])

theorem cert1536547427 : Nat.Prime 1536547427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 31, 854587] }]) [cert854587]

theorem cert3999999999857266907 : Nat.Prime 3999999999857266907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1301619439, 1536547427] }]) [cert1301619439, cert1536547427]

theorem cert2423 : Nat.Prime 2423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 173] }])

theorem cert58153 : Nat.Prime 58153 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 2423] }]) [cert2423]

theorem cert10915057 : Nat.Prime 10915057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 229, 331] }])

theorem cert10260153581 : Nat.Prime 10260153581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 10915057] }]) [cert10915057]

theorem cert3999999999857266673 : Nat.Prime 3999999999857266673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 419, 58153, 10260153581] }]) [cert58153, cert10260153581]

theorem cert1236701 : Nat.Prime 1236701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 83, 149] }])

theorem cert3253 : Nat.Prime 3253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 271] }])

theorem cert3583 : Nat.Prime 3583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 199] }])

theorem cert21499 : Nat.Prime 21499 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3583] }]) [cert3583]

theorem cert539068591877 : Nat.Prime 539068591877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 47, 3253, 21499] }]) [cert3253, cert21499]

theorem cert3999999999857266663 : Nat.Prime 3999999999857266663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1236701, 539068591877] }]) [cert1236701, cert539068591877]

theorem cert5477 : Nat.Prime 5477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37] }])

theorem cert1303 : Nat.Prime 1303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert3557 : Nat.Prime 3557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 127] }])

theorem cert18798631177 : Nat.Prime 18798631177 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 1303, 3557] }]) [cert1303, cert3557]

theorem cert3999999999857266651 : Nat.Prime 3999999999857266651 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 37, 5477, 18798631177] }]) [cert5477, cert18798631177]

theorem cert8779 : Nat.Prime 8779 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 11, 19] }])

theorem cert632089 : Nat.Prime 632089 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 8779] }]) [cert8779]

theorem cert6781 : Nat.Prime 6781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 113] }])

theorem cert474671 : Nat.Prime 474671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 6781] }]) [cert6781]

theorem cert48416443 : Nat.Prime 48416443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 474671] }]) [cert474671]

theorem cert3999999999857266609 : Nat.Prime 3999999999857266609 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 389, 632089, 48416443] }]) [cert632089, cert48416443]

theorem cert2287 : Nat.Prime 2287 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 127] }])

theorem cert3375613 : Nat.Prime 3375613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 2287] }]) [cert2287]

theorem cert39831909341153 : Nat.Prime 39831909341153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 109, 199, 3375613] }]) [cert3375613]

theorem cert3999999999857266567 : Nat.Prime 3999999999857266567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 797, 39831909341153] }]) [cert39831909341153]

theorem cert72701 : Nat.Prime 72701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 727] }])

theorem cert1454021 : Nat.Prime 1454021 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 72701] }]) [cert72701]

theorem cert8081448719 : Nat.Prime 8081448719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 397, 1454021] }]) [cert1454021]

theorem cert3999999999857266441 : Nat.Prime 3999999999857266441 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 47, 199, 8081448719] }]) [cert8081448719]

theorem cert2729 : Nat.Prime 2729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31] }])

theorem cert201947 : Nat.Prime 201947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 2729] }]) [cert2729]

theorem cert41601083 : Nat.Prime 41601083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 201947] }]) [cert201947]

theorem cert83202167 : Nat.Prime 83202167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41601083] }]) [cert41601083]

theorem cert36529 : Nat.Prime 36529 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 761] }])

theorem cert375591179 : Nat.Prime 375591179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 97, 36529] }]) [cert36529]

theorem cert124999999995539573 : Nat.Prime 124999999995539573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83202167, 375591179] }]) [cert83202167, cert375591179]

theorem cert3999999999857266337 : Nat.Prime 3999999999857266337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 124999999995539573] }]) [cert124999999995539573]

theorem cert1493 : Nat.Prime 1493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373] }])

theorem cert7867 : Nat.Prime 7867 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 23] }])

theorem cert116021367419 : Nat.Prime 116021367419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 449, 1493, 7867] }]) [cert1493, cert7867]

theorem cert2088384613543 : Nat.Prime 2088384613543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 116021367419] }]) [cert116021367419]

theorem cert3999999999857266309 : Nat.Prime 3999999999857266309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 41, 229, 2088384613543] }]) [cert2088384613543]

theorem cert6679 : Nat.Prime 6679 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 53] }])

theorem cert200371 : Nat.Prime 200371 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 6679] }]) [cert6679]

theorem cert5263813 : Nat.Prime 5263813 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 47, 61] }])

theorem cert54543630307 : Nat.Prime 54543630307 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 157, 5263813] }]) [cert5263813]

theorem cert3999999999857266303 : Nat.Prime 3999999999857266303 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 61, 200371, 54543630307] }]) [cert200371, cert54543630307]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert12157 : Nat.Prime 12157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert1061 : Nat.Prime 1061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53] }])

theorem cert292837 : Nat.Prime 292837 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 23, 1061] }]) [cert1061]

theorem cert295179697 : Nat.Prime 295179697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 292837] }]) [cert292837]

theorem cert3999999999857266289 : Nat.Prime 3999999999857266289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23, 233, 12157, 295179697] }]) [cert12157, cert295179697]

theorem cert2539 : Nat.Prime 2539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])

theorem cert25391 : Nat.Prime 25391 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 2539] }]) [cert2539]

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert45433 : Nat.Prime 45433 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 631] }])

theorem cert278322559 : Nat.Prime 278322559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1021, 45433] }]) [cert1021, cert45433]

theorem cert1211816421887 : Nat.Prime 1211816421887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 311, 278322559] }]) [cert278322559]

theorem cert3999999999857266211 : Nat.Prime 3999999999857266211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 25391, 1211816421887] }]) [cert25391, cert1211816421887]

theorem cert19751 : Nat.Prime 19751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 79] }])

theorem cert39503 : Nat.Prime 39503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19751] }]) [cert19751]

theorem cert216239423 : Nat.Prime 216239423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 23, 39503] }]) [cert39503]

theorem cert114143 : Nat.Prime 114143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 31, 263] }])

theorem cert9249007291 : Nat.Prime 9249007291 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 37, 73, 114143] }]) [cert114143]

theorem cert3999999999857266187 : Nat.Prime 3999999999857266187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 216239423, 9249007291] }]) [cert216239423, cert9249007291]

theorem cert1613 : Nat.Prime 1613 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])

theorem cert134161 : Nat.Prime 134161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13, 43] }])

theorem cert13006607356073 : Nat.Prime 13006607356073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 683, 1613, 134161] }]) [cert1613, cert134161]

theorem cert3999999999857266129 : Nat.Prime 3999999999857266129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 43, 149, 13006607356073] }]) [cert13006607356073]

theorem cert2887 : Nat.Prime 2887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 37] }])

theorem cert1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])

theorem cert99611 : Nat.Prime 99611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 1423] }]) [cert1423]

theorem cert49805501 : Nat.Prime 49805501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 99611] }]) [cert99611]

theorem cert712716719311 : Nat.Prime 712716719311 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 53, 49805501] }]) [cert49805501]

theorem cert37037037035715427 : Nat.Prime 37037037035715427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2887, 712716719311] }]) [cert2887, cert712716719311]

theorem cert3999999999857266117 : Nat.Prime 3999999999857266117 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37037037035715427] }]) [cert37037037035715427]

theorem cert10177 : Nat.Prime 10177 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 53] }])

theorem cert23053 : Nat.Prime 23053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 113] }])

theorem cert11065441 : Nat.Prime 11065441 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 23053] }]) [cert23053]

theorem cert125814064171 : Nat.Prime 125814064171 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 379, 11065441] }]) [cert11065441]

theorem cert3999999999857266109 : Nat.Prime 3999999999857266109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 71, 10177, 125814064171] }]) [cert10177, cert125814064171]

theorem cert103391 : Nat.Prime 103391 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 211] }])

theorem cert5169551 : Nat.Prime 5169551 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103391] }]) [cert103391]

theorem cert11287 : Nat.Prime 11287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 19] }])

theorem cert541777 : Nat.Prime 541777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11287] }]) [cert11287]

theorem cert61762579 : Nat.Prime 61762579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 541777] }]) [cert541777]

theorem cert638569604064059 : Nat.Prime 638569604064059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5169551, 61762579] }]) [cert5169551, cert61762579]

theorem cert7662835248768709 : Nat.Prime 7662835248768709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 638569604064059] }]) [cert638569604064059]

theorem cert3999999999857266099 : Nat.Prime 3999999999857266099 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 7662835248768709] }]) [cert7662835248768709]

theorem cert3109 : Nat.Prime 3109 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 37] }])

theorem cert5981 : Nat.Prime 5981 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 23] }])

theorem cert3539 : Nat.Prime 3539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 61] }])

theorem cert261887 : Nat.Prime 261887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 3539] }]) [cert3539]

theorem cert3999999999857266063 : Nat.Prime 3999999999857266063 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 41, 53, 3109, 5981, 261887] }]) [cert3109, cert5981, cert261887]

theorem cert1609 : Nat.Prime 1609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67] }])

theorem cert550279 : Nat.Prime 550279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 1609] }]) [cert1609]

theorem cert23022572803 : Nat.Prime 23022572803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 367, 550279] }]) [cert550279]

theorem cert83333333330359709 : Nat.Prime 83333333330359709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 661, 23022572803] }]) [cert23022572803]

theorem cert166666666660719419 : Nat.Prime 166666666660719419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83333333330359709] }]) [cert83333333330359709]

theorem cert3999999999857266057 : Nat.Prime 3999999999857266057 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 166666666660719419] }]) [cert166666666660719419]

theorem cert29137 : Nat.Prime 29137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 607] }])

theorem cert9547 : Nat.Prime 9547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 43] }])

theorem cert267317 : Nat.Prime 267317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 9547] }]) [cert9547]

theorem cert1931626226393 : Nat.Prime 1931626226393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 29137, 267317] }]) [cert29137, cert267317]

theorem cert3999999999857266043 : Nat.Prime 3999999999857266043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 43, 199, 1931626226393] }]) [cert1931626226393]

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert29383 : Nat.Prime 29383 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 59, 83] }])

theorem cert4427619490223 : Nat.Prime 4427619490223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 89, 613, 1381, 29383] }]) [cert1381, cert29383]

theorem cert1195457262360211 : Nat.Prime 1195457262360211 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 4427619490223] }]) [cert4427619490223]

theorem cert3999999999857266007 : Nat.Prime 3999999999857266007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 239, 1195457262360211] }]) [cert1195457262360211]

theorem cert474119 : Nat.Prime 474119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 37, 43, 149] }])

theorem cert2309 : Nat.Prime 2309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 577] }])

theorem cert319391 : Nat.Prime 319391 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 19, 41] }])

theorem cert7374738191 : Nat.Prime 7374738191 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 2309, 319391] }]) [cert2309, cert319391]

theorem cert3999999999857265977 : Nat.Prime 3999999999857265977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13, 474119, 7374738191] }]) [cert474119, cert7374738191]

theorem cert5077 : Nat.Prime 5077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])

theorem cert152311 : Nat.Prime 152311 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 5077] }]) [cert5077]

theorem cert223592549 : Nat.Prime 223592549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 367, 152311] }]) [cert152311]

theorem cert3999999999857265809 : Nat.Prime 3999999999857265809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 181, 277, 769, 223592549] }]) [cert223592549]

theorem cert1458533 : Nat.Prime 1458533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 89, 241] }])

theorem cert2113 : Nat.Prime 2113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])

theorem cert457080276307 : Nat.Prime 457080276307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 173, 271, 769, 2113] }]) [cert2113]

theorem cert3999999999857265787 : Nat.Prime 3999999999857265787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1458533, 457080276307] }]) [cert1458533, cert457080276307]

theorem cert178039 : Nat.Prime 178039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 157] }])

theorem cert712157 : Nat.Prime 712157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 178039] }]) [cert178039]

theorem cert1009 : Nat.Prime 1009 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7] }])

theorem cert37583233 : Nat.Prime 37583233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 97, 1009] }]) [cert1009]

theorem cert321181949562973 : Nat.Prime 321181949562973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 712157, 37583233] }]) [cert712157, cert37583233]

theorem cert3999999999857265743 : Nat.Prime 3999999999857265743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 479, 321181949562973] }]) [cert321181949562973]

theorem cert3719 : Nat.Prime 3719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 13] }])

theorem cert11057 : Nat.Prime 11057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 691] }])

theorem cert289837 : Nat.Prime 289837 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 83, 97] }])

theorem cert22027613 : Nat.Prime 22027613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 289837] }]) [cert289837]

theorem cert528662713 : Nat.Prime 528662713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 22027613] }]) [cert22027613]

theorem cert3999999999857265737 : Nat.Prime 3999999999857265737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 3719, 11057, 528662713] }]) [cert3719, cert11057, cert528662713]

theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert7027 : Nat.Prime 7027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1171] }]) [cert1171]

theorem cert2521 : Nat.Prime 2521 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7] }])

theorem cert230273 : Nat.Prime 230273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 257] }])

theorem cert32509021049 : Nat.Prime 32509021049 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 2521, 230273] }]) [cert2521, cert230273]

theorem cert3999999999857265731 : Nat.Prime 3999999999857265731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 103, 7027, 32509021049] }]) [cert7027, cert32509021049]

theorem cert1663 : Nat.Prime 1663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 277] }])

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert39863 : Nat.Prime 39863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 1049] }]) [cert1049]

theorem cert12516983 : Nat.Prime 12516983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 157, 39863] }]) [cert39863]

theorem cert16013521 : Nat.Prime 16013521 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23, 967] }])

theorem cert3999999999857265709 : Nat.Prime 3999999999857265709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1663, 12516983, 16013521] }]) [cert1663, cert12516983, cert16013521]

theorem cert568891 : Nat.Prime 568891 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 43] }])

theorem cert5688911 : Nat.Prime 5688911 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 568891] }]) [cert568891]

theorem cert11377823 : Nat.Prime 11377823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5688911] }]) [cert5688911]

theorem cert22755647 : Nat.Prime 22755647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11377823] }]) [cert11377823]

theorem cert170363 : Nat.Prime 170363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 827] }])

theorem cert1255575311 : Nat.Prime 1255575311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 67, 170363] }]) [cert170363]

theorem cert2511150623 : Nat.Prime 2511150623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1255575311] }]) [cert1255575311]

theorem cert3999999999857265671 : Nat.Prime 3999999999857265671 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 7, 22755647, 2511150623] }]) [cert22755647, cert2511150623]

theorem cert1361 : Nat.Prime 1361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert6373 : Nat.Prime 6373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59] }])

theorem cert8929 : Nat.Prime 8929 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 31] }])

theorem cert341427103 : Nat.Prime 341427103 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6373, 8929] }]) [cert6373, cert8929]

theorem cert2048562619 : Nat.Prime 2048562619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 341427103] }]) [cert341427103]

theorem cert17920825791013 : Nat.Prime 17920825791013 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 2048562619] }]) [cert2048562619]

theorem cert3999999999857265653 : Nat.Prime 3999999999857265653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 1361, 17920825791013] }]) [cert1361, cert17920825791013]

theorem cert12281 : Nat.Prime 12281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 307] }])

theorem cert18301 : Nat.Prime 18301 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 61] }])

theorem cert20441 : Nat.Prime 20441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 73] }])

theorem cert613231 : Nat.Prime 613231 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 20441] }]) [cert20441]

theorem cert3999999999857265643 : Nat.Prime 3999999999857265643 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 691, 12281, 18301, 613231] }]) [cert12281, cert18301, cert613231]

theorem cert3461 : Nat.Prime 3461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173] }])

theorem cert3631 : Nat.Prime 3631 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 11] }])

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]

theorem cert4079 : Nat.Prime 4079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2039] }]) [cert2039]

theorem cert1105196893 : Nat.Prime 1105196893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 337, 4079] }]) [cert4079]

theorem cert26524725433 : Nat.Prime 26524725433 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1105196893] }]) [cert1105196893]

theorem cert3999999999857265637 : Nat.Prime 3999999999857265637 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 3461, 3631, 26524725433] }]) [cert3461, cert3631, cert26524725433]

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert28181 : Nat.Prime 28181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1409] }]) [cert1409]

theorem cert41999 : Nat.Prime 41999 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 23, 83] }])

theorem cert237331 : Nat.Prime 237331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 293] }])

theorem cert2373311 : Nat.Prime 2373311 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 237331] }]) [cert237331]

theorem cert3999999999857265617 : Nat.Prime 3999999999857265617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89, 28181, 41999, 2373311] }]) [cert28181, cert41999, cert2373311]

theorem cert30431 : Nat.Prime 30431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 17, 179] }])

theorem cert871021 : Nat.Prime 871021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1613] }]) [cert1613]

theorem cert2221103551 : Nat.Prime 2221103551 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 871021] }]) [cert871021]

theorem cert3999999999857265581 : Nat.Prime 3999999999857265581 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 269, 30431, 2221103551] }]) [cert30431, cert2221103551]

theorem cert1601 : Nat.Prime 1601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert2030069 : Nat.Prime 2030069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 317, 1601] }]) [cert1601]

theorem cert4060139 : Nat.Prime 4060139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2030069] }]) [cert2030069]

theorem cert682103353 : Nat.Prime 682103353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 4060139] }]) [cert4060139]

theorem cert8185240237 : Nat.Prime 8185240237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 682103353] }]) [cert682103353]

theorem cert3999999999857265553 : Nat.Prime 3999999999857265553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 31, 109, 131, 8185240237] }]) [cert8185240237]

theorem cert3607 : Nat.Prime 3607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 601] }])

theorem cert57713 : Nat.Prime 57713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3607] }]) [cert3607]

theorem cert1439 : Nat.Prime 1439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 719] }])

theorem cert2879 : Nat.Prime 2879 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1439] }]) [cert1439]

theorem cert88807 : Nat.Prime 88807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 41] }])

theorem cert2310282489709 : Nat.Prime 2310282489709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 251, 2879, 88807] }]) [cert2879, cert88807]

theorem cert3999999999857265511 : Nat.Prime 3999999999857265511 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 57713, 2310282489709] }]) [cert57713, cert2310282489709]

theorem cert3259 : Nat.Prime 3259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert13037 : Nat.Prime 13037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3259] }]) [cert3259]

theorem cert182519 : Nat.Prime 182519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 13037] }]) [cert13037]

theorem cert365039 : Nat.Prime 365039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 182519] }]) [cert182519]

theorem cert333645647 : Nat.Prime 333645647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 457, 365039] }]) [cert365039]

theorem cert962901337243 : Nat.Prime 962901337243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 37, 333645647] }]) [cert333645647]

theorem cert69328896281497 : Nat.Prime 69328896281497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 962901337243] }]) [cert962901337243]

theorem cert277315585125989 : Nat.Prime 277315585125989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 69328896281497] }]) [cert69328896281497]

theorem cert3999999999857265337 : Nat.Prime 3999999999857265337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 601, 277315585125989] }]) [cert277315585125989]

theorem cert27647 : Nat.Prime 27647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 601] }])

theorem cert2609 : Nat.Prime 2609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163] }])

theorem cert1205676324091 : Nat.Prime 1205676324091 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 149, 547, 2609] }]) [cert2609]

theorem cert3999999999857265241 : Nat.Prime 3999999999857265241 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 27647, 1205676324091] }]) [cert27647, cert1205676324091]

theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert21821 : Nat.Prime 21821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1091] }]) [cert1091]

theorem cert111738751 : Nat.Prime 111738751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 83, 359] }])

theorem cert4693027543 : Nat.Prime 4693027543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 111738751] }]) [cert111738751]

theorem cert3999999999857265181 : Nat.Prime 3999999999857265181 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 31, 21821, 4693027543] }]) [cert21821, cert4693027543]

theorem cert14533 : Nat.Prime 14533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 173] }])

theorem cert2063687 : Nat.Prime 2063687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 71, 14533] }]) [cert14533]

theorem cert1314479 : Nat.Prime 1314479 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 11, 149, 401] }])

theorem cert10515833 : Nat.Prime 10515833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1314479] }]) [cert1314479]

theorem cert21031667 : Nat.Prime 21031667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10515833] }]) [cert10515833]

theorem cert8333333333035969 : Nat.Prime 8333333333035969 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2063687, 21031667] }]) [cert2063687, cert21031667]

theorem cert3999999999857265121 : Nat.Prime 3999999999857265121 := by
  primality (cert := .witnesses [.lucas { root := 47, primeFactors := [2, 3, 5, 8333333333035969] }]) [cert8333333333035969]

theorem cert14723 : Nat.Prime 14723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 433] }])

theorem cert430709 : Nat.Prime 430709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 47, 79] }])

theorem cert152191886569 : Nat.Prime 152191886569 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 14723, 430709] }]) [cert14723, cert430709]

theorem cert3999999999857265091 : Nat.Prime 3999999999857265091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 311, 313, 152191886569] }]) [cert152191886569]

theorem cert48857 : Nat.Prime 48857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 197] }])

theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])

theorem cert33088733 : Nat.Prime 33088733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 431, 1129] }]) [cert1129]

theorem cert974661719249 : Nat.Prime 974661719249 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 263, 33088733] }]) [cert33088733]

theorem cert3999999999857265013 : Nat.Prime 3999999999857265013 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 48857, 974661719249] }]) [cert48857, cert974661719249]

theorem cert24421 : Nat.Prime 24421 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 37] }])

theorem cert2267 : Nat.Prime 2267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 103] }])

theorem cert21407 : Nat.Prime 21407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 139] }])

theorem cert15917731433 : Nat.Prime 15917731433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 2267, 21407] }]) [cert2267, cert21407]

theorem cert3999999999857264971 : Nat.Prime 3999999999857264971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 24421, 15917731433] }]) [cert24421, cert15917731433]

theorem cert23669 : Nat.Prime 23669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 97] }])

theorem cert6079 : Nat.Prime 6079 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert43659379 : Nat.Prime 43659379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 6079] }]) [cert6079]

theorem cert21124677847909 : Nat.Prime 21124677847909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 661, 43659379] }]) [cert43659379]

theorem cert3999999999857264969 : Nat.Prime 3999999999857264969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23669, 21124677847909] }]) [cert23669, cert21124677847909]

theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])

theorem cert7213 : Nat.Prime 7213 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 601] }])

theorem cert216679 : Nat.Prime 216679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 67] }])

theorem cert866717 : Nat.Prime 866717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 216679] }]) [cert216679]

theorem cert12503259443 : Nat.Prime 12503259443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7213, 866717] }]) [cert7213, cert866717]

theorem cert3999999999857264941 : Nat.Prime 3999999999857264941 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 1499, 3557, 12503259443] }]) [cert1499, cert3557, cert12503259443]

end Rolled00Anchors
