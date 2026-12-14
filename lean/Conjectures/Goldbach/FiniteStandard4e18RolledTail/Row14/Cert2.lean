import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row14.Cert1
namespace Rolled14Anchors
theorem cert1721809 : Nat.Prime 1721809 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 1087] }]) [cert1087]

theorem cert5833488893 : Nat.Prime 5833488893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 1721809] }]) [cert1721809]

theorem cert22727272727129 : Nat.Prime 22727272727129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 487, 5833488893] }]) [cert5833488893]

theorem cert24999999999841901 : Nat.Prime 24999999999841901 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 22727272727129] }]) [cert22727272727129]

theorem cert1999999999987352081 : Nat.Prime 1999999999987352081 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 24999999999841901] }]) [cert24999999999841901]

theorem cert3999999999974704163 : Nat.Prime 3999999999974704163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1999999999987352081] }]) [cert1999999999987352081]

theorem cert1483 : Nat.Prime 1483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19] }])

theorem cert13691 : Nat.Prime 13691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37] }])

theorem cert355967 : Nat.Prime 355967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 13691] }]) [cert13691]

theorem cert79993600511453 : Nat.Prime 79993600511453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 881, 1483, 355967] }]) [cert1483, cert355967]

theorem cert479961603068719 : Nat.Prime 479961603068719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79993600511453] }]) [cert79993600511453]

theorem cert3999999999974704147 : Nat.Prime 3999999999974704147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 463, 479961603068719] }]) [cert479961603068719]

theorem cert5393 : Nat.Prime 5393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 337] }])

theorem cert314879 : Nat.Prime 314879 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 313, 503] }])

theorem cert6297581 : Nat.Prime 6297581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 314879] }]) [cert314879]

theorem cert37785487 : Nat.Prime 37785487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6297581] }]) [cert6297581]

theorem cert46022723167 : Nat.Prime 46022723167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 29, 37785487] }]) [cert37785487]

theorem cert370851103279687 : Nat.Prime 370851103279687 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 79, 46022723167] }]) [cert46022723167]

theorem cert3999999999974703983 : Nat.Prime 3999999999974703983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5393, 370851103279687] }]) [cert5393, cert370851103279687]

theorem cert283799 : Nat.Prime 283799 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 17, 491] }])

theorem cert14737 : Nat.Prime 14737 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 307] }])

theorem cert90349245913 : Nat.Prime 90349245913 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 467, 547, 14737] }]) [cert14737]

theorem cert3999999999974703973 : Nat.Prime 3999999999974703973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 283799, 90349245913] }]) [cert283799, cert90349245913]

theorem cert1319 : Nat.Prime 1319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659] }])

theorem cert131899 : Nat.Prime 131899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19, 89] }])

theorem cert30431 : Nat.Prime 30431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 17, 179] }])

theorem cert62140103 : Nat.Prime 62140103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1021, 30431] }]) [cert1021, cert30431]

theorem cert3999999999974703911 : Nat.Prime 3999999999974703911 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 37, 1319, 131899, 62140103] }]) [cert1319, cert131899, cert62140103]

theorem cert2963 : Nat.Prime 2963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1481] }]) [cert1481]

theorem cert788159 : Nat.Prime 788159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 19, 2963] }]) [cert2963]

theorem cert83663 : Nat.Prime 83663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 709] }])

theorem cert138211277 : Nat.Prime 138211277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 59, 83663] }]) [cert83663]

theorem cert28195100509 : Nat.Prime 28195100509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 138211277] }]) [cert138211277]

theorem cert2537559045811 : Nat.Prime 2537559045811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 28195100509] }]) [cert28195100509]

theorem cert3999999999974703899 : Nat.Prime 3999999999974703899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 788159, 2537559045811] }]) [cert788159, cert2537559045811]

theorem cert1210717 : Nat.Prime 1210717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 199] }])

theorem cert3187 : Nat.Prime 3187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59] }])

theorem cert57367 : Nat.Prime 57367 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3187] }]) [cert3187]

theorem cert8834519 : Nat.Prime 8834519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 11, 57367] }]) [cert57367]

theorem cert91772983373 : Nat.Prime 91772983373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 53, 8834519] }]) [cert8834519]

theorem cert3999999999974703877 : Nat.Prime 3999999999974703877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1210717, 91772983373] }]) [cert1210717, cert91772983373]

theorem cert4861311971 : Nat.Prime 4861311971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 37, 739, 773] }])

theorem cert126394111247 : Nat.Prime 126394111247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 4861311971] }]) [cert4861311971]

theorem cert3999999999974703869 : Nat.Prime 3999999999974703869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 61, 907, 126394111247] }]) [cert126394111247]

theorem cert8971 : Nat.Prime 8971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 23] }])

theorem cert141101 : Nat.Prime 141101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 83] }])

theorem cert1356852103112179 : Nat.Prime 1356852103112179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 31, 113, 8971, 141101] }]) [cert8971, cert141101]

theorem cert29850746268467939 : Nat.Prime 29850746268467939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1356852103112179] }]) [cert1356852103112179]

theorem cert3999999999974703827 : Nat.Prime 3999999999974703827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 29850746268467939] }]) [cert29850746268467939]

theorem cert6287 : Nat.Prime 6287 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 449] }])

theorem cert2719 : Nat.Prime 2719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151] }])

theorem cert435041 : Nat.Prime 435041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 2719] }]) [cert2719]

theorem cert111035514431 : Nat.Prime 111035514431 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 25523, 435041] }]) [cert25523, cert435041]

theorem cert3999999999974703811 : Nat.Prime 3999999999974703811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 191, 6287, 111035514431] }]) [cert6287, cert111035514431]

theorem cert20593 : Nat.Prime 20593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 13] }])

theorem cert4036229 : Nat.Prime 4036229 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 20593] }]) [cert20593]

theorem cert1279 : Nat.Prime 1279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71] }])

theorem cert252812257 : Nat.Prime 252812257 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 71, 1279] }]) [cert1279]

theorem cert3999999999974703761 : Nat.Prime 3999999999974703761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 4036229, 252812257] }]) [cert4036229, cert252812257]

theorem cert143291123 : Nat.Prime 143291123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 19, 431, 673] }])

theorem cert24169 : Nat.Prime 24169 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 19, 53] }])

theorem cert11166079 : Nat.Prime 11166079 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 11, 24169] }]) [cert24169]

theorem cert2791519751 : Nat.Prime 2791519751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11166079] }]) [cert11166079]

theorem cert3999999999974703731 : Nat.Prime 3999999999974703731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 143291123, 2791519751] }]) [cert143291123, cert2791519751]

theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert3449 : Nat.Prime 3449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 431] }])

theorem cert6899 : Nat.Prime 6899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3449] }]) [cert3449]

theorem cert9973 : Nat.Prime 9973 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 277] }])

theorem cert159569 : Nat.Prime 159569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 9973] }]) [cert9973]

theorem cert263607989 : Nat.Prime 263607989 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 59, 159569] }]) [cert159569]

theorem cert66429213229 : Nat.Prime 66429213229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 263607989] }]) [cert263607989]

theorem cert265716852917 : Nat.Prime 265716852917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 66429213229] }]) [cert66429213229]

theorem cert3999999999974703707 : Nat.Prime 3999999999974703707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1091, 6899, 265716852917] }]) [cert1091, cert6899, cert265716852917]

theorem cert121591 : Nat.Prime 121591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 193] }])

theorem cert9041 : Nat.Prime 9041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 113] }])

theorem cert162739 : Nat.Prime 162739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 9041] }]) [cert9041]

theorem cert3999999999974703679 : Nat.Prime 3999999999974703679 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 109, 197, 523, 121591, 162739] }]) [cert121591, cert162739]

theorem cert295153 : Nat.Prime 295153 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 13, 43] }])

theorem cert1708935871 : Nat.Prime 1708935871 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 193, 295153] }]) [cert295153]

theorem cert145085237576159 : Nat.Prime 145085237576159 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 17, 227, 1708935871] }]) [cert1708935871]

theorem cert3999999999974703631 : Nat.Prime 3999999999974703631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 919, 145085237576159] }]) [cert145085237576159]

theorem cert7561 : Nat.Prime 7561 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7] }])

theorem cert816589 : Nat.Prime 816589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7561] }]) [cert7561]

theorem cert34337 : Nat.Prime 34337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 37] }])

theorem cert1030111 : Nat.Prime 1030111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 34337] }]) [cert34337]

theorem cert2206497763 : Nat.Prime 2206497763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 1030111] }]) [cert1030111]

theorem cert666666666662450591 : Nat.Prime 666666666662450591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 37, 816589, 2206497763] }]) [cert816589, cert2206497763]

theorem cert3999999999974703547 : Nat.Prime 3999999999974703547 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 666666666662450591] }]) [cert666666666662450591]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])

theorem cert85853 : Nat.Prime 85853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 127] }])

theorem cert171707 : Nat.Prime 171707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 85853] }]) [cert85853]

theorem cert41537640371 : Nat.Prime 41537640371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 1423, 171707] }]) [cert1423, cert171707]

theorem cert56075814500851 : Nat.Prime 56075814500851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 41537640371] }]) [cert41537640371]

theorem cert3999999999974703533 : Nat.Prime 3999999999974703533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1049, 56075814500851] }]) [cert1049, cert56075814500851]

theorem cert1913 : Nat.Prime 1913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])

theorem cert278363 : Nat.Prime 278363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 59, 337] }])

theorem cert41269 : Nat.Prime 41269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 181] }])

theorem cert312984097 : Nat.Prime 312984097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 79, 41269] }]) [cert41269]

theorem cert3999999999974703433 : Nat.Prime 3999999999974703433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1913, 278363, 312984097] }]) [cert1913, cert278363, cert312984097]

theorem cert2677 : Nat.Prime 2677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])

theorem cert5471 : Nat.Prime 5471 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 547] }])

theorem cert35407 : Nat.Prime 35407 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 281] }])

theorem cert37743863 : Nat.Prime 37743863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 41, 35407] }]) [cert35407]

theorem cert3999999999974703157 : Nat.Prime 3999999999974703157 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 2677, 5471, 37743863] }]) [cert2677, cert5471, cert37743863]

theorem cert11617 : Nat.Prime 11617 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert6209017 : Nat.Prime 6209017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 29, 811] }])

theorem cert15651044315833 : Nat.Prime 15651044315833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 127, 827, 6209017] }]) [cert6209017]

theorem cert3999999999974703143 : Nat.Prime 3999999999974703143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 11617, 15651044315833] }]) [cert11617, cert15651044315833]

theorem cert3999999999974703121 : Nat.Prime 3999999999974703121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 5042437, 100160003] }]) [cert5042437, cert100160003]

theorem cert20219 : Nat.Prime 20219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 919] }])

theorem cert1249 : Nat.Prime 1249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13] }])

theorem cert12119 : Nat.Prime 12119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 73, 83] }])

theorem cert24239 : Nat.Prime 24239 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 12119] }]) [cert12119]

theorem cert48479 : Nat.Prime 48479 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 24239] }]) [cert24239]

theorem cert1574307047 : Nat.Prime 1574307047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 1249, 48479] }]) [cert1249, cert48479]

theorem cert88161194633 : Nat.Prime 88161194633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1574307047] }]) [cert1574307047]

theorem cert3999999999974702989 : Nat.Prime 3999999999974702989 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 17, 20219, 88161194633] }]) [cert20219, cert88161194633]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert3023 : Nat.Prime 3023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1511] }]) [cert1511]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert12157 : Nat.Prime 12157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert3581 : Nat.Prime 3581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 179] }])

theorem cert9389383 : Nat.Prime 9389383 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 23, 3581] }]) [cert3581]

theorem cert1183062259 : Nat.Prime 1183062259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 9389383] }]) [cert9389383]

theorem cert3999999999974702909 : Nat.Prime 3999999999974702909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 3023, 12157, 1183062259] }]) [cert3023, cert12157, cert1183062259]

theorem cert2971 : Nat.Prime 2971 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 11] }])

theorem cert59417 : Nat.Prime 59417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1061] }]) [cert1061]

theorem cert131607823163 : Nat.Prime 131607823163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 263, 4211, 59417] }]) [cert4211, cert59417]

theorem cert3999999999974702791 : Nat.Prime 3999999999974702791 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 11, 31, 2971, 131607823163] }]) [cert2971, cert131607823163]

theorem cert2269 : Nat.Prime 2269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7] }])

theorem cert76837417 : Nat.Prime 76837417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 83, 2269] }]) [cert2269]

theorem cert2305122511 : Nat.Prime 2305122511 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 76837417] }]) [cert76837417]

theorem cert3999999999974702569 : Nat.Prime 3999999999974702569 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 43, 211, 613, 2305122511] }]) [cert2305122511]

theorem cert99397 : Nat.Prime 99397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 251] }])

theorem cert12938099 : Nat.Prime 12938099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31, 43, 211] }])

theorem cert310514377 : Nat.Prime 310514377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 12938099] }]) [cert12938099]

theorem cert3999999999974702401 : Nat.Prime 3999999999974702401 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 99397, 310514377] }]) [cert99397, cert310514377]

theorem cert12503 : Nat.Prime 12503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 47] }])

theorem cert1723 : Nat.Prime 1723 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 41] }])

theorem cert435913 : Nat.Prime 435913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 443] }])

theorem cert1045500713809 : Nat.Prime 1045500713809 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 1723, 435913] }]) [cert1723, cert435913]

theorem cert3999999999974701663 : Nat.Prime 3999999999974701663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 12503, 1045500713809] }]) [cert12503, cert1045500713809]

theorem cert7079 : Nat.Prime 7079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3539] }]) [cert3539]

theorem cert14159 : Nat.Prime 14159 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 7079] }]) [cert7079]

theorem cert28319 : Nat.Prime 28319 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 14159] }]) [cert14159]

theorem cert3088291 : Nat.Prime 3088291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 113, 911] }])

theorem cert18529747 : Nat.Prime 18529747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3088291] }]) [cert3088291]

theorem cert3999999999974700439 : Nat.Prime 3999999999974700439 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 29, 859, 28319, 18529747] }]) [cert28319, cert18529747]

end Rolled14Anchors
