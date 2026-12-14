import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row03.Cert0
namespace Rolled03Anchors
theorem cert478271 : Nat.Prime 478271 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 13, 283] }])

theorem cert8608879 : Nat.Prime 8608879 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 478271] }]) [cert478271]

theorem cert37018179701 : Nat.Prime 37018179701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 8608879] }]) [cert8608879]

theorem cert3999999999882430217 : Nat.Prime 3999999999882430217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13506877, 37018179701] }]) [cert13506877, cert37018179701]

theorem cert8641 : Nat.Prime 8641 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5] }])

theorem cert2212097 : Nat.Prime 2212097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 8641] }]) [cert8641]

theorem cert14916245282299 : Nat.Prime 14916245282299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 193, 647, 2212097] }]) [cert2212097]

theorem cert3490401396057967 : Nat.Prime 3490401396057967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 14916245282299] }]) [cert14916245282299]

theorem cert3999999999882430183 : Nat.Prime 3999999999882430183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 191, 3490401396057967] }]) [cert3490401396057967]

theorem cert2029 : Nat.Prime 2029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13] }])

theorem cert233251 : Nat.Prime 233251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 311] }])

theorem cert283697 : Nat.Prime 283697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 149] }])

theorem cert15887033 : Nat.Prime 15887033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 283697] }]) [cert283697]

theorem cert105263157891642899 : Nat.Prime 105263157891642899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2029, 233251, 15887033] }]) [cert2029, cert233251, cert15887033]

theorem cert3999999999882430163 : Nat.Prime 3999999999882430163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 105263157891642899] }]) [cert105263157891642899]

theorem cert1277 : Nat.Prime 1277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29] }])

theorem cert25541 : Nat.Prime 25541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1277] }]) [cert1277]

theorem cert79699 : Nat.Prime 79699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 359] }])

theorem cert85915523 : Nat.Prime 85915523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 79699] }]) [cert79699]

theorem cert140439575868353 : Nat.Prime 140439575868353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 25541, 85915523] }]) [cert25541, cert85915523]

theorem cert3999999999882430147 : Nat.Prime 3999999999882430147 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 101, 140439575868353] }]) [cert140439575868353]

theorem cert1321 : Nat.Prime 1321 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11] }])

theorem cert29063 : Nat.Prime 29063 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 1321] }]) [cert1321]

theorem cert6800743 : Nat.Prime 6800743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 29063] }]) [cert29063]

theorem cert1249 : Nat.Prime 1249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13] }])

theorem cert14251091 : Nat.Prime 14251091 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 163, 1249] }]) [cert1249]

theorem cert42012216269 : Nat.Prime 42012216269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 67, 14251091] }]) [cert14251091]

theorem cert3999999999882430139 : Nat.Prime 3999999999882430139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 6800743, 42012216269] }]) [cert6800743, cert42012216269]

theorem cert5265649 : Nat.Prime 5265649 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 17, 239] }])

theorem cert368595431 : Nat.Prime 368595431 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 5265649] }]) [cert5265649]

theorem cert57500887237 : Nat.Prime 57500887237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 368595431] }]) [cert368595431]

theorem cert3999999999882430129 : Nat.Prime 3999999999882430129 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 23, 37, 131, 57500887237] }]) [cert57500887237]

theorem cert2137 : Nat.Prime 2137 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 89] }])

theorem cert18691 : Nat.Prime 18691 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 89] }])

theorem cert2251 : Nat.Prime 2251 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])

theorem cert94543 : Nat.Prime 94543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 2251] }]) [cert2251]

theorem cert529619 : Nat.Prime 529619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37, 421] }])

theorem cert3999999999882430079 : Nat.Prime 3999999999882430079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2137, 18691, 94543, 529619] }]) [cert2137, cert18691, cert94543, cert529619]

theorem cert1237 : Nat.Prime 1237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])

theorem cert1657 : Nat.Prime 1657 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23] }])

theorem cert5023 : Nat.Prime 5023 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31] }])

theorem cert6427 : Nat.Prime 6427 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17] }])

theorem cert3999999999882430051 : Nat.Prime 3999999999882430051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 31, 1237, 1657, 5023, 6427] }]) [cert1237, cert1657, cert5023, cert6427]

theorem cert1583 : Nat.Prime 1583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 113] }])

theorem cert10289501 : Nat.Prime 10289501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 1583] }]) [cert1583]

theorem cert30187 : Nat.Prime 30187 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 43] }])

theorem cert194372885521 : Nat.Prime 194372885521 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 271, 30187] }]) [cert30187]

theorem cert3999999999882430043 : Nat.Prime 3999999999882430043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10289501, 194372885521] }]) [cert10289501, cert194372885521]

theorem cert18461 : Nat.Prime 18461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 71] }])

theorem cert147689 : Nat.Prime 147689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 18461] }]) [cert18461]

theorem cert2067647 : Nat.Prime 2067647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 147689] }]) [cert147689]

theorem cert26486558071 : Nat.Prime 26486558071 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 7, 61, 2067647] }]) [cert2067647]

theorem cert399999999988243 : Nat.Prime 399999999988243 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 839, 26486558071] }]) [cert26486558071]

theorem cert3999999999882430001 : Nat.Prime 3999999999882430001 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 399999999988243] }]) [cert399999999988243]

theorem cert570131 : Nat.Prime 570131 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11, 71, 73] }])

theorem cert297176820199289 : Nat.Prime 297176820199289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 61, 821, 1301, 570131] }]) [cert1301, cert570131]

theorem cert3999999999882429941 : Nat.Prime 3999999999882429941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 673, 297176820199289] }]) [cert297176820199289]

theorem cert21379 : Nat.Prime 21379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 509] }])

theorem cert84299 : Nat.Prime 84299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 373] }])

theorem cert32969 : Nat.Prime 32969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 317] }])

theorem cert1450637 : Nat.Prime 1450637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 32969] }]) [cert32969]

theorem cert3999999999882429811 : Nat.Prime 3999999999882429811 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 21379, 84299, 1450637] }]) [cert21379, cert84299, cert1450637]

theorem cert35597 : Nat.Prime 35597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 809] }])

theorem cert213329 : Nat.Prime 213329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 67, 199] }])

theorem cert77639751550513 : Nat.Prime 77639751550513 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 71, 35597, 213329] }]) [cert35597, cert213329]

theorem cert3999999999882429761 : Nat.Prime 3999999999882429761 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 23, 77639751550513] }]) [cert77639751550513]

theorem cert16607 : Nat.Prime 16607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 23] }])

theorem cert1992841 : Nat.Prime 1992841 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 16607] }]) [cert16607]

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert2579 : Nat.Prime 2579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1289] }]) [cert1289]

theorem cert4059347 : Nat.Prime 4059347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 787, 2579] }]) [cert2579]

theorem cert111510262091 : Nat.Prime 111510262091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 67, 4059347] }]) [cert4059347]

theorem cert3999999999882429559 : Nat.Prime 3999999999882429559 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1992841, 111510262091] }]) [cert1992841, cert111510262091]

theorem cert4243 : Nat.Prime 4243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 101] }])

theorem cert18719 : Nat.Prime 18719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 191] }])

theorem cert203376042296239 : Nat.Prime 203376042296239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 41, 1487, 4243, 18719] }]) [cert1487, cert4243, cert18719]

theorem cert4474272930517259 : Nat.Prime 4474272930517259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 203376042296239] }]) [cert203376042296239]

theorem cert3999999999882429547 : Nat.Prime 3999999999882429547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 149, 4474272930517259] }]) [cert4474272930517259]

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert1429 : Nat.Prime 1429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17] }])

theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])

theorem cert25073 : Nat.Prime 25073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1567] }]) [cert1567]

theorem cert7369857329 : Nat.Prime 7369857329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 18371, 25073] }]) [cert18371, cert25073]

theorem cert3999999999882429493 : Nat.Prime 3999999999882429493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 1021, 1429, 7369857329] }]) [cert1021, cert1429, cert7369857329]

theorem cert1523 : Nat.Prime 1523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 761] }])

theorem cert2177891 : Nat.Prime 2177891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 13, 1523] }]) [cert1523]

theorem cert17683 : Nat.Prime 17683 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 421] }])

theorem cert337223 : Nat.Prime 337223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 103, 1637] }]) [cert1637]

theorem cert11926228619 : Nat.Prime 11926228619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17683, 337223] }]) [cert17683, cert337223]

theorem cert3999999999882429467 : Nat.Prime 3999999999882429467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 2177891, 11926228619] }]) [cert2177891, cert11926228619]

theorem cert31193 : Nat.Prime 31193 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 557] }])

theorem cert13789 : Nat.Prime 13789 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 383] }])

theorem cert2316553 : Nat.Prime 2316553 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 13789] }]) [cert13789]

theorem cert3999999999882429463 : Nat.Prime 3999999999882429463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 389, 641, 31193, 2316553] }]) [cert31193, cert2316553]

theorem cert1693 : Nat.Prime 1693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])

theorem cert1811 : Nat.Prime 1811 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 181] }])

theorem cert1011787591 : Nat.Prime 1011787591 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 1693, 1811] }]) [cert1693, cert1811]

theorem cert3999999999882429451 : Nat.Prime 3999999999882429451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 73, 151, 797, 1011787591] }]) [cert1011787591]

theorem cert9629 : Nat.Prime 9629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 83] }])

theorem cert19259 : Nat.Prime 19259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9629] }]) [cert9629]

theorem cert6287 : Nat.Prime 6287 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 449] }])

theorem cert113167 : Nat.Prime 113167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6287] }]) [cert6287]

theorem cert10278443021149 : Nat.Prime 10278443021149 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 131, 19259, 113167] }]) [cert19259, cert113167]

theorem cert3999999999882429437 : Nat.Prime 3999999999882429437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 59, 97, 10278443021149] }]) [cert10278443021149]

theorem cert1091459 : Nat.Prime 1091459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 367, 1487] }]) [cert1487]

theorem cert11299 : Nat.Prime 11299 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 269] }])

theorem cert203383 : Nat.Prime 203383 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11299] }]) [cert11299]

theorem cert10972512851 : Nat.Prime 10972512851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 83, 203383] }]) [cert203383]

theorem cert3999999999882429407 : Nat.Prime 3999999999882429407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 167, 1091459, 10972512851] }]) [cert1091459, cert10972512851]

theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])

theorem cert17257 : Nat.Prime 17257 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 719] }])

theorem cert1104449 : Nat.Prime 1104449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17257] }]) [cert17257]

theorem cert17604901 : Nat.Prime 17604901 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 31, 631] }])

theorem cert3999999999882429379 : Nat.Prime 3999999999882429379 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 1039, 1104449, 17604901] }]) [cert1039, cert1104449, cert17604901]

theorem cert6263 : Nat.Prime 6263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 101] }])

theorem cert12527 : Nat.Prime 12527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 6263] }]) [cert6263]

theorem cert266825101 : Nat.Prime 266825101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71, 12527] }]) [cert12527]

theorem cert399999999988242937 : Nat.Prime 399999999988242937 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 239, 409, 266825101] }]) [cert266825101]

theorem cert3999999999882429371 : Nat.Prime 3999999999882429371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 399999999988242937] }]) [cert399999999988242937]

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert1267193 : Nat.Prime 1267193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 151, 1049] }]) [cert1049]

theorem cert3336317 : Nat.Prime 3336317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 809, 1031] }]) [cert1031]

theorem cert20017903 : Nat.Prime 20017903 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3336317] }]) [cert3336317]

theorem cert920823539 : Nat.Prime 920823539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 20017903] }]) [cert20017903]

theorem cert1841647079 : Nat.Prime 1841647079 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 920823539] }]) [cert920823539]

theorem cert3999999999882429359 : Nat.Prime 3999999999882429359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 857, 1267193, 1841647079] }]) [cert1267193, cert1841647079]

theorem cert45767 : Nat.Prime 45767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 467] }])

theorem cert55823 : Nat.Prime 55823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 19, 113] }])

theorem cert6363823 : Nat.Prime 6363823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 55823] }]) [cert55823]

theorem cert8782075741 : Nat.Prime 8782075741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23, 6363823] }]) [cert6363823]

theorem cert499999999985303669 : Nat.Prime 499999999985303669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 311, 45767, 8782075741] }]) [cert45767, cert8782075741]

theorem cert3999999999882429353 : Nat.Prime 3999999999882429353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999985303669] }]) [cert499999999985303669]

theorem cert1433 : Nat.Prime 1433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 179] }])

theorem cert303593 : Nat.Prime 303593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137, 277] }])

theorem cert1740195077 : Nat.Prime 1740195077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1433, 303593] }]) [cert1433, cert303593]

theorem cert5418967469779 : Nat.Prime 5418967469779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 173, 1740195077] }]) [cert1740195077]

theorem cert3999999999882429293 : Nat.Prime 3999999999882429293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 1693, 5418967469779] }]) [cert1693, cert5418967469779]

theorem cert1777 : Nat.Prime 1777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37] }])

theorem cert2371 : Nat.Prime 2371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79] }])

theorem cert4591 : Nat.Prime 4591 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 17] }])

theorem cert261101 : Nat.Prime 261101 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 373] }])

theorem cert14384576293 : Nat.Prime 14384576293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4591, 261101] }]) [cert4591, cert261101]

theorem cert3999999999882429247 : Nat.Prime 3999999999882429247 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 1777, 2371, 14384576293] }]) [cert1777, cert2371, cert14384576293]

theorem cert9649 : Nat.Prime 9649 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67] }])

theorem cert1373 : Nat.Prime 1373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7] }])

theorem cert1303 : Nat.Prime 1303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert1289971 : Nat.Prime 1289971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 1303] }]) [cert1303]

theorem cert832431186011 : Nat.Prime 832431186011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 47, 1373, 1289971] }]) [cert1373, cert1289971]

theorem cert3999999999882429223 : Nat.Prime 3999999999882429223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83, 9649, 832431186011] }]) [cert9649, cert832431186011]

theorem cert1993 : Nat.Prime 1993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert4627747 : Nat.Prime 4627747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 1993] }]) [cert1993]

theorem cert9221 : Nat.Prime 9221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 461] }])

theorem cert30982561 : Nat.Prime 30982561 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 9221] }]) [cert9221]

theorem cert3999999999882429167 : Nat.Prime 3999999999882429167 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 29, 37, 4627747, 30982561] }]) [cert4627747, cert30982561]

theorem cert7577 : Nat.Prime 7577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 947] }])

theorem cert3909733 : Nat.Prime 3909733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 7577] }]) [cert7577]

theorem cert46916797 : Nat.Prime 46916797 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 3909733] }]) [cert3909733]

theorem cert329543582129 : Nat.Prime 329543582129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 439, 46916797] }]) [cert46916797]

theorem cert6590871642581 : Nat.Prime 6590871642581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 329543582129] }]) [cert329543582129]

theorem cert197726149277431 : Nat.Prime 197726149277431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 6590871642581] }]) [cert6590871642581]

theorem cert3999999999882429131 : Nat.Prime 3999999999882429131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 17, 197726149277431] }]) [cert197726149277431]

theorem cert54101 : Nat.Prime 54101 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 541] }])

theorem cert8223353 : Nat.Prime 8223353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 54101] }]) [cert54101]

theorem cert15091201 : Nat.Prime 15091201 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 131] }])

theorem cert3999999999882429097 : Nat.Prime 3999999999882429097 := by
  primality (cert := .witnesses [.lucas { root := 20, primeFactors := [2, 3, 17, 79, 8223353, 15091201] }]) [cert8223353, cert15091201]

theorem cert3877 : Nat.Prime 3877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 19] }])

theorem cert504011 : Nat.Prime 504011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 3877] }]) [cert3877]

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert4898972051 : Nat.Prime 4898972051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 37, 199, 1901] }]) [cert1901]

theorem cert14814814814379367 : Nat.Prime 14814814814379367 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 504011, 4898972051] }]) [cert504011, cert4898972051]

theorem cert3999999999882429091 : Nat.Prime 3999999999882429091 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 14814814814379367] }]) [cert14814814814379367]

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert11779 : Nat.Prime 11779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 151] }])

theorem cert918763 : Nat.Prime 918763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 11779] }]) [cert11779]

theorem cert3675053 : Nat.Prime 3675053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 918763] }]) [cert918763]

theorem cert1316426034919 : Nat.Prime 1316426034919 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 227, 263, 3675053] }]) [cert3675053]

theorem cert3999999999882429071 : Nat.Prime 3999999999882429071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 23, 1201, 1316426034919] }]) [cert1201, cert1316426034919]

theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])

theorem cert1747 : Nat.Prime 1747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97] }])

theorem cert17471 : Nat.Prime 17471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1747] }]) [cert1747]

theorem cert22313052709 : Nat.Prime 22313052709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71, 1499, 17471] }]) [cert1499, cert17471]

theorem cert3999999999882429013 : Nat.Prime 3999999999882429013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 73, 113, 1811, 22313052709] }]) [cert1811, cert22313052709]

theorem cert2267 : Nat.Prime 2267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 103] }])

theorem cert58543 : Nat.Prime 58543 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 887] }])

theorem cert24611 : Nat.Prime 24611 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 23, 107] }])

theorem cert295333 : Nat.Prime 295333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 24611] }]) [cert24611]

theorem cert1999999999941214499 : Nat.Prime 1999999999941214499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 823, 2267, 58543, 295333] }]) [cert2267, cert58543, cert295333]

theorem cert3999999999882428999 : Nat.Prime 3999999999882428999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1999999999941214499] }]) [cert1999999999941214499]

theorem cert1178833 : Nat.Prime 1178833 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 41, 599] }])

theorem cert2281 : Nat.Prime 2281 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19] }])

theorem cert74109691 : Nat.Prime 74109691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 2281] }]) [cert2281]

theorem cert3999999999882428959 : Nat.Prime 3999999999882428959 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 13, 587, 1178833, 74109691] }]) [cert1178833, cert74109691]

theorem cert189433 : Nat.Prime 189433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 877] }])

theorem cert2383 : Nat.Prime 2383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 397] }])

theorem cert41566230529 : Nat.Prime 41566230529 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 167, 2383] }]) [cert2383]

theorem cert3999999999882428957 : Nat.Prime 3999999999882428957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 127, 189433, 41566230529] }]) [cert189433, cert41566230529]

theorem cert15787 : Nat.Prime 15787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 877] }])

theorem cert63149 : Nat.Prime 63149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 15787] }]) [cert15787]

theorem cert737531 : Nat.Prime 737531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 131, 563] }])

theorem cert2840969413 : Nat.Prime 2840969413 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 107, 737531] }]) [cert737531]

theorem cert3999999999882428953 : Nat.Prime 3999999999882428953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 929, 63149, 2840969413] }]) [cert63149, cert2840969413]

theorem cert6353 : Nat.Prime 6353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 397] }])

theorem cert16594037 : Nat.Prime 16594037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653, 6353] }]) [cert6353]

theorem cert864549327701 : Nat.Prime 864549327701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 521, 16594037] }]) [cert16594037]

theorem cert27665578486433 : Nat.Prime 27665578486433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 864549327701] }]) [cert864549327701]

theorem cert3999999999882428873 : Nat.Prime 3999999999882428873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31, 53, 27665578486433] }]) [cert27665578486433]

theorem cert3259 : Nat.Prime 3259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert3923 : Nat.Prime 3923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 53] }])

theorem cert713987 : Nat.Prime 713987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 3923] }]) [cert3923]

theorem cert199660577013199 : Nat.Prime 199660577013199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 227, 3259, 713987] }]) [cert3259, cert713987]

theorem cert3999999999882428767 : Nat.Prime 3999999999882428767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 53, 199660577013199] }]) [cert199660577013199]

theorem cert7927 : Nat.Prime 7927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1321] }]) [cert1321]

theorem cert47563 : Nat.Prime 47563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7927] }]) [cert7927]

theorem cert761009 : Nat.Prime 761009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47563] }]) [cert47563]

theorem cert49523 : Nat.Prime 49523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2251] }]) [cert2251]

theorem cert33378503 : Nat.Prime 33378503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 337, 49523] }]) [cert49523]

theorem cert46930175219 : Nat.Prime 46930175219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 37, 33378503] }]) [cert33378503]

theorem cert3999999999882428753 : Nat.Prime 3999999999882428753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 761009, 46930175219] }]) [cert761009, cert46930175219]

theorem cert10429 : Nat.Prime 10429 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 79] }])

theorem cert96451 : Nat.Prime 96451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 643] }])

theorem cert2927 : Nat.Prime 2927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 19] }])

theorem cert111227 : Nat.Prime 111227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 2927] }]) [cert2927]

theorem cert18241229 : Nat.Prime 18241229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 111227] }]) [cert111227]

theorem cert3999999999882428639 : Nat.Prime 3999999999882428639 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 109, 10429, 96451, 18241229] }]) [cert10429, cert96451, cert18241229]

theorem cert31063 : Nat.Prime 31063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 167] }])

theorem cert1126577 : Nat.Prime 1126577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37, 173] }])

theorem cert13978567417 : Nat.Prime 13978567417 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 47, 1126577] }]) [cert1126577]

theorem cert1313985337199 : Nat.Prime 1313985337199 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 47, 13978567417] }]) [cert13978567417]

theorem cert3999999999882428627 : Nat.Prime 3999999999882428627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 31063, 1313985337199] }]) [cert31063, cert1313985337199]

theorem cert7549 : Nat.Prime 7549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 37] }])

theorem cert30197 : Nat.Prime 30197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7549] }]) [cert7549]

theorem cert1951 : Nat.Prime 1951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])

theorem cert42923 : Nat.Prime 42923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1951] }]) [cert1951]

theorem cert141520822379 : Nat.Prime 141520822379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 211, 601, 42923] }]) [cert42923]

theorem cert999999999970607143 : Nat.Prime 999999999970607143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 30197, 141520822379] }]) [cert30197, cert141520822379]

theorem cert3999999999882428573 : Nat.Prime 3999999999882428573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999970607143] }]) [cert999999999970607143]

theorem cert1193 : Nat.Prime 1193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149] }])

theorem cert504359 : Nat.Prime 504359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 421, 599] }])

theorem cert854257 : Nat.Prime 854257 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 37] }])

theorem cert3999999999882428539 : Nat.Prime 3999999999882428539 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1193, 1297, 504359, 854257] }]) [cert1193, cert1297, cert504359, cert854257]

theorem cert1553 : Nat.Prime 1553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97] }])

theorem cert3019 : Nat.Prime 3019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 503] }])

theorem cert7219 : Nat.Prime 7219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 401] }])

theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])

theorem cert468973 : Nat.Prime 468973 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 1861] }]) [cert1861]

theorem cert426575026963 : Nat.Prime 426575026963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 7219, 468973] }]) [cert7219, cert468973]

theorem cert3999999999882428483 : Nat.Prime 3999999999882428483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1553, 3019, 426575026963] }]) [cert1553, cert3019, cert426575026963]

theorem cert9619 : Nat.Prime 9619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 229] }])

theorem cert2473 : Nat.Prime 2473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103] }])

theorem cert3967 : Nat.Prime 3967 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 661] }])

theorem cert98103911 : Nat.Prime 98103911 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 2473, 3967] }]) [cert2473, cert3967]

theorem cert3999999999882428473 : Nat.Prime 3999999999882428473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 23, 1097, 9619, 98103911] }]) [cert1097, cert9619, cert98103911]

theorem cert22123 : Nat.Prime 22123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1229] }]) [cert1229]

theorem cert23609 : Nat.Prime 23609 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 13, 227] }])

theorem cert3999999999882428417 : Nat.Prime 3999999999882428417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17, 491, 22123, 23609] }]) [cert22123, cert23609]

theorem cert915041 : Nat.Prime 915041 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 19, 43] }])

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

end Rolled03Anchors
