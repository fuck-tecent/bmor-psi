import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row00.Cert0
namespace Rolled00Anchors
theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert5759191 : Nat.Prime 5759191 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 89, 719] }])

theorem cert2522525659 : Nat.Prime 2522525659 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 73, 5759191] }]) [cert5759191]

theorem cert3999999999857264927 : Nat.Prime 3999999999857264927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 367, 1447, 1493, 2522525659] }]) [cert1447, cert1493, cert2522525659]

theorem cert11197 : Nat.Prime 11197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert1249 : Nat.Prime 1249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13] }])

theorem cert746903 : Nat.Prime 746903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 23, 1249] }]) [cert1249]

theorem cert55270823 : Nat.Prime 55270823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 746903] }]) [cert746903]

theorem cert110541647 : Nat.Prime 110541647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 55270823] }]) [cert55270823]

theorem cert3999999999857264891 : Nat.Prime 3999999999857264891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 73, 233, 11197, 110541647] }]) [cert11197, cert110541647]

theorem cert16759 : Nat.Prime 16759 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 19] }])

theorem cert67369 : Nat.Prime 67369 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 401] }])

theorem cert3163 : Nat.Prime 3163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 31] }])

theorem cert12653 : Nat.Prime 12653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3163] }]) [cert3163]

theorem cert1771421 : Nat.Prime 1771421 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 12653] }]) [cert12653]

theorem cert88571051 : Nat.Prime 88571051 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 1771421] }]) [cert1771421]

theorem cert199999999992863243 : Nat.Prime 199999999992863243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 16759, 67369, 88571051] }]) [cert16759, cert67369, cert88571051]

theorem cert3999999999857264861 : Nat.Prime 3999999999857264861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199999999992863243] }]) [cert199999999992863243]

theorem cert1494539 : Nat.Prime 1494539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 113, 389] }])

theorem cert71551 : Nat.Prime 71551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 53] }])

theorem cert12736079 : Nat.Prime 12736079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 89, 71551] }]) [cert71551]

theorem cert1256281406990347 : Nat.Prime 1256281406990347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 1494539, 12736079] }]) [cert1494539, cert12736079]

theorem cert3999999999857264849 : Nat.Prime 3999999999857264849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 199, 1256281406990347] }]) [cert1256281406990347]

theorem cert2699 : Nat.Prime 2699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 71] }])

theorem cert5399 : Nat.Prime 5399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2699] }]) [cert2699]

theorem cert10799 : Nat.Prime 10799 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5399] }]) [cert5399]

theorem cert8867 : Nat.Prime 8867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 31] }])

theorem cert124139 : Nat.Prime 124139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 8867] }]) [cert8867]

theorem cert5447127457141 : Nat.Prime 5447127457141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31, 761, 124139] }]) [cert124139]

theorem cert3999999999857264813 : Nat.Prime 3999999999857264813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 10799, 5447127457141] }]) [cert10799, cert5447127457141]

theorem cert4483 : Nat.Prime 4483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83] }])

theorem cert11393 : Nat.Prime 11393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89] }])

theorem cert23209 : Nat.Prime 23209 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 967] }])

theorem cert2645827 : Nat.Prime 2645827 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 23209] }]) [cert23209]

theorem cert3999999999857264801 : Nat.Prime 3999999999857264801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37, 4483, 11393, 2645827] }]) [cert4483, cert11393, cert2645827]

theorem cert4339 : Nat.Prime 4339 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 241] }])

theorem cert8291 : Nat.Prime 8291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 829] }])

theorem cert20269 : Nat.Prime 20269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 563] }])

theorem cert52747 : Nat.Prime 52747 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59, 149] }])

theorem cert3999999999857264729 : Nat.Prime 3999999999857264729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 4339, 8291, 20269, 52747] }]) [cert4339, cert8291, cert20269, cert52747]

theorem cert112429 : Nat.Prime 112429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 347] }])

theorem cert3822587 : Nat.Prime 3822587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 112429] }]) [cert112429]

theorem cert42157 : Nat.Prime 42157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1171] }]) [cert1171]

theorem cert168629 : Nat.Prime 168629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 42157] }]) [cert42157]

theorem cert63067247 : Nat.Prime 63067247 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 17, 168629] }]) [cert168629]

theorem cert4288572797 : Nat.Prime 4288572797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 63067247] }]) [cert63067247]

theorem cert3999999999857264717 : Nat.Prime 3999999999857264717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 3822587, 4288572797] }]) [cert3822587, cert4288572797]

theorem cert81047 : Nat.Prime 81047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 827] }])

theorem cert1945129 : Nat.Prime 1945129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 81047] }]) [cert81047]

theorem cert59581 : Nat.Prime 59581 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 331] }])

theorem cert1072459 : Nat.Prime 1072459 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 59581] }]) [cert59581]

theorem cert10724591 : Nat.Prime 10724591 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1072459] }]) [cert1072459]

theorem cert407534459 : Nat.Prime 407534459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 10724591] }]) [cert10724591]

theorem cert3999999999857264707 : Nat.Prime 3999999999857264707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 1945129, 407534459] }]) [cert1945129, cert407534459]

theorem cert5443 : Nat.Prime 5443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 907] }])

theorem cert49193 : Nat.Prime 49193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13, 43] }])

theorem cert535514999 : Nat.Prime 535514999 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5443, 49193] }]) [cert5443, cert49193]

theorem cert1847 : Nat.Prime 1847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 71] }])

theorem cert3734722657 : Nat.Prime 3734722657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 17, 59, 1847] }]) [cert1847]

theorem cert3999999999857264687 : Nat.Prime 3999999999857264687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 535514999, 3734722657] }]) [cert535514999, cert3734722657]

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert4264651 : Nat.Prime 4264651 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 13] }])

theorem cert138737626333 : Nat.Prime 138737626333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2711, 4264651] }]) [cert2711, cert4264651]

theorem cert473372781048197 : Nat.Prime 473372781048197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 853, 138737626333] }]) [cert138737626333]

theorem cert3999999999857264651 : Nat.Prime 3999999999857264651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 473372781048197] }]) [cert473372781048197]

theorem cert8969 : Nat.Prime 8969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 59] }])

theorem cert55105537 : Nat.Prime 55105537 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 8969] }]) [cert8969]

theorem cert26641 : Nat.Prime 26641 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 37] }])

theorem cert394499929 : Nat.Prime 394499929 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 617, 26641] }]) [cert26641]

theorem cert3999999999857264633 : Nat.Prime 3999999999857264633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 55105537, 394499929] }]) [cert55105537, cert394499929]

theorem cert3881 : Nat.Prime 3881 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 97] }])

theorem cert5701 : Nat.Prime 5701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert2129 : Nat.Prime 2129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19] }])

theorem cert234191 : Nat.Prime 234191 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 5, 11, 2129] }]) [cert2129]

theorem cert1405147 : Nat.Prime 1405147 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 234191] }]) [cert234191]

theorem cert3999999999857264621 : Nat.Prime 3999999999857264621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 919, 3881, 5701, 1405147] }]) [cert3881, cert5701, cert1405147]

theorem cert14633 : Nat.Prime 14633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 59] }])

theorem cert1609631 : Nat.Prime 1609631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 14633] }]) [cert14633]

theorem cert17493469709 : Nat.Prime 17493469709 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 11, 13, 19, 1609631] }]) [cert1609631]

theorem cert3999999999857264587 : Nat.Prime 3999999999857264587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 23, 41, 709, 17493469709] }]) [cert17493469709]

theorem cert2671 : Nat.Prime 2671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 89] }])

theorem cert17749 : Nat.Prime 17749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 29] }])

theorem cert580452114131 : Nat.Prime 580452114131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 19, 67, 367, 17749] }]) [cert17749]

theorem cert3999999999857264581 : Nat.Prime 3999999999857264581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43, 2671, 580452114131] }]) [cert2671, cert580452114131]

theorem cert38977 : Nat.Prime 38977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 29] }])

theorem cert4443379 : Nat.Prime 4443379 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 38977] }]) [cert38977]

theorem cert106641097 : Nat.Prime 106641097 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 4443379] }]) [cert4443379]

theorem cert1255321 : Nat.Prime 1255321 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 11, 317] }])

theorem cert3750899149 : Nat.Prime 3750899149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 1255321] }]) [cert1255321]

theorem cert3999999999857264531 : Nat.Prime 3999999999857264531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 106641097, 3750899149] }]) [cert106641097, cert3750899149]

theorem cert2551 : Nat.Prime 2551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert1279 : Nat.Prime 1279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71] }])

theorem cert2083 : Nat.Prime 2083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 347] }])

theorem cert324949 : Nat.Prime 324949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 2083] }]) [cert2083]

theorem cert108889760003 : Nat.Prime 108889760003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 131, 1279, 324949] }]) [cert1279, cert324949]

theorem cert1306677120037 : Nat.Prime 1306677120037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 108889760003] }]) [cert108889760003]

theorem cert3999999999857264401 : Nat.Prime 3999999999857264401 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 2551, 1306677120037] }]) [cert2551, cert1306677120037]

theorem cert15581 : Nat.Prime 15581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 41] }])

theorem cert6229 : Nat.Prime 6229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 173] }])

theorem cert174413 : Nat.Prime 174413 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 6229] }]) [cert6229]

theorem cert2087 : Nat.Prime 2087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 149] }])

theorem cert242093 : Nat.Prime 242093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 2087] }]) [cert2087]

theorem cert3999999999857264321 : Nat.Prime 3999999999857264321 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 15581, 174413, 242093] }]) [cert15581, cert174413, cert242093]

theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])

theorem cert23887 : Nat.Prime 23887 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1327] }]) [cert1327]

theorem cert1672091 : Nat.Prime 1672091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 23887] }]) [cert23887]

theorem cert7309 : Nat.Prime 7309 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 29] }])

theorem cert115571 : Nat.Prime 115571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13, 127] }])

theorem cert299026787407 : Nat.Prime 299026787407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 7309, 115571] }]) [cert7309, cert115571]

theorem cert3999999999857264297 : Nat.Prime 3999999999857264297 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1672091, 299026787407] }]) [cert1672091, cert299026787407]

theorem cert3769 : Nat.Prime 3769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 157] }])

theorem cert147451 : Nat.Prime 147451 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 983] }])

theorem cert12090983 : Nat.Prime 12090983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 147451] }]) [cert147451]

theorem cert3999999999857264269 : Nat.Prime 3999999999857264269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 587, 733, 3769, 12090983] }]) [cert3769, cert12090983]

theorem cert377809 : Nat.Prime 377809 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 463] }])

theorem cert94463 : Nat.Prime 94463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 73, 647] }])

theorem cert188927 : Nat.Prime 188927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 94463] }]) [cert94463]

theorem cert492343763 : Nat.Prime 492343763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1303, 188927] }]) [cert1303, cert188927]

theorem cert1488095238042137 : Nat.Prime 1488095238042137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 377809, 492343763] }]) [cert377809, cert492343763]

theorem cert3999999999857264257 : Nat.Prime 3999999999857264257 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1488095238042137] }]) [cert1488095238042137]

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert14947 : Nat.Prime 14947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 53] }])

theorem cert9801435463 : Nat.Prime 9801435463 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 13, 1201, 14947] }]) [cert1201, cert14947]

theorem cert57750057747997 : Nat.Prime 57750057747997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 491, 9801435463] }]) [cert9801435463]

theorem cert3999999999857264209 : Nat.Prime 3999999999857264209 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 13, 37, 57750057747997] }]) [cert57750057747997]

theorem cert3299 : Nat.Prime 3299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 97] }])

theorem cert68207 : Nat.Prime 68207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 509] }])

theorem cert54838429 : Nat.Prime 54838429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 68207] }]) [cert68207]

theorem cert3999999999857264201 : Nat.Prime 3999999999857264201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 17, 929, 3299, 54838429] }]) [cert3299, cert54838429]

theorem cert4793 : Nat.Prime 4793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 599] }])

theorem cert1307 : Nat.Prime 1307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 653] }])

theorem cert279797333 : Nat.Prime 279797333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 491, 1307] }]) [cert1307]

theorem cert152881822345867 : Nat.Prime 152881822345867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 4793, 279797333] }]) [cert4793, cert279797333]

theorem cert3999999999857264189 : Nat.Prime 3999999999857264189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 211, 152881822345867] }]) [cert152881822345867]

theorem cert4266667 : Nat.Prime 4266667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 293, 809] }])

theorem cert214801083449 : Nat.Prime 214801083449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 29, 31, 4266667] }]) [cert4266667]

theorem cert199999999992863207 : Nat.Prime 199999999992863207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 71, 79, 83, 214801083449] }]) [cert214801083449]

theorem cert3999999999857264141 : Nat.Prime 3999999999857264141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199999999992863207] }]) [cert199999999992863207]

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert3823 : Nat.Prime 3823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13] }])

theorem cert1898801 : Nat.Prime 1898801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47, 101] }])

theorem cert3797603 : Nat.Prime 3797603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1898801] }]) [cert1898801]

theorem cert7595207 : Nat.Prime 7595207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3797603] }]) [cert3797603]

theorem cert3999999999857264083 : Nat.Prime 3999999999857264083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 103, 1109, 3823, 7595207] }]) [cert1109, cert3823, cert7595207]

theorem cert6131 : Nat.Prime 6131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 613] }])

theorem cert429599 : Nat.Prime 429599 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 31, 41] }])

theorem cert2323074635659 : Nat.Prime 2323074635659 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 6131, 429599] }]) [cert6131, cert429599]

theorem cert4385964912124193 : Nat.Prime 4385964912124193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59, 2323074635659] }]) [cert2323074635659]

theorem cert3999999999857264017 : Nat.Prime 3999999999857264017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 4385964912124193] }]) [cert4385964912124193]

theorem cert14741 : Nat.Prime 14741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 67] }])

theorem cert29483 : Nat.Prime 29483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 14741] }]) [cert14741]

theorem cert13974943 : Nat.Prime 13974943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79, 29483] }]) [cert29483]

theorem cert98939 : Nat.Prime 98939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 37, 191] }])

theorem cert584135857 : Nat.Prime 584135857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 98939] }]) [cert98939]

theorem cert3999999999857263991 : Nat.Prime 3999999999857263991 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 13974943, 584135857] }]) [cert13974943, cert584135857]

theorem cert30941 : Nat.Prime 30941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13, 17] }])

theorem cert556939 : Nat.Prime 556939 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 30941] }]) [cert30941]

theorem cert5569391 : Nat.Prime 5569391 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 556939] }]) [cert556939]

theorem cert975661 : Nat.Prime 975661 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 23, 101] }])

theorem cert6650105377 : Nat.Prime 6650105377 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 71, 975661] }]) [cert975661]

theorem cert3999999999857263957 : Nat.Prime 3999999999857263957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5569391, 6650105377] }]) [cert5569391, cert6650105377]

theorem cert84317 : Nat.Prime 84317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 197] }])

theorem cert1621 : Nat.Prime 1621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5] }])

theorem cert135490261 : Nat.Prime 135490261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 53, 137, 311] }])

theorem cert2635556556973 : Nat.Prime 2635556556973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1621, 135490261] }]) [cert1621, cert135490261]

theorem cert3999999999857263939 : Nat.Prime 3999999999857263939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 84317, 2635556556973] }]) [cert84317, cert2635556556973]

theorem cert16943 : Nat.Prime 16943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 197] }])

theorem cert69457 : Nat.Prime 69457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1447] }]) [cert1447]

theorem cert827093957 : Nat.Prime 827093957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 229, 69457] }]) [cert69457]

theorem cert16541879141 : Nat.Prime 16541879141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 827093957] }]) [cert827093957]

theorem cert3999999999857263937 : Nat.Prime 3999999999857263937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 223, 16943, 16541879141] }]) [cert16943, cert16541879141]

theorem cert742697 : Nat.Prime 742697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 43, 127] }])

theorem cert4456183 : Nat.Prime 4456183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 742697] }]) [cert742697]

theorem cert44561831 : Nat.Prime 44561831 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 4456183] }]) [cert4456183]

theorem cert85558715521 : Nat.Prime 85558715521 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 44561831] }]) [cert44561831]

theorem cert1368939448337 : Nat.Prime 1368939448337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 85558715521] }]) [cert85558715521]

theorem cert3999999999857263891 : Nat.Prime 3999999999857263891 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 173, 563, 1368939448337] }]) [cert1368939448337]

theorem cert67493 : Nat.Prime 67493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 359] }])

theorem cert4902961493 : Nat.Prime 4902961493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 127, 67493] }]) [cert67493]

theorem cert3999999999857263837 : Nat.Prime 3999999999857263837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29, 53, 71, 89, 4902961493] }]) [cert4902961493]

theorem cert12479 : Nat.Prime 12479 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 17, 367] }])

theorem cert12781 : Nat.Prime 12781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])

theorem cert54546981859 : Nat.Prime 54546981859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 12479, 12781] }]) [cert12479, cert12781]

theorem cert282007896211031 : Nat.Prime 282007896211031 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 47, 54546981859] }]) [cert54546981859]

theorem cert999999999964315927 : Nat.Prime 999999999964315927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 197, 282007896211031] }]) [cert282007896211031]

theorem cert3999999999857263709 : Nat.Prime 3999999999857263709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999964315927] }]) [cert999999999964315927]

theorem cert3251 : Nat.Prime 3251 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13] }])

theorem cert226913 : Nat.Prime 226913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1013] }]) [cert1013]

theorem cert2397127 : Nat.Prime 2397127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 89] }])

theorem cert3999999999857263663 : Nat.Prime 3999999999857263663 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 29, 3251, 226913, 2397127] }]) [cert3251, cert226913, cert2397127]

theorem cert2549 : Nat.Prime 2549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13] }])

theorem cert68311 : Nat.Prime 68311 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 23] }])

theorem cert4692001 : Nat.Prime 4692001 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 17, 23] }])

theorem cert56304013 : Nat.Prime 56304013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4692001] }]) [cert4692001]

theorem cert3999999999857263657 : Nat.Prime 3999999999857263657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 2549, 68311, 56304013] }]) [cert2549, cert68311, cert56304013]

theorem cert1321 : Nat.Prime 1321 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11] }])

theorem cert16993 : Nat.Prime 16993 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 59] }])

theorem cert155653 : Nat.Prime 155653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 109] }])

theorem cert8888888888571697 : Nat.Prime 8888888888571697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 1321, 16993, 155653] }]) [cert1321, cert16993, cert155653]

theorem cert3999999999857263651 : Nat.Prime 3999999999857263651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 8888888888571697] }]) [cert8888888888571697]

theorem cert72485207 : Nat.Prime 72485207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 349, 919] }])

theorem cert2833 : Nat.Prime 2833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59] }])

theorem cert8515999 : Nat.Prime 8515999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 167, 2833] }]) [cert2833]

theorem cert2299319731 : Nat.Prime 2299319731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 8515999] }]) [cert8515999]

theorem cert3999999999857263609 : Nat.Prime 3999999999857263609 := by
  primality (cert := .witnesses [.lucas { root := 41, primeFactors := [2, 3, 72485207, 2299319731] }]) [cert72485207, cert2299319731]

theorem cert4073 : Nat.Prime 4073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 509] }])

theorem cert5657 : Nat.Prime 5657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 101] }])

theorem cert1178907487 : Nat.Prime 1178907487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 739, 5657] }]) [cert5657]

theorem cert21220334767 : Nat.Prime 21220334767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1178907487] }]) [cert1178907487]

theorem cert76923076920331991 : Nat.Prime 76923076920331991 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 89, 4073, 21220334767] }]) [cert4073, cert21220334767]

theorem cert153846153840663983 : Nat.Prime 153846153840663983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 76923076920331991] }]) [cert76923076920331991]

theorem cert3999999999857263559 : Nat.Prime 3999999999857263559 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 13, 153846153840663983] }]) [cert153846153840663983]

theorem cert599273 : Nat.Prime 599273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 173, 433] }])

theorem cert6977 : Nat.Prime 6977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 109] }])

theorem cert1431736217 : Nat.Prime 1431736217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 113, 227, 6977] }]) [cert6977]

theorem cert3999999999857263543 : Nat.Prime 3999999999857263543 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 37, 599273, 1431736217] }]) [cert599273, cert1431736217]

theorem cert2719 : Nat.Prime 2719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 151] }])

theorem cert2203 : Nat.Prime 2203 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367] }])

theorem cert13219 : Nat.Prime 13219 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2203] }]) [cert2203]

theorem cert44338241 : Nat.Prime 44338241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 127, 1091] }]) [cert1091]

theorem cert3999999999857263511 : Nat.Prime 3999999999857263511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 251, 2719, 13219, 44338241] }]) [cert2719, cert13219, cert44338241]

theorem cert2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])

theorem cert344807 : Nat.Prime 344807 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 11, 2239] }]) [cert2239]

theorem cert12413053 : Nat.Prime 12413053 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 344807] }]) [cert344807]

theorem cert437809 : Nat.Prime 437809 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 7, 1303] }]) [cert1303]

theorem cert1830917239 : Nat.Prime 1830917239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 41, 437809] }]) [cert437809]

theorem cert161120717033 : Nat.Prime 161120717033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1830917239] }]) [cert1830917239]

theorem cert3999999999857263499 : Nat.Prime 3999999999857263499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 12413053, 161120717033] }]) [cert12413053, cert161120717033]

theorem cert3181 : Nat.Prime 3181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 53] }])

theorem cert19087 : Nat.Prime 19087 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 3181] }]) [cert3181]

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert511213 : Nat.Prime 511213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 29, 113] }])

theorem cert1121601323 : Nat.Prime 1121601323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1097, 511213] }]) [cert1097, cert511213]

theorem cert3999999999857263447 : Nat.Prime 3999999999857263447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 19, 149, 19087, 1121601323] }]) [cert19087, cert1121601323]

theorem cert5923 : Nat.Prime 5923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 47] }])

theorem cert7079 : Nat.Prime 7079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3539] }]) [cert3539]

theorem cert14159 : Nat.Prime 14159 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 7079] }]) [cert7079]

theorem cert1174092599 : Nat.Prime 1174092599 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 5923, 14159] }]) [cert5923, cert14159]

theorem cert138188350717103 : Nat.Prime 138188350717103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 1201, 1174092599] }]) [cert1201, cert1174092599]

theorem cert3999999999857263439 : Nat.Prime 3999999999857263439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 41, 353, 138188350717103] }]) [cert138188350717103]

theorem cert17783 : Nat.Prime 17783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 523] }])

theorem cert185156597 : Nat.Prime 185156597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 137, 17783] }]) [cert17783]

theorem cert881834215136081 : Nat.Prime 881834215136081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37, 1609, 185156597] }]) [cert1609, cert185156597]

theorem cert3999999999857263417 : Nat.Prime 3999999999857263417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 881834215136081] }]) [cert881834215136081]

theorem cert37037037035715401 : Nat.Prime 37037037035715401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 53, 1321, 16993, 155653] }]) [cert1321, cert16993, cert155653]

theorem cert3999999999857263309 : Nat.Prime 3999999999857263309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37037037035715401] }]) [cert37037037035715401]

theorem cert35507 : Nat.Prime 35507 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 433] }])

theorem cert614271101 : Nat.Prime 614271101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173, 35507] }]) [cert35507]

theorem cert63661828365439 : Nat.Prime 63661828365439 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 751, 614271101] }]) [cert614271101]

theorem cert142857142852045117 : Nat.Prime 142857142852045117 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 11, 17, 63661828365439] }]) [cert63661828365439]

theorem cert3999999999857263277 : Nat.Prime 3999999999857263277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 142857142852045117] }]) [cert142857142852045117]

theorem cert3999999999857263249 : Nat.Prime 3999999999857263249 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 7, 11, 17, 63661828365439] }]) [cert63661828365439]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert2393 : Nat.Prime 2393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23] }])

theorem cert234961 : Nat.Prime 234961 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 89] }])

end Rolled00Anchors
