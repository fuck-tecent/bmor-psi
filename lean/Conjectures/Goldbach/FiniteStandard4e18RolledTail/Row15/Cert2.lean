import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row15.Cert1
namespace Rolled15Anchors
theorem cert3999999999983092451 : Nat.Prime 3999999999983092451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 71, 139, 30937, 262022533] }]) [cert30937, cert262022533]

theorem cert4409 : Nat.Prime 4409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 29] }])

theorem cert8819 : Nat.Prime 8819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4409] }]) [cert4409]

theorem cert26210069 : Nat.Prime 26210069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 743, 8819] }]) [cert8819]

theorem cert47791 : Nat.Prime 47791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 59] }])

theorem cert108389989 : Nat.Prime 108389989 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 47791] }]) [cert47791]

theorem cert9538319033 : Nat.Prime 9538319033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 108389989] }]) [cert108389989]

theorem cert3999999999983092433 : Nat.Prime 3999999999983092433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 26210069, 9538319033] }]) [cert26210069, cert9538319033]

theorem cert2371 : Nat.Prime 2371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79] }])

theorem cert121309 : Nat.Prime 121309 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 919] }])

theorem cert87877 : Nat.Prime 87877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2441] }]) [cert2441]

theorem cert55186757 : Nat.Prime 55186757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 157, 87877] }]) [cert87877]

theorem cert281175312806347 : Nat.Prime 281175312806347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 121309, 55186757] }]) [cert121309, cert55186757]

theorem cert3999999999983092423 : Nat.Prime 3999999999983092423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2371, 281175312806347] }]) [cert2371, cert281175312806347]

theorem cert3999999999983092393 : Nat.Prime 3999999999983092393 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 89, 151, 12941, 136903931] }]) [cert12941, cert136903931]

theorem cert7699 : Nat.Prime 7699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1283] }]) [cert1283]

theorem cert7333 : Nat.Prime 7333 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 47] }])

theorem cert139107011 : Nat.Prime 139107011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 271, 7333] }]) [cert7333]

theorem cert3999999999983092321 : Nat.Prime 3999999999983092321 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 31, 251, 7699, 139107011] }]) [cert7699, cert139107011]

theorem cert1087 : Nat.Prime 1087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert154937 : Nat.Prime 154937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 107, 181] }])

theorem cert12211 : Nat.Prime 12211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 37] }])

theorem cert215914903 : Nat.Prime 215914903 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 421, 12211] }]) [cert12211]

theorem cert3999999999983092271 : Nat.Prime 3999999999983092271 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 1087, 154937, 215914903] }]) [cert1087, cert154937, cert215914903]

theorem cert8081 : Nat.Prime 8081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 101] }])

theorem cert34871 : Nat.Prime 34871 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 317] }])

theorem cert209227 : Nat.Prime 209227 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 34871] }]) [cert34871]

theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])

theorem cert867227 : Nat.Prime 867227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 233, 1861] }]) [cert1861]

theorem cert3999999999983092073 : Nat.Prime 3999999999983092073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31, 8081, 209227, 867227] }]) [cert8081, cert209227, cert867227]

theorem cert30389 : Nat.Prime 30389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 107] }])

theorem cert10628591 : Nat.Prime 10628591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 109, 199] }])

theorem cert3999999999983092003 : Nat.Prime 3999999999983092003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 79, 2903, 30389, 10628591] }]) [cert2903, cert30389, cert10628591]

theorem cert6869 : Nat.Prime 6869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 101] }])

theorem cert7351 : Nat.Prime 7351 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7] }])

theorem cert364801 : Nat.Prime 364801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19] }])

theorem cert2188807 : Nat.Prime 2188807 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 364801] }]) [cert364801]

theorem cert76923076922751769 : Nat.Prime 76923076922751769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 6869, 7351, 2188807] }]) [cert6869, cert7351, cert2188807]

theorem cert3999999999983091989 : Nat.Prime 3999999999983091989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 76923076922751769] }]) [cert76923076922751769]

theorem cert3823 : Nat.Prime 3823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13] }])

theorem cert818123 : Nat.Prime 818123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 3823] }]) [cert3823]

theorem cert35996351 : Nat.Prime 35996351 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 13, 79, 701] }])

theorem cert3999999999983091899 : Nat.Prime 3999999999983091899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 601, 818123, 35996351] }]) [cert818123, cert35996351]

theorem cert21061 : Nat.Prime 21061 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert342101 : Nat.Prime 342101 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 311] }])

theorem cert94033 : Nat.Prime 94033 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 653] }])

theorem cert23132119 : Nat.Prime 23132119 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 41, 94033] }]) [cert94033]

theorem cert3999999999983091817 : Nat.Prime 3999999999983091817 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 21061, 342101, 23132119] }]) [cert21061, cert342101, cert23132119]

theorem cert13513513513456391 : Nat.Prime 13513513513456391 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 19, 263, 38633218541] }]) [cert38633218541]

theorem cert3999999999983091737 : Nat.Prime 3999999999983091737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 13513513513456391] }]) [cert13513513513456391]

theorem cert6329 : Nat.Prime 6329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 113] }])

theorem cert2909 : Nat.Prime 2909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 727] }])

theorem cert52363 : Nat.Prime 52363 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2909] }]) [cert2909]

theorem cert3947038635571 : Nat.Prime 3947038635571 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 397, 6329, 52363] }]) [cert6329, cert52363]

theorem cert3999999999983091679 : Nat.Prime 3999999999983091679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 383, 3947038635571] }]) [cert3947038635571]

theorem cert451937 : Nat.Prime 451937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 487] }])

theorem cert10344837931 : Nat.Prime 10344837931 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 109, 451937] }]) [cert451937]

theorem cert9413802517211 : Nat.Prime 9413802517211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13, 10344837931] }]) [cert10344837931]

theorem cert3999999999983091589 : Nat.Prime 3999999999983091589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 29, 37, 9413802517211] }]) [cert9413802517211]

theorem cert3253 : Nat.Prime 3253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 271] }])

theorem cert11519 : Nat.Prime 11519 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 443] }])

theorem cert16637260309 : Nat.Prime 16637260309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 3253, 11519] }]) [cert3253, cert11519]

theorem cert290486564995141 : Nat.Prime 290486564995141 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 97, 16637260309] }]) [cert16637260309]

theorem cert3999999999983091571 : Nat.Prime 3999999999983091571 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 290486564995141] }]) [cert290486564995141]

theorem cert11369 : Nat.Prime 11369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 29] }])

theorem cert1291038949 : Nat.Prime 1291038949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 211, 349, 487] }])

theorem cert88066930867087 : Nat.Prime 88066930867087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11369, 1291038949] }]) [cert11369, cert1291038949]

theorem cert3999999999983091541 : Nat.Prime 3999999999983091541 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 757, 88066930867087] }]) [cert88066930867087]

theorem cert5743 : Nat.Prime 5743 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 29] }])

theorem cert9475951 : Nat.Prime 9475951 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 11, 5743] }]) [cert5743]

theorem cert149911 : Nat.Prime 149911 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 19, 263] }])

theorem cert15290923 : Nat.Prime 15290923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 149911] }]) [cert149911]

theorem cert3999999999983091439 : Nat.Prime 3999999999983091439 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 43, 107, 9475951, 15290923] }]) [cert9475951, cert15290923]

theorem cert11719 : Nat.Prime 11719 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert5701 : Nat.Prime 5701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert100501 : Nat.Prime 100501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 67] }])

theorem cert2708936918329 : Nat.Prime 2708936918329 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 197, 5701, 100501] }]) [cert5701, cert100501]

theorem cert3999999999983091427 : Nat.Prime 3999999999983091427 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 11719, 2708936918329] }]) [cert11719, cert2708936918329]

theorem cert45377 : Nat.Prime 45377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 709] }])

theorem cert1024871 : Nat.Prime 1024871 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 7, 11] }])

theorem cert183646634491 : Nat.Prime 183646634491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 181, 1024871] }]) [cert1024871]

theorem cert3999999999983091361 : Nat.Prime 3999999999983091361 := by
  primality (cert := .witnesses [.lucas { root := 34, primeFactors := [2, 3, 5, 45377, 183646634491] }]) [cert45377, cert183646634491]

theorem cert31391 : Nat.Prime 31391 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 5, 43, 73] }])

theorem cert5412209401 : Nat.Prime 5412209401 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 5, 13, 31, 829] }])

theorem cert1019367991840747 : Nat.Prime 1019367991840747 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31391, 5412209401] }]) [cert31391, cert5412209401]

theorem cert3999999999983091229 : Nat.Prime 3999999999983091229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 109, 1019367991840747] }]) [cert1019367991840747]

theorem cert12421 : Nat.Prime 12421 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23] }])

theorem cert143107 : Nat.Prime 143107 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23, 61] }])

theorem cert22061873 : Nat.Prime 22061873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 281, 701] }])

theorem cert3999999999983091163 : Nat.Prime 3999999999983091163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 12421, 143107, 22061873] }]) [cert12421, cert143107, cert22061873]

theorem cert1847 : Nat.Prime 1847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 71] }])

theorem cert1319 : Nat.Prime 1319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659] }])

theorem cert31657 : Nat.Prime 31657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1319] }]) [cert1319]

theorem cert316571 : Nat.Prime 316571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31657] }]) [cert31657]

theorem cert15828551 : Nat.Prime 15828551 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 316571] }]) [cert316571]

theorem cert31657103 : Nat.Prime 31657103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 15828551] }]) [cert15828551]

theorem cert8547008546972417 : Nat.Prime 8547008546972417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 571, 1847, 31657103] }]) [cert1847, cert31657103]

theorem cert3999999999983091157 : Nat.Prime 3999999999983091157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 8547008546972417] }]) [cert8547008546972417]

theorem cert53269 : Nat.Prime 53269 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 23, 193] }])

theorem cert79903501 : Nat.Prime 79903501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 53269] }]) [cert53269]

theorem cert799035011 : Nat.Prime 799035011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 79903501] }]) [cert79903501]

theorem cert4794210067 : Nat.Prime 4794210067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 799035011] }]) [cert799035011]

theorem cert45612114577439 : Nat.Prime 45612114577439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 67, 71, 4794210067] }]) [cert4794210067]

theorem cert7662835249009753 : Nat.Prime 7662835249009753 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 45612114577439] }]) [cert45612114577439]

theorem cert3999999999983091067 : Nat.Prime 3999999999983091067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 7662835249009753] }]) [cert7662835249009753]

theorem cert6143 : Nat.Prime 6143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 83] }])

theorem cert2351 : Nat.Prime 2351 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 47] }])

theorem cert4703 : Nat.Prime 4703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2351] }]) [cert2351]

theorem cert13711 : Nat.Prime 13711 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 457] }])

theorem cert7093111631 : Nat.Prime 7093111631 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 4703, 13711] }]) [cert4703, cert13711]

theorem cert1205828977271 : Nat.Prime 1205828977271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17, 7093111631] }]) [cert7093111631]

theorem cert21704921590879 : Nat.Prime 21704921590879 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1205828977271] }]) [cert1205828977271]

theorem cert3999999999983090911 : Nat.Prime 3999999999983090911 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 6143, 21704921590879] }]) [cert6143, cert21704921590879]

theorem cert24907 : Nat.Prime 24907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 593] }])

theorem cert6263 : Nat.Prime 6263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 101] }])

theorem cert473370067 : Nat.Prime 473370067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 17, 19, 6263] }]) [cert6263]

theorem cert47160913035077 : Nat.Prime 47160913035077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 24907, 473370067] }]) [cert24907, cert473370067]

theorem cert3999999999983090833 : Nat.Prime 3999999999983090833 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 31, 47160913035077] }]) [cert47160913035077]

theorem cert4877 : Nat.Prime 4877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 53] }])

theorem cert68279 : Nat.Prime 68279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 4877] }]) [cert4877]

theorem cert136559 : Nat.Prime 136559 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 68279] }]) [cert68279]

theorem cert1282543 : Nat.Prime 1282543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59, 3623] }]) [cert3623]

theorem cert3999999999983090797 : Nat.Prime 3999999999983090797 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 11, 107, 136559, 1282543] }]) [cert136559, cert1282543]

theorem cert9883 : Nat.Prime 9883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61] }])

theorem cert2029 : Nat.Prime 2029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13] }])

theorem cert10027319 : Nat.Prime 10027319 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 353, 2029] }]) [cert2029]

theorem cert67455900704629 : Nat.Prime 67455900704629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 769, 10027319] }]) [cert10027319]

theorem cert3999999999983090443 : Nat.Prime 3999999999983090443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 9883, 67455900704629] }]) [cert9883, cert67455900704629]

end Rolled15Anchors
