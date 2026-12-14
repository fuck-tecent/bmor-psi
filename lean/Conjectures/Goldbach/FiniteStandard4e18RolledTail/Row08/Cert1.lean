import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row08.Cert0
namespace Rolled08Anchors
theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert6547 : Nat.Prime 6547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1091] }]) [cert1091]

theorem cert7502863 : Nat.Prime 7502863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 191, 6547] }]) [cert6547]

theorem cert96557 : Nat.Prime 96557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 239] }])

theorem cert5331298199 : Nat.Prime 5331298199 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 19, 1453, 96557] }]) [cert1453, cert96557]

theorem cert1999999999962186851 : Nat.Prime 1999999999962186851 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7502863, 5331298199] }]) [cert7502863, cert5331298199]

theorem cert3999999999924373703 : Nat.Prime 3999999999924373703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1999999999962186851] }]) [cert1999999999962186851]

theorem cert8681 : Nat.Prime 8681 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 5, 7, 31] }])

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert147481 : Nat.Prime 147481 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 1229] }]) [cert1229]

theorem cert1283 : Nat.Prime 1283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 641] }])

theorem cert120165781 : Nat.Prime 120165781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 223, 1283] }]) [cert1283]

theorem cert3999999999924373667 : Nat.Prime 3999999999924373667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 8681, 147481, 120165781] }]) [cert8681, cert147481, cert120165781]

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert574733 : Nat.Prime 574733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 2711] }]) [cert2711]

theorem cert436151080109 : Nat.Prime 436151080109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 193, 983, 574733] }]) [cert574733]

theorem cert3999999999924373607 : Nat.Prime 3999999999924373607 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 29, 461, 436151080109] }]) [cert436151080109]

theorem cert1004671 : Nat.Prime 1004671 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])

theorem cert6857 : Nat.Prime 6857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 857] }])

theorem cert10957 : Nat.Prime 10957 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 83] }])

theorem cert150264299 : Nat.Prime 150264299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6857, 10957] }]) [cert6857, cert10957]

theorem cert4808457569 : Nat.Prime 4808457569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 150264299] }]) [cert150264299]

theorem cert3999999999924373573 : Nat.Prime 3999999999924373573 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23, 1004671, 4808457569] }]) [cert1004671, cert4808457569]

theorem cert50359 : Nat.Prime 50359 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 109] }])

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert17669 : Nat.Prime 17669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 631] }])

theorem cert86118707 : Nat.Prime 86118707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2437, 17669] }]) [cert2437, cert17669]

theorem cert4484304932650643 : Nat.Prime 4484304932650643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47, 50359, 86118707] }]) [cert50359, cert86118707]

theorem cert1999999999962186779 : Nat.Prime 1999999999962186779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 223, 4484304932650643] }]) [cert4484304932650643]

theorem cert3999999999924373559 : Nat.Prime 3999999999924373559 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1999999999962186779] }]) [cert1999999999962186779]

theorem cert6277 : Nat.Prime 6277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 523] }])

theorem cert17389 : Nat.Prime 17389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23] }])

theorem cert125896361 : Nat.Prime 125896361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 181, 17389] }]) [cert17389]

theorem cert395314573541 : Nat.Prime 395314573541 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 157, 125896361] }]) [cert125896361]

theorem cert64516129031038283 : Nat.Prime 64516129031038283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 6277, 395314573541] }]) [cert6277, cert395314573541]

theorem cert3999999999924373547 : Nat.Prime 3999999999924373547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 64516129031038283] }]) [cert64516129031038283]

theorem cert1009537 : Nat.Prime 1009537 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 11, 239] }])

theorem cert16608593 : Nat.Prime 16608593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 13, 17, 61] }])

theorem cert1441961067023927 : Nat.Prime 1441961067023927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 1009537, 16608593] }]) [cert1009537, cert16608593]

theorem cert3999999999924373499 : Nat.Prime 3999999999924373499 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 19, 73, 1441961067023927] }]) [cert1441961067023927]

theorem cert241061 : Nat.Prime 241061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 709] }])

theorem cert84776332481 : Nat.Prime 84776332481 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 5, 7, 157, 241061] }]) [cert241061]

theorem cert3999999999924373381 : Nat.Prime 3999999999924373381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 241, 251, 84776332481] }]) [cert84776332481]

theorem cert47111 : Nat.Prime 47111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 673] }])

theorem cert1224887 : Nat.Prime 1224887 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 13, 47111] }]) [cert47111]

theorem cert699618707791 : Nat.Prime 699618707791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 79, 241, 1224887] }]) [cert1224887]

theorem cert36380172805133 : Nat.Prime 36380172805133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 699618707791] }]) [cert699618707791]

theorem cert3999999999924373351 : Nat.Prime 3999999999924373351 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 733, 36380172805133] }]) [cert36380172805133]

theorem cert14869 : Nat.Prime 14869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 59] }])

theorem cert58111 : Nat.Prime 58111 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 13, 149] }])

theorem cert5591 : Nat.Prime 5591 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 13, 43] }])

theorem cert8386501 : Nat.Prime 8386501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 5591] }]) [cert5591]

theorem cert5848175515333 : Nat.Prime 5848175515333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 58111, 8386501] }]) [cert58111, cert8386501]

theorem cert3999999999924373343 : Nat.Prime 3999999999924373343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 14869, 5848175515333] }]) [cert14869, cert5848175515333]

theorem cert188147 : Nat.Prime 188147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 89, 151] }])

theorem cert1505177 : Nat.Prime 1505177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 188147] }]) [cert188147]

theorem cert6449 : Nat.Prime 6449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])

theorem cert3534053 : Nat.Prime 3534053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 6449] }]) [cert6449]

theorem cert63273684913 : Nat.Prime 63273684913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 373, 3534053] }]) [cert3534053]

theorem cert3999999999924373243 : Nat.Prime 3999999999924373243 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 1505177, 63273684913] }]) [cert1505177, cert63273684913]

theorem cert10608001 : Nat.Prime 10608001 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 13, 17] }])

theorem cert63648007 : Nat.Prime 63648007 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 10608001] }]) [cert10608001]

theorem cert542821 : Nat.Prime 542821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 83, 109] }])

theorem cert872856169 : Nat.Prime 872856169 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67, 542821] }]) [cert542821]

theorem cert3999999999924373177 : Nat.Prime 3999999999924373177 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 63648007, 872856169] }]) [cert63648007, cert872856169]

theorem cert4019 : Nat.Prime 4019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41] }])

theorem cert8039 : Nat.Prime 8039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 4019] }]) [cert4019]

theorem cert4271 : Nat.Prime 4271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61] }])

theorem cert2141 : Nat.Prime 2141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 107] }])

theorem cert42821 : Nat.Prime 42821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 2141] }]) [cert2141]

theorem cert856421 : Nat.Prime 856421 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 42821] }]) [cert42821]

theorem cert58524385457 : Nat.Prime 58524385457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4271, 856421] }]) [cert4271, cert856421]

theorem cert3999999999924373147 : Nat.Prime 3999999999924373147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 109, 8039, 58524385457] }]) [cert8039, cert58524385457]

theorem cert6011 : Nat.Prime 6011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 601] }])

theorem cert1677552584951 : Nat.Prime 1677552584951 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 163, 283, 6011] }]) [cert6011]

theorem cert3999999999924373127 : Nat.Prime 3999999999924373127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 59, 167, 1677552584951] }]) [cert1677552584951]

theorem cert2971 : Nat.Prime 2971 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 11] }])

theorem cert142609 : Nat.Prime 142609 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 2971] }]) [cert2971]

theorem cert480769230760141 : Nat.Prime 480769230760141 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 71, 131, 863, 142609] }]) [cert142609]

theorem cert3999999999924373121 : Nat.Prime 3999999999924373121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 480769230760141] }]) [cert480769230760141]

theorem cert6607 : Nat.Prime 6607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 367] }])

theorem cert73693 : Nat.Prime 73693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 89] }])

theorem cert294773 : Nat.Prime 294773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73693] }]) [cert73693]

theorem cert1723 : Nat.Prime 1723 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 41] }])

theorem cert699539 : Nat.Prime 699539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 1723] }]) [cert1723]

theorem cert5449591280550917 : Nat.Prime 5449591280550917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6607, 294773, 699539] }]) [cert6607, cert294773, cert699539]

theorem cert3999999999924373079 : Nat.Prime 3999999999924373079 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 367, 5449591280550917] }]) [cert5449591280550917]

theorem cert1607 : Nat.Prime 1607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 73] }])

theorem cert736007 : Nat.Prime 736007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 229, 1607] }]) [cert1607]

theorem cert44809 : Nat.Prime 44809 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1867] }]) [cert1867]

theorem cert291437737 : Nat.Prime 291437737 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 271, 44809] }]) [cert44809]

theorem cert3999999999924373033 : Nat.Prime 3999999999924373033 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 37, 736007, 291437737] }]) [cert736007, cert291437737]

theorem cert3301 : Nat.Prime 3301 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11] }])

theorem cert625033 : Nat.Prime 625033 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 8681] }]) [cert8681]

theorem cert103755479 : Nat.Prime 103755479 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 83, 625033] }]) [cert625033]

theorem cert1465201465173763 : Nat.Prime 1465201465173763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 31, 3301, 103755479] }]) [cert3301, cert103755479]

theorem cert3999999999924372991 : Nat.Prime 3999999999924372991 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13, 1465201465173763] }]) [cert1465201465173763]

theorem cert3797 : Nat.Prime 3797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 73] }])

theorem cert85411 : Nat.Prime 85411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 73] }])

theorem cert854111 : Nat.Prime 854111 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 85411] }]) [cert85411]

theorem cert52954883 : Nat.Prime 52954883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 854111] }]) [cert854111]

theorem cert14477017734073 : Nat.Prime 14477017734073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3797, 52954883] }]) [cert3797, cert52954883]

theorem cert1302931596066571 : Nat.Prime 1302931596066571 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 14477017734073] }]) [cert14477017734073]

theorem cert3999999999924372971 : Nat.Prime 3999999999924372971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 307, 1302931596066571] }]) [cert1302931596066571]

theorem cert886069 : Nat.Prime 886069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 151, 163] }])

theorem cert3169 : Nat.Prime 3169 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert282145069961 : Nat.Prime 282145069961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 131, 1307, 3169] }]) [cert1307, cert3169]

theorem cert499999999990546619 : Nat.Prime 499999999990546619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 886069, 282145069961] }]) [cert886069, cert282145069961]

theorem cert3999999999924372953 : Nat.Prime 3999999999924372953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999990546619] }]) [cert499999999990546619]

theorem cert3643 : Nat.Prime 3643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 607] }])

theorem cert53960117 : Nat.Prime 53960117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 3643] }]) [cert3643]

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert37057 : Nat.Prime 37057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 193] }])

theorem cert123548039 : Nat.Prime 123548039 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 1667, 37057] }]) [cert1667, cert37057]

theorem cert247096079 : Nat.Prime 247096079 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 123548039] }]) [cert123548039]

theorem cert133333333330812431 : Nat.Prime 133333333330812431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 53960117, 247096079] }]) [cert53960117, cert247096079]

theorem cert3999999999924372931 : Nat.Prime 3999999999924372931 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 133333333330812431] }]) [cert133333333330812431]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert12157 : Nat.Prime 12157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1013] }]) [cert1013]

theorem cert3499 : Nat.Prime 3499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 53] }])

theorem cert13997 : Nat.Prime 13997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3499] }]) [cert3499]

theorem cert3999999999924372929 : Nat.Prime 3999999999924372929 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 19, 23, 109, 701, 12157, 13997] }]) [cert12157, cert13997]

theorem cert5981 : Nat.Prime 5981 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 23] }])

theorem cert41113 : Nat.Prime 41113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 571] }])

theorem cert218310031 : Nat.Prime 218310031 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 59, 41113] }]) [cert41113]

theorem cert3999999999924372883 : Nat.Prime 3999999999924372883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 79, 281, 5981, 218310031] }]) [cert5981, cert218310031]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert9547 : Nat.Prime 9547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 43] }])

theorem cert2687 : Nat.Prime 2687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 79] }])

theorem cert37619 : Nat.Prime 37619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2687] }]) [cert2687]

theorem cert549497347291 : Nat.Prime 549497347291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 9547, 37619] }]) [cert9547, cert37619]

theorem cert3296984083747 : Nat.Prime 3296984083747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 549497347291] }]) [cert549497347291]

theorem cert3999999999924372811 : Nat.Prime 3999999999924372811 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 37, 1093, 3296984083747] }]) [cert1093, cert3296984083747]

theorem cert15461 : Nat.Prime 15461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 773] }])

theorem cert92767 : Nat.Prime 92767 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 15461] }]) [cert15461]

theorem cert22820683 : Nat.Prime 22820683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 92767] }]) [cert92767]

theorem cert364801 : Nat.Prime 364801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19] }])

theorem cert24076867 : Nat.Prime 24076867 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 364801] }]) [cert364801]

theorem cert5494505494401611 : Nat.Prime 5494505494401611 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 22820683, 24076867] }]) [cert22820683, cert24076867]

theorem cert3999999999924372809 : Nat.Prime 3999999999924372809 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 13, 5494505494401611] }]) [cert5494505494401611]

theorem cert1213 : Nat.Prime 1213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert8273 : Nat.Prime 8273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 47] }])

theorem cert16547 : Nat.Prime 16547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8273] }]) [cert8273]

theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])

theorem cert10399 : Nat.Prime 10399 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1733] }]) [cert1733]

theorem cert57069713 : Nat.Prime 57069713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 10399] }]) [cert10399]

theorem cert99643718899 : Nat.Prime 99643718899 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 97, 57069713] }]) [cert57069713]

theorem cert3999999999924372779 : Nat.Prime 3999999999924372779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1213, 16547, 99643718899] }]) [cert1213, cert16547, cert99643718899]

theorem cert2411 : Nat.Prime 2411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 241] }])

theorem cert245107 : Nat.Prime 245107 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 89] }])

theorem cert32150205760709 : Nat.Prime 32150205760709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 67, 2411, 245107] }]) [cert2411, cert245107]

theorem cert2314814814771049 : Nat.Prime 2314814814771049 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 32150205760709] }]) [cert32150205760709]

theorem cert3999999999924372673 : Nat.Prime 3999999999924372673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2314814814771049] }]) [cert2314814814771049]

theorem cert17333 : Nat.Prime 17333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 619] }])

theorem cert7655795437001 : Nat.Prime 7655795437001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 79, 5591, 17333] }]) [cert5591, cert17333]

theorem cert45934772622007 : Nat.Prime 45934772622007 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7655795437001] }]) [cert7655795437001]

theorem cert1286173633416197 : Nat.Prime 1286173633416197 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 45934772622007] }]) [cert45934772622007]

theorem cert3999999999924372671 : Nat.Prime 3999999999924372671 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 311, 1286173633416197] }]) [cert1286173633416197]

theorem cert1902469 : Nat.Prime 1902469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 61, 113] }])

theorem cert1468706069 : Nat.Prime 1468706069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 193, 1902469] }]) [cert1902469]

theorem cert11041732226743 : Nat.Prime 11041732226743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 179, 1468706069] }]) [cert1468706069]

theorem cert3999999999924372667 : Nat.Prime 3999999999924372667 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173, 349, 11041732226743] }]) [cert11041732226743]

theorem cert2539 : Nat.Prime 2539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])

theorem cert17791 : Nat.Prime 17791 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 593] }])

theorem cert320239 : Nat.Prime 320239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17791] }]) [cert17791]

theorem cert159617365249 : Nat.Prime 159617365249 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 59, 320239] }]) [cert320239]

theorem cert3999999999924372571 : Nat.Prime 3999999999924372571 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 47, 2539, 159617365249] }]) [cert2539, cert159617365249]

theorem cert19889 : Nat.Prime 19889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 113] }])

theorem cert6563371 : Nat.Prime 6563371 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 11, 19889] }]) [cert19889]

theorem cert5197 : Nat.Prime 5197 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 433] }])

theorem cert31183 : Nat.Prime 31183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5197] }]) [cert5197]

theorem cert542891 : Nat.Prime 542891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 233] }])

theorem cert33857940107 : Nat.Prime 33857940107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31183, 542891] }]) [cert31183, cert542891]

theorem cert3999999999924372547 : Nat.Prime 3999999999924372547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6563371, 33857940107] }]) [cert6563371, cert33857940107]

theorem cert22111 : Nat.Prime 22111 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 67] }])

theorem cert4663 : Nat.Prime 4663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 37] }])

theorem cert7591 : Nat.Prime 7591 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 23] }])

theorem cert1229743 : Nat.Prime 1229743 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7591] }]) [cert7591]

theorem cert126154415399 : Nat.Prime 126154415399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 4663, 1229743] }]) [cert4663, cert1229743]

theorem cert3999999999924372427 : Nat.Prime 3999999999924372427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 239, 22111, 126154415399] }]) [cert22111, cert126154415399]

theorem cert602621 : Nat.Prime 602621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 1039] }]) [cert1039]

theorem cert45319 : Nat.Prime 45319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 83] }])

theorem cert32267129 : Nat.Prime 32267129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89, 45319] }]) [cert45319]

theorem cert3999999999924372391 : Nat.Prime 3999999999924372391 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 6857, 602621, 32267129] }]) [cert6857, cert602621, cert32267129]

theorem cert9907 : Nat.Prime 9907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 127] }])

theorem cert178327 : Nat.Prime 178327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 9907] }]) [cert9907]

theorem cert8044049213341 : Nat.Prime 8044049213341 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 7, 67, 229, 178327] }]) [cert178327]

theorem cert3999999999924372343 : Nat.Prime 3999999999924372343 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 179, 463, 8044049213341] }]) [cert8044049213341]

theorem cert80783 : Nat.Prime 80783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 239] }])

theorem cert213193 : Nat.Prime 213193 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 47] }])

theorem cert3999999999924372331 : Nat.Prime 3999999999924372331 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 23, 29, 53, 73, 80783, 213193] }]) [cert80783, cert213193]

theorem cert5479 : Nat.Prime 5479 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 83] }])

theorem cert45103129 : Nat.Prime 45103129 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 5479] }]) [cert5479]

theorem cert3999999999924372289 : Nat.Prime 3999999999924372289 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 47, 193, 3917, 45103129] }]) [cert3917, cert45103129]

theorem cert2393 : Nat.Prime 2393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23] }])

theorem cert4787 : Nat.Prime 4787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2393] }]) [cert2393]

theorem cert114889 : Nat.Prime 114889 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 4787] }]) [cert4787]

theorem cert5021 : Nat.Prime 5021 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 251] }])

theorem cert6426881 : Nat.Prime 6426881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 5021] }]) [cert5021]

theorem cert5372872517 : Nat.Prime 5372872517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 6426881] }]) [cert6426881]

theorem cert222222222218020681 : Nat.Prime 222222222218020681 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 114889, 5372872517] }]) [cert114889, cert5372872517]

theorem cert3999999999924372259 : Nat.Prime 3999999999924372259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 222222222218020681] }]) [cert222222222218020681]

theorem cert49633 : Nat.Prime 49633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 47] }])

theorem cert8501 : Nat.Prime 8501 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17] }])

theorem cert918109 : Nat.Prime 918109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 8501] }]) [cert8501]

theorem cert1627 : Nat.Prime 1627 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 271] }])

theorem cert3657497 : Nat.Prime 3657497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 281, 1627] }]) [cert1627]

theorem cert3999999999924372217 : Nat.Prime 3999999999924372217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 49633, 918109, 3657497] }]) [cert49633, cert918109, cert3657497]

theorem cert2389 : Nat.Prime 2389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 199] }])

theorem cert29881 : Nat.Prime 29881 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 83] }])

theorem cert32141 : Nat.Prime 32141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1607] }]) [cert1607]

theorem cert192847 : Nat.Prime 192847 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 32141] }]) [cert32141]

theorem cert2616157387979 : Nat.Prime 2616157387979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 227, 29881, 192847] }]) [cert29881, cert192847]

theorem cert12499999999763663 : Nat.Prime 12499999999763663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2389, 2616157387979] }]) [cert2389, cert2616157387979]

theorem cert3999999999924372161 : Nat.Prime 3999999999924372161 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 12499999999763663] }]) [cert12499999999763663]

theorem cert3571 : Nat.Prime 3571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17] }])

theorem cert74555339 : Nat.Prime 74555339 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 13, 73, 3571] }]) [cert3571]

theorem cert2591 : Nat.Prime 2591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 37] }])

theorem cert331181621 : Nat.Prime 331181621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11, 83, 2591] }]) [cert2591]

theorem cert3999999999924372079 : Nat.Prime 3999999999924372079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 74555339, 331181621] }]) [cert74555339, cert331181621]

theorem cert1002451 : Nat.Prime 1002451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 41, 163] }])

theorem cert6551 : Nat.Prime 6551 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 131] }])

theorem cert799223 : Nat.Prime 799223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 61, 6551] }]) [cert6551]

theorem cert100702099 : Nat.Prime 100702099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 799223] }]) [cert799223]

theorem cert76923076921622539 : Nat.Prime 76923076921622539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 127, 1002451, 100702099] }]) [cert1002451, cert100702099]

theorem cert3999999999924372029 : Nat.Prime 3999999999924372029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 76923076921622539] }]) [cert76923076921622539]

theorem cert373661 : Nat.Prime 373661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 17, 157] }])

theorem cert747323 : Nat.Prime 747323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373661] }]) [cert373661]

theorem cert35083 : Nat.Prime 35083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1949] }]) [cert1949]

theorem cert210499 : Nat.Prime 210499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 35083] }]) [cert35083]

theorem cert7156967 : Nat.Prime 7156967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 210499] }]) [cert210499]

theorem cert278125434565733 : Nat.Prime 278125434565733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 747323, 7156967] }]) [cert747323, cert7156967]

theorem cert3999999999924372007 : Nat.Prime 3999999999924372007 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 47, 278125434565733] }]) [cert278125434565733]

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert2819 : Nat.Prime 2819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1409] }]) [cert1409]

theorem cert19926301 : Nat.Prime 19926301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 127, 523] }])

theorem cert6825938566423843 : Nat.Prime 6825938566423843 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 43, 157, 2819, 19926301] }]) [cert2819, cert19926301]

theorem cert3999999999924371999 : Nat.Prime 3999999999924371999 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 293, 6825938566423843] }]) [cert6825938566423843]

theorem cert3373 : Nat.Prime 3373 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 281] }])

theorem cert337301 : Nat.Prime 337301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3373] }]) [cert3373]

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert4824151 : Nat.Prime 4824151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 29, 1109] }]) [cert1109]

theorem cert28944907 : Nat.Prime 28944907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4824151] }]) [cert4824151]

theorem cert3999999999924371929 : Nat.Prime 3999999999924371929 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 43, 397, 337301, 28944907] }]) [cert337301, cert28944907]

theorem cert2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])

theorem cert1070243 : Nat.Prime 1070243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 239, 2239] }]) [cert2239]

theorem cert147631459907 : Nat.Prime 147631459907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 59, 167, 1070243] }]) [cert1070243]

theorem cert3999999999924371873 : Nat.Prime 3999999999924371873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 13, 31, 191, 147631459907] }]) [cert147631459907]

theorem cert13297 : Nat.Prime 13297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 277] }])

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert2099 : Nat.Prime 2099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1049] }]) [cert1049]

theorem cert50377 : Nat.Prime 50377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2099] }]) [cert2099]

theorem cert155866439 : Nat.Prime 155866439 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 13, 17, 50377] }]) [cert50377]

theorem cert1246931513 : Nat.Prime 1246931513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 155866439] }]) [cert155866439]

theorem cert2493863027 : Nat.Prime 2493863027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1246931513] }]) [cert1246931513]

end Rolled08Anchors
