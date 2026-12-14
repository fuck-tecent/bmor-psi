import Mathlib.Tactic.Primality
namespace Rolled14Anchors
theorem cert240007 : Nat.Prime 240007 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 17, 181] }])

theorem cert204857 : Nat.Prime 204857 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 883] }])

theorem cert7997207567 : Nat.Prime 7997207567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 131, 149, 204857] }]) [cert204857]

theorem cert3999999999974707397 : Nat.Prime 3999999999974707397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 521, 240007, 7997207567] }]) [cert240007, cert7997207567]

theorem cert76001 : Nat.Prime 76001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19] }])

theorem cert1601 : Nat.Prime 1601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert3203 : Nat.Prime 3203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1601] }]) [cert1601]

theorem cert1613 : Nat.Prime 1613 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])

theorem cert11369 : Nat.Prime 11369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 29] }])

theorem cert22739 : Nat.Prime 22739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11369] }]) [cert11369]

theorem cert146712029 : Nat.Prime 146712029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1613, 22739] }]) [cert1613, cert22739]

theorem cert1879674515549 : Nat.Prime 1879674515549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3203, 146712029] }]) [cert3203, cert146712029]

theorem cert3999999999974707373 : Nat.Prime 3999999999974707373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 76001, 1879674515549] }]) [cert76001, cert1879674515549]

theorem cert22541 : Nat.Prime 22541 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 23] }])

theorem cert74297 : Nat.Prime 74297 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 251] }])

theorem cert1040159 : Nat.Prime 1040159 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 7, 74297] }]) [cert74297]

theorem cert43686679 : Nat.Prime 43686679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 1040159] }]) [cert1040159]

theorem cert5679268271 : Nat.Prime 5679268271 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 13, 43686679] }]) [cert43686679]

theorem cert3999999999974707307 : Nat.Prime 3999999999974707307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 919, 22541, 5679268271] }]) [cert22541, cert5679268271]

theorem cert7817 : Nat.Prime 7817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 977] }])

theorem cert12377 : Nat.Prime 12377 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 13, 17] }])

theorem cert2203 : Nat.Prime 2203 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367] }])

theorem cert26437 : Nat.Prime 26437 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2203] }]) [cert2203]

theorem cert9816322471 : Nat.Prime 9816322471 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 12377, 26437] }]) [cert12377, cert26437]

theorem cert3999999999974707297 : Nat.Prime 3999999999974707297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 181, 7817, 9816322471] }]) [cert7817, cert9816322471]

theorem cert2659 : Nat.Prime 2659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 443] }])

theorem cert6089 : Nat.Prime 6089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 761] }])

theorem cert2072897 : Nat.Prime 2072897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 661] }])

theorem cert3999999999974707249 : Nat.Prime 3999999999974707249 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 13, 191, 2659, 6089, 2072897] }]) [cert2659, cert6089, cert2072897]

theorem cert3019 : Nat.Prime 3019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 503] }])

theorem cert11981 : Nat.Prime 11981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 599] }])

theorem cert19391 : Nat.Prime 19391 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7, 277] }])

theorem cert38783 : Nat.Prime 38783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19391] }]) [cert19391]

theorem cert237619 : Nat.Prime 237619 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 43, 307] }])

theorem cert3999999999974707237 : Nat.Prime 3999999999974707237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3019, 11981, 38783, 237619] }]) [cert3019, cert11981, cert38783, cert237619]

theorem cert12601 : Nat.Prime 12601 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7] }])

theorem cert277223 : Nat.Prime 277223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 12601] }]) [cert12601]

theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert7459 : Nat.Prime 7459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 113] }])

theorem cert34937957 : Nat.Prime 34937957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1171, 7459] }]) [cert1171, cert7459]

theorem cert213083315575043 : Nat.Prime 213083315575043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 277223, 34937957] }]) [cert277223, cert34937957]

theorem cert1999999999987353599 : Nat.Prime 1999999999987353599 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 19, 213083315575043] }]) [cert213083315575043]

theorem cert3999999999974707199 : Nat.Prime 3999999999974707199 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1999999999987353599] }]) [cert1999999999987353599]

theorem cert75041 : Nat.Prime 75041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 67] }])

theorem cert150083 : Nat.Prime 150083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 75041] }]) [cert75041]

theorem cert15127733 : Nat.Prime 15127733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 97, 127, 307] }])

theorem cert90766399 : Nat.Prime 90766399 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 15127733] }]) [cert15127733]

theorem cert16129032257962529 : Nat.Prime 16129032257962529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 150083, 90766399] }]) [cert150083, cert90766399]

theorem cert3999999999974707193 : Nat.Prime 3999999999974707193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 16129032257962529] }]) [cert16129032257962529]

theorem cert1741 : Nat.Prime 1741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])

theorem cert38303 : Nat.Prime 38303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 1741] }]) [cert1741]

theorem cert1973 : Nat.Prime 1973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])

theorem cert497197 : Nat.Prime 497197 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1973] }]) [cert1973]

theorem cert380882733821 : Nat.Prime 380882733821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 38303, 497197] }]) [cert38303, cert497197]

theorem cert761765467643 : Nat.Prime 761765467643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 380882733821] }]) [cert380882733821]

theorem cert201106083457753 : Nat.Prime 201106083457753 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 761765467643] }]) [cert761765467643]

theorem cert3999999999974707171 : Nat.Prime 3999999999974707171 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 17, 201106083457753] }]) [cert201106083457753]

theorem cert60029 : Nat.Prime 60029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 349] }])

theorem cert5042437 : Nat.Prime 5042437 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 60029] }]) [cert60029]

theorem cert98389 : Nat.Prime 98389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 911] }])

theorem cert100160003 : Nat.Prime 100160003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509, 98389] }]) [cert98389]

theorem cert1010101010094623 : Nat.Prime 1010101010094623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5042437, 100160003] }]) [cert5042437, cert100160003]

theorem cert133333333332490237 : Nat.Prime 133333333332490237 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 1010101010094623] }]) [cert1010101010094623]

theorem cert3999999999974707111 : Nat.Prime 3999999999974707111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 133333333332490237] }]) [cert133333333332490237]

theorem cert1303 : Nat.Prime 1303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

theorem cert1481 : Nat.Prime 1481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37] }])

theorem cert145139 : Nat.Prime 145139 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 1481] }]) [cert1481]

theorem cert98689 : Nat.Prime 98689 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 257] }])

theorem cert2643878311 : Nat.Prime 2643878311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 19, 47, 98689] }]) [cert98689]

theorem cert3999999999974707097 : Nat.Prime 3999999999974707097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1303, 145139, 2643878311] }]) [cert1303, cert145139, cert2643878311]

theorem cert2593 : Nat.Prime 2593 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3] }])

theorem cert15227 : Nat.Prime 15227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 331] }])

theorem cert668999 : Nat.Prime 668999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 47, 647] }])

theorem cert3999999999974707049 : Nat.Prime 3999999999974707049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 823, 2593, 15227, 668999] }]) [cert2593, cert15227, cert668999]

theorem cert8213063 : Nat.Prime 8213063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 13, 47] }])

theorem cert249863 : Nat.Prime 249863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 271, 461] }])

theorem cert8995069 : Nat.Prime 8995069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 249863] }]) [cert249863]

theorem cert431763313 : Nat.Prime 431763313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 8995069] }]) [cert8995069]

theorem cert3999999999974707033 : Nat.Prime 3999999999974707033 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47, 8213063, 431763313] }]) [cert8213063, cert431763313]

theorem cert1721 : Nat.Prime 1721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43] }])

theorem cert330433 : Nat.Prime 330433 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 1721] }]) [cert1721]

theorem cert1982599 : Nat.Prime 1982599 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 330433] }]) [cert330433]

theorem cert11353 : Nat.Prime 11353 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 43] }])

theorem cert45413 : Nat.Prime 45413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11353] }]) [cert11353]

theorem cert736871339 : Nat.Prime 736871339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 61, 45413] }]) [cert45413]

theorem cert3999999999974707019 : Nat.Prime 3999999999974707019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 1982599, 736871339] }]) [cert1982599, cert736871339]

theorem cert5381 : Nat.Prime 5381 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 269] }])

theorem cert68483 : Nat.Prime 68483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 97, 353] }])

theorem cert22900021 : Nat.Prime 22900021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 13, 17, 157] }])

theorem cert3999999999974706943 : Nat.Prime 3999999999974706943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79, 5381, 68483, 22900021] }]) [cert5381, cert68483, cert22900021]

theorem cert8713 : Nat.Prime 8713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])

theorem cert2910143 : Nat.Prime 2910143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 167, 8713] }]) [cert8713]

theorem cert16249 : Nat.Prime 16249 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 677] }])

theorem cert1169929 : Nat.Prime 1169929 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 16249] }]) [cert16249]

theorem cert11699291 : Nat.Prime 11699291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1169929] }]) [cert1169929]

theorem cert3999999999974706919 : Nat.Prime 3999999999974706919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 61, 107, 2910143, 11699291] }]) [cert2910143, cert11699291]

theorem cert67289 : Nat.Prime 67289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 647] }])

theorem cert7937 : Nat.Prime 7937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31] }])

theorem cert142867 : Nat.Prime 142867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7937] }]) [cert7937]

theorem cert1428671 : Nat.Prime 1428671 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 142867] }]) [cert142867]

theorem cert117647058822785497 : Nat.Prime 117647058822785497 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23, 739, 67289, 1428671] }]) [cert67289, cert1428671]

theorem cert3999999999974706899 : Nat.Prime 3999999999974706899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 117647058822785497] }]) [cert117647058822785497]

theorem cert29683 : Nat.Prime 29683 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 97] }])

theorem cert1361 : Nat.Prime 1361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert1753 : Nat.Prime 1753 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 73] }])

theorem cert8102288869 : Nat.Prime 8102288869 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 283, 1361, 1753] }]) [cert1361, cert1753]

theorem cert1247752485827 : Nat.Prime 1247752485827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 8102288869] }]) [cert8102288869]

theorem cert3999999999974706829 : Nat.Prime 3999999999974706829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29683, 1247752485827] }]) [cert29683, cert1247752485827]

theorem cert2069 : Nat.Prime 2069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47] }])

theorem cert4139 : Nat.Prime 4139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2069] }]) [cert2069]

theorem cert173839 : Nat.Prime 173839 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 4139] }]) [cert4139]

theorem cert1738391 : Nat.Prime 1738391 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 173839] }]) [cert173839]

theorem cert2141 : Nat.Prime 2141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 107] }])

theorem cert3275731 : Nat.Prime 3275731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 2141] }]) [cert2141]

theorem cert58963159 : Nat.Prime 58963159 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 3275731] }]) [cert3275731]

theorem cert1415115817 : Nat.Prime 1415115817 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 58963159] }]) [cert58963159]

theorem cert3999999999974706823 : Nat.Prime 3999999999974706823 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 271, 1738391, 1415115817] }]) [cert1738391, cert1415115817]

theorem cert7487 : Nat.Prime 7487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 197] }])

theorem cert179689 : Nat.Prime 179689 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7487] }]) [cert7487]

theorem cert169267039 : Nat.Prime 169267039 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 157, 179689] }]) [cert179689]

theorem cert3999999999974706817 : Nat.Prime 3999999999974706817 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 19, 523, 563, 169267039] }]) [cert169267039]

theorem cert3631 : Nat.Prime 3631 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 5, 11] }])

theorem cert666019 : Nat.Prime 666019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163, 227] }])

theorem cert6660191 : Nat.Prime 6660191 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 666019] }]) [cert666019]

theorem cert2317746469 : Nat.Prime 2317746469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 6660191] }]) [cert6660191]

theorem cert3999999999974706701 : Nat.Prime 3999999999974706701 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 97, 3631, 2317746469] }]) [cert3631, cert2317746469]

theorem cert6007 : Nat.Prime 6007 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 13] }])

theorem cert1999 : Nat.Prime 1999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37] }])

theorem cert10407129833 : Nat.Prime 10407129833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 67, 883, 1999] }]) [cert1999]

theorem cert125031257813663 : Nat.Prime 125031257813663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 6007, 10407129833] }]) [cert6007, cert10407129833]

theorem cert3999999999974706697 : Nat.Prime 3999999999974706697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 43, 125031257813663] }]) [cert125031257813663]

theorem cert3727 : Nat.Prime 3727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23] }])

theorem cert239497021 : Nat.Prime 239497021 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 17, 3727] }]) [cert3727]

theorem cert712743134497 : Nat.Prime 712743134497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 239497021] }]) [cert239497021]

theorem cert2850972537989 : Nat.Prime 2850972537989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 712743134497] }]) [cert712743134497]

theorem cert3999999999974706671 : Nat.Prime 3999999999974706671 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 173, 811, 2850972537989] }]) [cert2850972537989]

theorem cert3701 : Nat.Prime 3701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37] }])

theorem cert1223 : Nat.Prime 1223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])

theorem cert2447 : Nat.Prime 2447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1223] }]) [cert1223]

theorem cert19577 : Nat.Prime 19577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2447] }]) [cert2447]

theorem cert129090739 : Nat.Prime 129090739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 157, 19577] }]) [cert19577]

theorem cert955529650079 : Nat.Prime 955529650079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3701, 129090739] }]) [cert3701, cert129090739]

theorem cert3999999999974706641 : Nat.Prime 3999999999974706641 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11, 67, 71, 955529650079] }]) [cert955529650079]

theorem cert4793 : Nat.Prime 4793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 599] }])

theorem cert1801 : Nat.Prime 1801 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert1955887 : Nat.Prime 1955887 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 181, 1801] }]) [cert1801]

theorem cert266000633 : Nat.Prime 266000633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 1955887] }]) [cert1955887]

theorem cert12749410339691 : Nat.Prime 12749410339691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 4793, 266000633] }]) [cert4793, cert266000633]

theorem cert76496462038147 : Nat.Prime 76496462038147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 12749410339691] }]) [cert12749410339691]

theorem cert3999999999974706631 : Nat.Prime 3999999999974706631 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 83, 76496462038147] }]) [cert76496462038147]

theorem cert35251 : Nat.Prime 35251 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 47] }])

theorem cert31020881 : Nat.Prime 31020881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 35251] }]) [cert35251]

theorem cert39027059 : Nat.Prime 39027059 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 43, 241, 269] }])

theorem cert3999999999974706617 : Nat.Prime 3999999999974706617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 59, 31020881, 39027059] }]) [cert31020881, cert39027059]

theorem cert149873 : Nat.Prime 149873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 19, 29] }])

theorem cert65881 : Nat.Prime 65881 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 61] }])

theorem cert395287 : Nat.Prime 395287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 65881] }]) [cert65881]

theorem cert54101 : Nat.Prime 54101 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 541] }])

theorem cert108203 : Nat.Prime 108203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 54101] }]) [cert54101]

theorem cert2596873 : Nat.Prime 2596873 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 108203] }]) [cert108203]

theorem cert3999999999974706599 : Nat.Prime 3999999999974706599 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 149873, 395287, 2596873] }]) [cert149873, cert395287, cert2596873]

theorem cert1061 : Nat.Prime 1061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53] }])

theorem cert157133 : Nat.Prime 157133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 241] }])

theorem cert39597517 : Nat.Prime 39597517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 157133] }]) [cert157133]

theorem cert22014793941389 : Nat.Prime 22014793941389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 131, 1061, 39597517] }]) [cert1061, cert39597517]

theorem cert44029587882779 : Nat.Prime 44029587882779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 22014793941389] }]) [cert22014793941389]

theorem cert3999999999974706593 : Nat.Prime 3999999999974706593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 167, 44029587882779] }]) [cert44029587882779]

theorem cert1063 : Nat.Prime 1063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59] }])

theorem cert7151 : Nat.Prime 7151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 13] }])

theorem cert14303 : Nat.Prime 14303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7151] }]) [cert7151]

theorem cert29327 : Nat.Prime 29327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 31, 43] }])

theorem cert46723 : Nat.Prime 46723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 599] }])

theorem cert43847853473 : Nat.Prime 43847853473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29327, 46723] }]) [cert29327, cert46723]

theorem cert3999999999974706583 : Nat.Prime 3999999999974706583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1063, 14303, 43847853473] }]) [cert1063, cert14303, cert43847853473]

theorem cert894643 : Nat.Prime 894643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 179] }])

theorem cert1424723 : Nat.Prime 1424723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 37, 1481] }]) [cert1481]

theorem cert1569097 : Nat.Prime 1569097 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19, 31, 37] }])

theorem cert3999999999974706467 : Nat.Prime 3999999999974706467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 894643, 1424723, 1569097] }]) [cert894643, cert1424723, cert1569097]

theorem cert6053 : Nat.Prime 6053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 89] }])

theorem cert21881 : Nat.Prime 21881 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 547] }])

theorem cert393859 : Nat.Prime 393859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 21881] }]) [cert21881]

theorem cert729512729263 : Nat.Prime 729512729263 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 6053, 393859] }]) [cert6053, cert393859]

theorem cert3999999999974706457 : Nat.Prime 3999999999974706457 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 17, 89, 151, 729512729263] }]) [cert729512729263]

theorem cert5237 : Nat.Prime 5237 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 17] }])

theorem cert8243 : Nat.Prime 8243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 317] }])

theorem cert16487 : Nat.Prime 16487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 8243] }]) [cert8243]

theorem cert57301 : Nat.Prime 57301 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 191] }])

theorem cert51014965699 : Nat.Prime 51014965699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 16487, 57301] }]) [cert16487, cert57301]

theorem cert3999999999974706437 : Nat.Prime 3999999999974706437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 197, 5237, 51014965699] }]) [cert5237, cert51014965699]

theorem cert1889 : Nat.Prime 1889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59] }])

theorem cert3779 : Nat.Prime 3779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1889] }]) [cert1889]

theorem cert7559 : Nat.Prime 7559 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3779] }]) [cert3779]

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert24793 : Nat.Prime 24793 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1033] }]) [cert1033]

theorem cert2231371 : Nat.Prime 2231371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 24793] }]) [cert24793]

theorem cert4999999999968383 : Nat.Prime 4999999999968383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29, 269, 7559, 2231371] }]) [cert7559, cert2231371]

theorem cert3999999999974706401 : Nat.Prime 3999999999974706401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 4999999999968383] }]) [cert4999999999968383]

theorem cert2861 : Nat.Prime 2861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 13] }])

theorem cert164117 : Nat.Prime 164117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 89, 461] }])

theorem cert2713 : Nat.Prime 2713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 113] }])

theorem cert10853 : Nat.Prime 10853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2713] }]) [cert2713]

theorem cert5144323 : Nat.Prime 5144323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 79, 10853] }]) [cert10853]

theorem cert185195629 : Nat.Prime 185195629 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5144323] }]) [cert5144323]

theorem cert3999999999974706359 : Nat.Prime 3999999999974706359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 23, 2861, 164117, 185195629] }]) [cert2861, cert164117, cert185195629]

theorem cert35227 : Nat.Prime 35227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 103] }])

theorem cert7904445623 : Nat.Prime 7904445623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 151, 743, 35227] }]) [cert35227]

theorem cert666666666662451053 : Nat.Prime 666666666662451053 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23, 97, 727, 7904445623] }]) [cert7904445623]

theorem cert3999999999974706319 : Nat.Prime 3999999999974706319 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 666666666662451053] }]) [cert666666666662451053]

theorem cert3999999999974706313 : Nat.Prime 3999999999974706313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 23, 97, 727, 7904445623] }]) [cert7904445623]

theorem cert79841 : Nat.Prime 79841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 499] }])

theorem cert5653 : Nat.Prime 5653 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 157] }])

theorem cert1820267 : Nat.Prime 1820267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23, 5653] }]) [cert5653]

theorem cert364053401 : Nat.Prime 364053401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1820267] }]) [cert1820267]

theorem cert728106803 : Nat.Prime 728106803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 364053401] }]) [cert364053401]

theorem cert232531101033293 : Nat.Prime 232531101033293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79841, 728106803] }]) [cert79841, cert728106803]

theorem cert3999999999974706187 : Nat.Prime 3999999999974706187 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 61, 232531101033293] }]) [cert232531101033293]

theorem cert3407 : Nat.Prime 3407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 131] }])

theorem cert81163 : Nat.Prime 81163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 167] }])

theorem cert120544811 : Nat.Prime 120544811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 97, 151, 823] }])

theorem cert3999999999974706121 : Nat.Prime 3999999999974706121 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 3407, 81163, 120544811] }]) [cert3407, cert81163, cert120544811]

theorem cert34283 : Nat.Prime 34283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 281] }])

theorem cert658069 : Nat.Prime 658069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 31, 61] }])

theorem cert1266431 : Nat.Prime 1266431 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 29, 397] }])

theorem cert2532863 : Nat.Prime 2532863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1266431] }]) [cert1266431]

theorem cert3999999999974706071 : Nat.Prime 3999999999974706071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 34283, 658069, 2532863] }]) [cert34283, cert658069, cert2532863]

theorem cert1597 : Nat.Prime 1597 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 19] }])

theorem cert47911 : Nat.Prime 47911 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1597] }]) [cert1597]

theorem cert862399 : Nat.Prime 862399 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 47911] }]) [cert47911]

theorem cert3449597 : Nat.Prime 3449597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 862399] }]) [cert862399]

theorem cert520544187301 : Nat.Prime 520544187301 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 503, 3449597] }]) [cert3449597]

theorem cert3999999999974706067 : Nat.Prime 3999999999974706067 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 619, 2069, 520544187301] }]) [cert2069, cert520544187301]

theorem cert2671 : Nat.Prime 2671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 89] }])

theorem cert13781653 : Nat.Prime 13781653 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83, 101, 137] }])

theorem cert6773186309993 : Nat.Prime 6773186309993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 2671, 13781653] }]) [cert2671, cert13781653]

theorem cert3999999999974706053 : Nat.Prime 3999999999974706053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 41, 277, 6773186309993] }]) [cert6773186309993]

theorem cert146581 : Nat.Prime 146581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 349] }])

theorem cert295319 : Nat.Prime 295319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 149, 991] }])

theorem cert3298122593 : Nat.Prime 3298122593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 349, 295319] }]) [cert295319]

theorem cert3999999999974706043 : Nat.Prime 3999999999974706043 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 197, 146581, 3298122593] }]) [cert146581, cert3298122593]

theorem cert16729 : Nat.Prime 16729 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 17, 41] }])

theorem cert21613 : Nat.Prime 21613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1801] }]) [cert1801]

theorem cert145974203 : Nat.Prime 145974203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 307, 21613] }]) [cert21613]

theorem cert99999999999367651 : Nat.Prime 99999999999367651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 13, 16729, 145974203] }]) [cert16729, cert145974203]

theorem cert3999999999974706041 : Nat.Prime 3999999999974706041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 99999999999367651] }]) [cert99999999999367651]

theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])

theorem cert18379 : Nat.Prime 18379 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1021] }]) [cert1021]

theorem cert2205481 : Nat.Prime 2205481 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 18379] }]) [cert18379]

theorem cert649087 : Nat.Prime 649087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 251, 431] }])

theorem cert327139849 : Nat.Prime 327139849 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 649087] }]) [cert649087]

theorem cert3925678189 : Nat.Prime 3925678189 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 327139849] }]) [cert327139849]

theorem cert3999999999974705959 : Nat.Prime 3999999999974705959 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 11, 2205481, 3925678189] }]) [cert2205481, cert3925678189]

theorem cert4691 : Nat.Prime 4691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 67] }])

theorem cert2251681 : Nat.Prime 2251681 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 4691] }]) [cert4691]

theorem cert5519 : Nat.Prime 5519 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 31, 89] }])

theorem cert77267 : Nat.Prime 77267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 5519] }]) [cert5519]

theorem cert61349999 : Nat.Prime 61349999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 397, 77267] }]) [cert77267]

theorem cert2331299963 : Nat.Prime 2331299963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 61349999] }]) [cert61349999]

theorem cert3999999999974705887 : Nat.Prime 3999999999974705887 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 127, 2251681, 2331299963] }]) [cert2251681, cert2331299963]

end Rolled14Anchors
