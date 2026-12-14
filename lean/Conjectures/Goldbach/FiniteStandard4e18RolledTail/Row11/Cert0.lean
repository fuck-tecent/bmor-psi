import Mathlib.Tactic.Primality
namespace Rolled11Anchors
theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert2459 : Nat.Prime 2459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1229] }]) [cert1229]

theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])

theorem cert6619 : Nat.Prime 6619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1103] }]) [cert1103]

theorem cert2978551 : Nat.Prime 2978551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 6619] }]) [cert6619]

theorem cert2693 : Nat.Prime 2693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 673] }])

theorem cert5387 : Nat.Prime 5387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2693] }]) [cert2693]

theorem cert32323 : Nat.Prime 32323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5387] }]) [cert5387]

theorem cert517169 : Nat.Prime 517169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 32323] }]) [cert32323]

theorem cert22755437 : Nat.Prime 22755437 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 517169] }]) [cert517169]

theorem cert3999999999949541593 : Nat.Prime 3999999999949541593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2459, 2978551, 22755437] }]) [cert2459, cert2978551, cert22755437]

theorem cert5647 : Nat.Prime 5647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 941] }])

theorem cert1871 : Nat.Prime 1871 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

theorem cert93133 : Nat.Prime 93133 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 199] }])

theorem cert148811073923 : Nat.Prime 148811073923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 61, 1871, 93133] }]) [cert1871, cert93133]

theorem cert3999999999949541561 : Nat.Prime 3999999999949541561 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 17, 5647, 148811073923] }]) [cert5647, cert148811073923]

theorem cert10613 : Nat.Prime 10613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 379] }])

theorem cert5039 : Nat.Prime 5039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 229] }])

theorem cert7961621 : Nat.Prime 7961621 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 79, 5039] }]) [cert5039]

theorem cert906000623317 : Nat.Prime 906000623317 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 109, 7961621] }]) [cert7961621]

theorem cert3999999999949541537 : Nat.Prime 3999999999949541537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 10613, 906000623317] }]) [cert10613, cert906000623317]

theorem cert2677 : Nat.Prime 2677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])

theorem cert696651773 : Nat.Prime 696651773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 43, 89, 2677] }]) [cert2677]

theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])

theorem cert65581 : Nat.Prime 65581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1093] }]) [cert1093]

theorem cert3147889 : Nat.Prime 3147889 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 65581] }]) [cert65581]

theorem cert717718693 : Nat.Prime 717718693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 3147889] }]) [cert3147889]

theorem cert3999999999949541513 : Nat.Prime 3999999999949541513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 696651773, 717718693] }]) [cert696651773, cert717718693]

theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])

theorem cert2999 : Nat.Prime 2999 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 1499] }]) [cert1499]

theorem cert6798763 : Nat.Prime 6798763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137, 919] }])

theorem cert3999999999949541501 : Nat.Prime 3999999999949541501 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 53, 673, 2999, 6798763] }]) [cert2999, cert6798763]

theorem cert2633 : Nat.Prime 2633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47] }])

theorem cert3607 : Nat.Prime 3607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 601] }])

theorem cert57713 : Nat.Prime 57713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3607] }]) [cert3607]

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert3179107 : Nat.Prime 3179107 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 23, 1097] }]) [cert1097]

theorem cert366951604583 : Nat.Prime 366951604583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 57713, 3179107] }]) [cert57713, cert3179107]

theorem cert3999999999949541461 : Nat.Prime 3999999999949541461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23, 2633, 366951604583] }]) [cert2633, cert366951604583]

theorem cert3163 : Nat.Prime 3163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 31] }])

theorem cert1571 : Nat.Prime 1571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 157] }])

theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])

theorem cert37189 : Nat.Prime 37189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1033] }]) [cert1033]

theorem cert116847839 : Nat.Prime 116847839 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 1571, 37189] }]) [cert1571, cert37189]

theorem cert4421755923439 : Nat.Prime 4421755923439 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17, 53, 116847839] }]) [cert116847839]

theorem cert3999999999949541303 : Nat.Prime 3999999999949541303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 13, 3163, 4421755923439] }]) [cert3163, cert4421755923439]

theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])

theorem cert1931 : Nat.Prime 1931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])

theorem cert822607 : Nat.Prime 822607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71, 1931] }]) [cert1931]

theorem cert44805758077 : Nat.Prime 44805758077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 89, 822607] }]) [cert822607]

theorem cert2688345484621 : Nat.Prime 2688345484621 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 44805758077] }]) [cert44805758077]

theorem cert236574402646649 : Nat.Prime 236574402646649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 2688345484621] }]) [cert2688345484621]

theorem cert3999999999949541293 : Nat.Prime 3999999999949541293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1409, 236574402646649] }]) [cert1409, cert236574402646649]

theorem cert5011 : Nat.Prime 5011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 167] }])

theorem cert117133 : Nat.Prime 117133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 227] }])

theorem cert38738928559 : Nat.Prime 38738928559 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 11, 5011, 117133] }]) [cert5011, cert117133]

theorem cert666666666658256863 : Nat.Prime 666666666658256863 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 37, 67, 89, 38738928559] }]) [cert38738928559]

theorem cert3999999999949541179 : Nat.Prime 3999999999949541179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 666666666658256863] }]) [cert666666666658256863]

theorem cert1489 : Nat.Prime 1489 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31] }])

theorem cert11890733 : Nat.Prime 11890733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 31, 103] }])

theorem cert23781467 : Nat.Prime 23781467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11890733] }]) [cert11890733]

theorem cert4898982203 : Nat.Prime 4898982203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 23781467] }]) [cert23781467]

theorem cert68585750843 : Nat.Prime 68585750843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 4898982203] }]) [cert4898982203]

theorem cert4938174060697 : Nat.Prime 4938174060697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 68585750843] }]) [cert68585750843]

theorem cert3999999999949541153 : Nat.Prime 3999999999949541153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 1489, 4938174060697] }]) [cert1489, cert4938174060697]

theorem cert22273 : Nat.Prime 22273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29] }])

theorem cert16673 : Nat.Prime 16673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 521] }])

theorem cert33347 : Nat.Prime 33347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 16673] }]) [cert16673]

theorem cert466859 : Nat.Prime 466859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 33347] }]) [cert33347]

theorem cert90570647 : Nat.Prime 90570647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 97, 466859] }]) [cert466859]

theorem cert4034560041263 : Nat.Prime 4034560041263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 22273, 90570647] }]) [cert22273, cert90570647]

theorem cert3999999999949541143 : Nat.Prime 3999999999949541143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 373, 443, 4034560041263] }]) [cert4034560041263]

theorem cert3581 : Nat.Prime 3581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 179] }])

theorem cert1833473 : Nat.Prime 1833473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3581] }]) [cert3581]

theorem cert1642791809 : Nat.Prime 1642791809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1833473] }]) [cert1833473]

theorem cert266132273059 : Nat.Prime 266132273059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1642791809] }]) [cert1642791809]

theorem cert985221674864419 : Nat.Prime 985221674864419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 617, 266132273059] }]) [cert266132273059]

theorem cert3999999999949541141 : Nat.Prime 3999999999949541141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 29, 985221674864419] }]) [cert985221674864419]

theorem cert1487 : Nat.Prime 1487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 743] }])

theorem cert109481 : Nat.Prime 109481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 17, 23] }])

theorem cert1493 : Nat.Prime 1493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373] }])

theorem cert513593 : Nat.Prime 513593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 1493] }]) [cert1493]

theorem cert1535643071 : Nat.Prime 1535643071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 23, 513593] }]) [cert513593]

theorem cert12285144569 : Nat.Prime 12285144569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1535643071] }]) [cert1535643071]

theorem cert3999999999949541087 : Nat.Prime 3999999999949541087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1487, 109481, 12285144569] }]) [cert1487, cert109481, cert12285144569]

theorem cert2939 : Nat.Prime 2939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 113] }])

theorem cert1291 : Nat.Prime 1291 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43] }])

theorem cert90371 : Nat.Prime 90371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 1291] }]) [cert1291]

theorem cert1794406577 : Nat.Prime 1794406577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 73, 90371] }]) [cert90371]

theorem cert3999999999949541017 : Nat.Prime 3999999999949541017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 13, 17, 2939, 1794406577] }]) [cert2939, cert1794406577]

theorem cert16633 : Nat.Prime 16633 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 7, 11] }])

theorem cert15919 : Nat.Prime 15919 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 379] }])

theorem cert98283907 : Nat.Prime 98283907 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 15919] }]) [cert15919]

theorem cert19617074701573 : Nat.Prime 19617074701573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 16633, 98283907] }]) [cert16633, cert98283907]

theorem cert249999999996846313 : Nat.Prime 249999999996846313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 59, 19617074701573] }]) [cert19617074701573]

theorem cert3999999999949541009 : Nat.Prime 3999999999949541009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 249999999996846313] }]) [cert249999999996846313]

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert40009 : Nat.Prime 40009 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1667] }]) [cert1667]

theorem cert2711 : Nat.Prime 2711 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271] }])

theorem cert11597 : Nat.Prime 11597 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 223] }])

theorem cert999775050601 : Nat.Prime 999775050601 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 53, 2711, 11597] }]) [cert2711, cert11597]

theorem cert3999999999949540901 : Nat.Prime 3999999999949540901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 40009, 999775050601] }]) [cert40009, cert999775050601]

theorem cert1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])

theorem cert919811 : Nat.Prime 919811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 59, 1559] }]) [cert1559]

theorem cert38632063 : Nat.Prime 38632063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 919811] }]) [cert919811]

theorem cert5563 : Nat.Prime 5563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])

theorem cert202309 : Nat.Prime 202309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 733] }])

theorem cert51770468483 : Nat.Prime 51770468483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 5563, 202309] }]) [cert5563, cert202309]

theorem cert3999999999949540859 : Nat.Prime 3999999999949540859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 38632063, 51770468483] }]) [cert38632063, cert51770468483]

theorem cert11777 : Nat.Prime 11777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23] }])

theorem cert417493 : Nat.Prime 417493 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11597] }]) [cert11597]

theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert134513 : Nat.Prime 134513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1201] }]) [cert1201]

theorem cert5649547 : Nat.Prime 5649547 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 134513] }]) [cert134513]

theorem cert3999999999949540849 : Nat.Prime 3999999999949540849 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11777, 417493, 5649547] }]) [cert11777, cert417493, cert5649547]

theorem cert1907 : Nat.Prime 1907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 953] }])

theorem cert2713 : Nat.Prime 2713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 113] }])

theorem cert54181 : Nat.Prime 54181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 43] }])

theorem cert975259 : Nat.Prime 975259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 54181] }]) [cert54181]

theorem cert20345853259 : Nat.Prime 20345853259 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 61, 975259] }]) [cert975259]

theorem cert3999999999949540823 : Nat.Prime 3999999999949540823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 1907, 2713, 20345853259] }]) [cert1907, cert2713, cert20345853259]

theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])

theorem cert17891 : Nat.Prime 17891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1789] }]) [cert1789]

theorem cert1073461 : Nat.Prime 1073461 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17891] }]) [cert17891]

theorem cert30056909 : Nat.Prime 30056909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1073461] }]) [cert1073461]

theorem cert15643 : Nat.Prime 15643 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 79] }])

theorem cert235959013 : Nat.Prime 235959013 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 419, 15643] }]) [cert15643]

theorem cert3999999999949540789 : Nat.Prime 3999999999949540789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 30056909, 235959013] }]) [cert30056909, cert235959013]

theorem cert11617 : Nat.Prime 11617 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])

theorem cert587149 : Nat.Prime 587149 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 113, 433] }])

theorem cert41100431 : Nat.Prime 41100431 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 587149] }]) [cert587149]

theorem cert82200863 : Nat.Prime 82200863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41100431] }]) [cert41100431]

theorem cert30743122763 : Nat.Prime 30743122763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 17, 82200863] }]) [cert82200863]

theorem cert614862455261 : Nat.Prime 614862455261 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 30743122763] }]) [cert30743122763]

theorem cert3999999999949540721 : Nat.Prime 3999999999949540721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 11617, 614862455261] }]) [cert11617, cert614862455261]

theorem cert9277 : Nat.Prime 9277 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 773] }])

theorem cert166987 : Nat.Prime 166987 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 9277] }]) [cert9277]

theorem cert2273 : Nat.Prime 2273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71] }])

theorem cert4547 : Nat.Prime 4547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2273] }]) [cert2273]

theorem cert199616337397 : Nat.Prime 199616337397 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 41, 607, 4547] }]) [cert4547]

theorem cert3999999999949540681 : Nat.Prime 3999999999949540681 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 166987, 199616337397] }]) [cert166987, cert199616337397]

theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])

theorem cert1557709 : Nat.Prime 1557709 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 271, 479] }])

theorem cert65423779 : Nat.Prime 65423779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1557709] }]) [cert1557709]

theorem cert27408899669377 : Nat.Prime 27408899669377 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 1091, 65423779] }]) [cert1091, cert65423779]

theorem cert3999999999949540627 : Nat.Prime 3999999999949540627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 1871, 27408899669377] }]) [cert1871, cert27408899669377]

theorem cert2269 : Nat.Prime 2269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7] }])

theorem cert7877 : Nat.Prime 7877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 179] }])

theorem cert130483 : Nat.Prime 130483 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 659] }])

theorem cert55970671367497 : Nat.Prime 55970671367497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2269, 7877, 130483] }]) [cert2269, cert7877, cert130483]

theorem cert3999999999949540603 : Nat.Prime 3999999999949540603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 277, 55970671367497] }]) [cert55970671367497]

theorem cert21577 : Nat.Prime 21577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 31] }])

theorem cert3307 : Nat.Prime 3307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 29] }])

theorem cert13229 : Nat.Prime 13229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3307] }]) [cert3307]

theorem cert26459 : Nat.Prime 26459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13229] }]) [cert13229]

theorem cert1141811687 : Nat.Prime 1141811687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 21577, 26459] }]) [cert21577, cert26459]

theorem cert89061311587 : Nat.Prime 89061311587 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 1141811687] }]) [cert1141811687]

theorem cert111111111109709461 : Nat.Prime 111111111109709461 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 29, 239, 89061311587] }]) [cert89061311587]

theorem cert3999999999949540597 : Nat.Prime 3999999999949540597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 111111111109709461] }]) [cert111111111109709461]

theorem cert397829 : Nat.Prime 397829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 271, 367] }])

theorem cert795659 : Nat.Prime 795659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 397829] }]) [cert397829]

theorem cert48973 : Nat.Prime 48973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 11, 53] }])

theorem cert144470351 : Nat.Prime 144470351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59, 48973] }]) [cert48973]

theorem cert3999999999949540583 : Nat.Prime 3999999999949540583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 127, 137, 795659, 144470351] }]) [cert795659, cert144470351]

theorem cert11159 : Nat.Prime 11159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 797] }])

theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])

theorem cert76253 : Nat.Prime 76253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1733] }]) [cert1733]

theorem cert3999999999949540547 : Nat.Prime 3999999999949540547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 103, 557, 773, 11159, 76253] }]) [cert11159, cert76253]

theorem cert157644257 : Nat.Prime 157644257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 137, 467] }])

theorem cert3783462169 : Nat.Prime 3783462169 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 157644257] }]) [cert157644257]

theorem cert7006971936989 : Nat.Prime 7006971936989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 463, 3783462169] }]) [cert3783462169]

theorem cert3999999999949540541 : Nat.Prime 3999999999949540541 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 23, 73, 7006971936989] }]) [cert7006971936989]

theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])

theorem cert5477 : Nat.Prime 5477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37] }])

theorem cert1931869349 : Nat.Prime 1931869349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 809, 5477] }]) [cert5477]

theorem cert3999999999949540507 : Nat.Prime 3999999999949540507 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 37, 47, 1297, 1931869349] }]) [cert1297, cert1931869349]

theorem cert5791 : Nat.Prime 5791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 193] }])

theorem cert451699 : Nat.Prime 451699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 5791] }]) [cert5791]

theorem cert452472308689 : Nat.Prime 452472308689 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 41, 509, 451699] }]) [cert451699]

theorem cert3999999999949540481 : Nat.Prime 3999999999949540481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 727, 452472308689] }]) [cert452472308689]

theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])

theorem cert7963 : Nat.Prime 7963 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1327] }]) [cert1327]

theorem cert12391 : Nat.Prime 12391 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 7, 59] }])

theorem cert272603 : Nat.Prime 272603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 12391] }]) [cert12391]

theorem cert160835771 : Nat.Prime 160835771 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 59, 272603] }]) [cert272603]

theorem cert3999999999949540439 : Nat.Prime 3999999999949540439 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 17, 97, 947, 7963, 160835771] }]) [cert7963, cert160835771]

theorem cert5431 : Nat.Prime 5431 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 181] }])

theorem cert54311 : Nat.Prime 54311 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 5431] }]) [cert5431]

theorem cert140603 : Nat.Prime 140603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 83] }])

theorem cert281207 : Nat.Prime 281207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 140603] }]) [cert140603]

theorem cert3092714587 : Nat.Prime 3092714587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 47, 281207] }]) [cert281207]

theorem cert3999999999949540399 : Nat.Prime 3999999999949540399 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 54311, 3092714587] }]) [cert54311, cert3092714587]

theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem cert6421 : Nat.Prime 6421 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 107] }])

theorem cert225569731 : Nat.Prime 225569731 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 1171, 6421] }]) [cert1171, cert6421]

theorem cert1353418387 : Nat.Prime 1353418387 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 225569731] }]) [cert225569731]

theorem cert210172341317231 : Nat.Prime 210172341317231 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 53, 293, 1353418387] }]) [cert1353418387]

theorem cert3999999999949540393 : Nat.Prime 3999999999949540393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 61, 210172341317231] }]) [cert210172341317231]

theorem cert71023 : Nat.Prime 71023 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 19, 89] }])

theorem cert3719 : Nat.Prime 3719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 13] }])

theorem cert52067 : Nat.Prime 52067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 3719] }]) [cert3719]

theorem cert48734713 : Nat.Prime 48734713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 52067] }]) [cert52067]

theorem cert3999999999949540361 : Nat.Prime 3999999999949540361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 167, 173, 71023, 48734713] }]) [cert71023, cert48734713]

theorem cert20639 : Nat.Prime 20639 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 17, 607] }])

theorem cert23071 : Nat.Prime 23071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 769] }])

theorem cert1163 : Nat.Prime 1163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 83] }])

theorem cert83737 : Nat.Prime 83737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1163] }]) [cert1163]

theorem cert8075326646861 : Nat.Prime 8075326646861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 19, 23071, 83737] }]) [cert23071, cert83737]

theorem cert3999999999949540297 : Nat.Prime 3999999999949540297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 20639, 8075326646861] }]) [cert20639, cert8075326646861]

theorem cert17644751 : Nat.Prime 17644751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 163, 433] }])

theorem cert1049 : Nat.Prime 1049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131] }])

theorem cert3853 : Nat.Prime 3853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107] }])

theorem cert72752347 : Nat.Prime 72752347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1049, 3853] }]) [cert1049, cert3853]

theorem cert3999999999949540253 : Nat.Prime 3999999999949540253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 41, 17644751, 72752347] }]) [cert17644751, cert72752347]

theorem cert13591 : Nat.Prime 13591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 151] }])

theorem cert10410707 : Nat.Prime 10410707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 383, 13591] }]) [cert13591]

theorem cert156719 : Nat.Prime 156719 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 127, 617] }])

theorem cert192109911457 : Nat.Prime 192109911457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 113, 156719] }]) [cert156719]

theorem cert3999999999949540199 : Nat.Prime 3999999999949540199 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 10410707, 192109911457] }]) [cert10410707, cert192109911457]

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert2063 : Nat.Prime 2063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1031] }]) [cert1031]

theorem cert2281 : Nat.Prime 2281 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19] }])

theorem cert2309 : Nat.Prime 2309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 577] }])

theorem cert94434243971 : Nat.Prime 94434243971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 163, 2281, 2309] }]) [cert2281, cert2309]

theorem cert969461948606287 : Nat.Prime 969461948606287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 59, 94434243971] }]) [cert94434243971]

theorem cert3999999999949540163 : Nat.Prime 3999999999949540163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2063, 969461948606287] }]) [cert2063, cert969461948606287]

theorem cert1223 : Nat.Prime 1223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])

theorem cert2447 : Nat.Prime 2447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1223] }]) [cert1223]

theorem cert1180158737 : Nat.Prime 1180158737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 701, 2447] }]) [cert2447]

theorem cert423818605631441 : Nat.Prime 423818605631441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 67, 1180158737] }]) [cert1180158737]

theorem cert3999999999949540159 : Nat.Prime 3999999999949540159 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 13, 423818605631441] }]) [cert423818605631441]

theorem cert1283 : Nat.Prime 1283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 641] }])

theorem cert7699 : Nat.Prime 7699 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1283] }]) [cert1283]

theorem cert12113 : Nat.Prime 12113 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 757] }])

theorem cert72679 : Nat.Prime 72679 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 12113] }]) [cert12113]

theorem cert74859371 : Nat.Prime 74859371 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 103, 72679] }]) [cert72679]

theorem cert149718743 : Nat.Prime 149718743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 74859371] }]) [cert74859371]

theorem cert17067936703 : Nat.Prime 17067936703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 149718743] }]) [cert149718743]

theorem cert259773996619661 : Nat.Prime 259773996619661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 761, 17067936703] }]) [cert17067936703]

theorem cert3999999999949540079 : Nat.Prime 3999999999949540079 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7699, 259773996619661] }]) [cert7699, cert259773996619661]

theorem cert1803973 : Nat.Prime 1803973 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 37, 239] }])

theorem cert1433 : Nat.Prime 1433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 179] }])

theorem cert14081 : Nat.Prime 14081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11] }])

theorem cert4075970747 : Nat.Prime 4075970747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 101, 1433, 14081] }]) [cert1433, cert14081]

theorem cert499999999993692509 : Nat.Prime 499999999993692509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1803973, 4075970747] }]) [cert1803973, cert4075970747]

theorem cert3999999999949540073 : Nat.Prime 3999999999949540073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999993692509] }]) [cert499999999993692509]

theorem cert12547 : Nat.Prime 12547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 41] }])

theorem cert31844287 : Nat.Prime 31844287 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 47, 12547] }]) [cert12547]

theorem cert220507166480129 : Nat.Prime 220507166480129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 2459, 31844287] }]) [cert2459, cert31844287]

theorem cert3999999999949540061 : Nat.Prime 3999999999949540061 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 907, 220507166480129] }]) [cert220507166480129]

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert8423 : Nat.Prime 8423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4211] }]) [cert4211]

theorem cert2644823 : Nat.Prime 2644823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 157, 8423] }]) [cert8423]

theorem cert198663234823 : Nat.Prime 198663234823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 107, 2644823] }]) [cert2644823]

theorem cert3999999999949540049 : Nat.Prime 3999999999949540049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 59, 277, 198663234823] }]) [cert198663234823]

theorem cert572183 : Nat.Prime 572183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 59, 373] }])

theorem cert5765315909 : Nat.Prime 5765315909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 229, 572183] }]) [cert572183]

theorem cert995520159270667 : Nat.Prime 995520159270667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 181, 5765315909] }]) [cert5765315909]

end Rolled11Anchors
