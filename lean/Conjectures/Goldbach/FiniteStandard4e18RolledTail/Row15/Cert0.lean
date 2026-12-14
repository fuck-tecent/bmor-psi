import Mathlib.Tactic.Primality
namespace Rolled15Anchors
theorem cert182921 : Nat.Prime 182921 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 17, 269] }])

theorem cert2851 : Nat.Prime 2851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

theorem cert79829 : Nat.Prime 79829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2851] }]) [cert2851]

theorem cert10657 : Nat.Prime 10657 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 37] }])

theorem cert7609099 : Nat.Prime 7609099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 10657] }]) [cert10657]

theorem cert10933681753279 : Nat.Prime 10933681753279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79829, 7609099] }]) [cert79829, cert7609099]

theorem cert3999999999983095919 : Nat.Prime 3999999999983095919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 182921, 10933681753279] }]) [cert182921, cert10933681753279]

theorem cert12739 : Nat.Prime 12739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 193] }])

theorem cert50957 : Nat.Prime 50957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 12739] }]) [cert12739]

theorem cert1993 : Nat.Prime 1993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 83] }])

theorem cert4639 : Nat.Prime 4639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 773] }])

theorem cert219266918333 : Nat.Prime 219266918333 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 1993, 4639] }]) [cert1993, cert4639]

theorem cert3999999999983095799 : Nat.Prime 3999999999983095799 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 179, 50957, 219266918333] }]) [cert50957, cert219266918333]

theorem cert12041 : Nat.Prime 12041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 43] }])

theorem cert21145961 : Nat.Prime 21145961 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 17, 257] }])

theorem cert42291923 : Nat.Prime 42291923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21145961] }]) [cert21145961]

theorem cert84583847 : Nat.Prime 84583847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 42291923] }]) [cert42291923]

theorem cert3999999999983095789 : Nat.Prime 3999999999983095789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 509, 643, 12041, 84583847] }]) [cert12041, cert84583847]

theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem cert2027 : Nat.Prime 2027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1013] }]) [cert1013]

theorem cert89189 : Nat.Prime 89189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2027] }]) [cert2027]

theorem cert56367449 : Nat.Prime 56367449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 79, 89189] }]) [cert89189]

theorem cert1693 : Nat.Prime 1693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])

theorem cert7621 : Nat.Prime 7621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 127] }])

theorem cert283851767 : Nat.Prime 283851767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 1693, 7621] }]) [cert1693, cert7621]

theorem cert3999999999983095751 : Nat.Prime 3999999999983095751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 56367449, 283851767] }]) [cert56367449, cert283851767]

theorem cert78607 : Nat.Prime 78607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 397] }])

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]

theorem cert180446997889 : Nat.Prime 180446997889 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 29, 883, 2039] }]) [cert2039]

theorem cert3999999999983095687 : Nat.Prime 3999999999983095687 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 78607, 180446997889] }]) [cert78607, cert180446997889]

theorem cert12329 : Nat.Prime 12329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 67] }])

theorem cert7349 : Nat.Prime 7349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 167] }])

theorem cert14699 : Nat.Prime 14699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7349] }]) [cert7349]

theorem cert29399 : Nat.Prime 29399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 14699] }]) [cert14699]

theorem cert7129 : Nat.Prime 7129 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert45982051 : Nat.Prime 45982051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43, 7129] }]) [cert7129]

theorem cert40554789520471 : Nat.Prime 40554789520471 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 29399, 45982051] }]) [cert29399, cert45982051]

theorem cert3999999999983095673 : Nat.Prime 3999999999983095673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 12329, 40554789520471] }]) [cert12329, cert40554789520471]

theorem cert1709 : Nat.Prime 1709 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])

theorem cert1447 : Nat.Prime 1447 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241] }])

theorem cert373327 : Nat.Prime 373327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 1447] }]) [cert1447]

theorem cert2902517 : Nat.Prime 2902517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 181, 211] }])

theorem cert87075511 : Nat.Prime 87075511 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 2902517] }]) [cert2902517]

theorem cert3999999999983095657 : Nat.Prime 3999999999983095657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1709, 373327, 87075511] }]) [cert1709, cert373327, cert87075511]

theorem cert4027 : Nat.Prime 4027 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 61] }])

theorem cert21799 : Nat.Prime 21799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 173] }])

theorem cert16230314657 : Nat.Prime 16230314657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53, 439, 21799] }]) [cert21799]

theorem cert389527551769 : Nat.Prime 389527551769 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 16230314657] }]) [cert16230314657]

theorem cert3999999999983095651 : Nat.Prime 3999999999983095651 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 4027, 389527551769] }]) [cert4027, cert389527551769]

theorem cert25169 : Nat.Prime 25169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13] }])

theorem cert94651 : Nat.Prime 94651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 631] }])

theorem cert1213 : Nat.Prime 1213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])

theorem cert14557 : Nat.Prime 14557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1213] }]) [cert1213]

theorem cert262027 : Nat.Prime 262027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 14557] }]) [cert14557]

theorem cert1572163 : Nat.Prime 1572163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 262027] }]) [cert262027]

theorem cert3999999999983095597 : Nat.Prime 3999999999983095597 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89, 25169, 94651, 1572163] }]) [cert25169, cert94651, cert1572163]

theorem cert1311991 : Nat.Prime 1311991 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 101, 433] }])

theorem cert95311 : Nat.Prime 95311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 353] }])

theorem cert571867 : Nat.Prime 571867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 95311] }]) [cert95311]

theorem cert1313006633 : Nat.Prime 1313006633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 41, 571867] }]) [cert571867]

theorem cert3999999999983095567 : Nat.Prime 3999999999983095567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 1311991, 1313006633] }]) [cert1311991, cert1313006633]

theorem cert1187 : Nat.Prime 1187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 593] }])

theorem cert21388313 : Nat.Prime 21388313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 17, 29] }])

theorem cert15955681499 : Nat.Prime 15955681499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373, 21388313] }]) [cert21388313]

theorem cert21061499578681 : Nat.Prime 21061499578681 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 5, 11, 15955681499] }]) [cert15955681499]

theorem cert199999999999154777 : Nat.Prime 199999999999154777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1187, 21061499578681] }]) [cert1187, cert21061499578681]

theorem cert3999999999983095541 : Nat.Prime 3999999999983095541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199999999999154777] }]) [cert199999999999154777]

theorem cert33851 : Nat.Prime 33851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 677] }])

theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])

theorem cert9403 : Nat.Prime 9403 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1567] }]) [cert1567]

theorem cert25153 : Nat.Prime 25153 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 131] }])

theorem cert150919 : Nat.Prime 150919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 25153] }]) [cert25153]

theorem cert76630933279 : Nat.Prime 76630933279 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 9403, 150919] }]) [cert9403, cert150919]

theorem cert3999999999983095519 : Nat.Prime 3999999999983095519 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 257, 33851, 76630933279] }]) [cert33851, cert76630933279]

theorem cert3169 : Nat.Prime 3169 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])

theorem cert10837 : Nat.Prime 10837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 43] }])

theorem cert2774273 : Nat.Prime 2774273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 10837] }]) [cert10837]

theorem cert66582553 : Nat.Prime 66582553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2774273] }]) [cert2774273]

theorem cert399495319 : Nat.Prime 399495319 := by
  primality (cert := .witnesses [.lucas { root := 37, primeFactors := [2, 3, 66582553] }]) [cert66582553]

theorem cert3999999999983095517 : Nat.Prime 3999999999983095517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 61, 563, 3169, 399495319] }]) [cert3169, cert399495319]

theorem cert1867 : Nat.Prime 1867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 311] }])

theorem cert108377 : Nat.Prime 108377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 23, 31] }])

theorem cert14956027 : Nat.Prime 14956027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 108377] }]) [cert108377]

theorem cert244351569127 : Nat.Prime 244351569127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 389, 14956027] }]) [cert14956027]

theorem cert66952329940799 : Nat.Prime 66952329940799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 137, 244351569127] }]) [cert244351569127]

theorem cert3999999999983095457 : Nat.Prime 3999999999983095457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1867, 66952329940799] }]) [cert1867, cert66952329940799]

theorem cert1301 : Nat.Prime 1301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13] }])

theorem cert5401580269 : Nat.Prime 5401580269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 307, 1301] }]) [cert1301]

theorem cert345701137217 : Nat.Prime 345701137217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5401580269] }]) [cert5401580269]

theorem cert249999999998943457 : Nat.Prime 249999999998943457 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 31, 345701137217] }]) [cert345701137217]

theorem cert3999999999983095313 : Nat.Prime 3999999999983095313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 249999999998943457] }]) [cert249999999998943457]

theorem cert64187 : Nat.Prime 64187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 479] }])

theorem cert2663 : Nat.Prime 2663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11] }])

theorem cert69239 : Nat.Prime 69239 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 2663] }]) [cert2663]

theorem cert2689 : Nat.Prime 2689 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7] }])

theorem cert10465589 : Nat.Prime 10465589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 139, 2689] }]) [cert2689]

theorem cert3999999999983095223 : Nat.Prime 3999999999983095223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 64187, 69239, 10465589] }]) [cert64187, cert69239, cert10465589]

theorem cert1283 : Nat.Prime 1283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 641] }])

theorem cert11311 : Nat.Prime 11311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 29] }])

theorem cert588173 : Nat.Prime 588173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 11311] }]) [cert11311]

theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])

theorem cert18133 : Nat.Prime 18133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1511] }]) [cert1511]

theorem cert7361999 : Nat.Prime 7361999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 29, 18133] }]) [cert18133]

theorem cert155884645361773 : Nat.Prime 155884645361773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 588173, 7361999] }]) [cert588173, cert7361999]

theorem cert3999999999983095181 : Nat.Prime 3999999999983095181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1283, 155884645361773] }]) [cert1283, cert155884645361773]

theorem cert3583 : Nat.Prime 3583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 199] }])

theorem cert31147 : Nat.Prime 31147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 179] }])

theorem cert9007 : Nat.Prime 9007 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 79] }])

theorem cert8682749 : Nat.Prime 8682749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 241, 9007] }]) [cert9007]

theorem cert17365499 : Nat.Prime 17365499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8682749] }]) [cert8682749]

theorem cert46515954972359 : Nat.Prime 46515954972359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 43, 31147, 17365499] }]) [cert31147, cert17365499]

theorem cert999999999995773783 : Nat.Prime 999999999995773783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3583, 46515954972359] }]) [cert3583, cert46515954972359]

theorem cert3999999999983095133 : Nat.Prime 3999999999983095133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999995773783] }]) [cert999999999995773783]

theorem cert1399 : Nat.Prime 1399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 233] }])

theorem cert2287 : Nat.Prime 2287 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 127] }])

theorem cert22871 : Nat.Prime 22871 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 2287] }]) [cert2287]

theorem cert1955691845539 : Nat.Prime 1955691845539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 167, 1399, 22871] }]) [cert1399, cert22871]

theorem cert125164278114497 : Nat.Prime 125164278114497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1955691845539] }]) [cert1955691845539]

theorem cert3999999999983095127 : Nat.Prime 3999999999983095127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29, 125164278114497] }]) [cert125164278114497]

theorem cert4337 : Nat.Prime 4337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 271] }])

theorem cert60719 : Nat.Prime 60719 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 4337] }]) [cert4337]

theorem cert22441 : Nat.Prime 22441 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 11, 17] }])

theorem cert16001 : Nat.Prime 16001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])

theorem cert32003 : Nat.Prime 32003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 16001] }]) [cert16001]

theorem cert832079 : Nat.Prime 832079 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 13, 32003] }]) [cert32003]

theorem cert11649107 : Nat.Prime 11649107 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 832079] }]) [cert832079]

theorem cert3659846542619 : Nat.Prime 3659846542619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 22441, 11649107] }]) [cert22441, cert11649107]

theorem cert3999999999983095099 : Nat.Prime 3999999999983095099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 60719, 3659846542619] }]) [cert60719, cert3659846542619]

theorem cert2503 : Nat.Prime 2503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 139] }])

theorem cert25916063 : Nat.Prime 25916063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 167, 2503] }]) [cert2503]

theorem cert2111 : Nat.Prime 2111 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 211] }])

theorem cert622356577 : Nat.Prime 622356577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 83, 2111] }]) [cert2111]

theorem cert3999999999983095049 : Nat.Prime 3999999999983095049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 25916063, 622356577] }]) [cert25916063, cert622356577]

theorem cert5437 : Nat.Prime 5437 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 151] }])

theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])

theorem cert54139 : Nat.Prime 54139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1289] }]) [cert1289]

theorem cert374149 : Nat.Prime 374149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 547] }])

theorem cert810242108441 : Nat.Prime 810242108441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 54139, 374149] }]) [cert54139, cert374149]

theorem cert3999999999983095037 : Nat.Prime 3999999999983095037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 227, 5437, 810242108441] }]) [cert5437, cert810242108441]

theorem cert2551 : Nat.Prime 2551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert24517 : Nat.Prime 24517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 227] }])

theorem cert23071 : Nat.Prime 23071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 769] }])

theorem cert1184372857 : Nat.Prime 1184372857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 31, 23071] }]) [cert23071]

theorem cert3999999999983095027 : Nat.Prime 3999999999983095027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2551, 24517, 1184372857] }]) [cert2551, cert24517, cert1184372857]

theorem cert11177 : Nat.Prime 11177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 127] }])

theorem cert9791 : Nat.Prime 9791 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 89] }])

theorem cert1253249 : Nat.Prime 1253249 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 9791] }]) [cert9791]

theorem cert1213145033 : Nat.Prime 1213145033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 1253249] }]) [cert1253249]

theorem cert3999999999983095001 : Nat.Prime 3999999999983095001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 59, 11177, 1213145033] }]) [cert11177, cert1213145033]

theorem cert23201 : Nat.Prime 23201 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29] }])

theorem cert974443 : Nat.Prime 974443 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 23201] }]) [cert23201]

theorem cert1657 : Nat.Prime 1657 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23] }])

theorem cert26513 : Nat.Prime 26513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1657] }]) [cert1657]

theorem cert2238227461 : Nat.Prime 2238227461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 67, 26513] }]) [cert26513]

theorem cert3999999999983094983 : Nat.Prime 3999999999983094983 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 131, 974443, 2238227461] }]) [cert974443, cert2238227461]

theorem cert43954457 : Nat.Prime 43954457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 173, 349] }])

theorem cert45888453109 : Nat.Prime 45888453109 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 29, 43954457] }]) [cert43954457]

theorem cert3999999999983094883 : Nat.Prime 3999999999983094883 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59, 211, 389, 45888453109] }]) [cert45888453109]

theorem cert1973 : Nat.Prime 1973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 29] }])

theorem cert34744321 : Nat.Prime 34744321 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 13, 29] }])

theorem cert8045117016193 : Nat.Prime 8045117016193 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 67, 34744321] }]) [cert34744321]

theorem cert3999999999983094829 : Nat.Prime 3999999999983094829 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 1973, 8045117016193] }]) [cert1973, cert8045117016193]

theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])

theorem cert103237 : Nat.Prime 103237 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1229] }]) [cert1229]

theorem cert412949 : Nat.Prime 412949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103237] }]) [cert103237]

theorem cert1987 : Nat.Prime 1987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])

theorem cert19194421 : Nat.Prime 19194421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 23, 1987] }]) [cert1987]

theorem cert666666666663849133 : Nat.Prime 666666666663849133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 163, 412949, 19194421] }]) [cert412949, cert19194421]

theorem cert3999999999983094799 : Nat.Prime 3999999999983094799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666663849133] }]) [cert666666666663849133]

theorem cert3449 : Nat.Prime 3449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 431] }])

theorem cert4073 : Nat.Prime 4073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 509] }])

theorem cert882961 : Nat.Prime 882961 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 13, 283] }])

theorem cert3999999999983094743 : Nat.Prime 3999999999983094743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 383, 421, 3449, 4073, 882961] }]) [cert3449, cert4073, cert882961]

theorem cert14717 : Nat.Prime 14717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 283] }])

theorem cert2856253 : Nat.Prime 2856253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 37, 919] }])

theorem cert2342127461 : Nat.Prime 2342127461 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 41, 2856253] }]) [cert2856253]

theorem cert3999999999983094703 : Nat.Prime 3999999999983094703 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 307, 14717, 2342127461] }]) [cert14717, cert2342127461]

theorem cert5347 : Nat.Prime 5347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11] }])

theorem cert149717 : Nat.Prime 149717 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 5347] }]) [cert5347]

theorem cert100010957 : Nat.Prime 100010957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 167, 149717] }]) [cert149717]

theorem cert22865505098911 : Nat.Prime 22865505098911 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7621, 100010957] }]) [cert7621, cert100010957]

theorem cert3999999999983094697 : Nat.Prime 3999999999983094697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 197, 22865505098911] }]) [cert22865505098911]

theorem cert207973 : Nat.Prime 207973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 109] }])

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert1284223 : Nat.Prime 1284223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 193, 1109] }]) [cert1109]

theorem cert7705339 : Nat.Prime 7705339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1284223] }]) [cert1284223]

theorem cert57690088842493 : Nat.Prime 57690088842493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 207973, 7705339] }]) [cert207973, cert7705339]

theorem cert3999999999983094649 : Nat.Prime 3999999999983094649 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 107, 57690088842493] }]) [cert57690088842493]

theorem cert30817 : Nat.Prime 30817 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 107] }])

theorem cert29221 : Nat.Prime 29221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 487] }])

theorem cert3974057 : Nat.Prime 3974057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 29221] }]) [cert29221]

theorem cert1707874840093 : Nat.Prime 1707874840093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59, 607, 3974057] }]) [cert3974057]

theorem cert3999999999983094557 : Nat.Prime 3999999999983094557 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 30817, 1707874840093] }]) [cert30817, cert1707874840093]

theorem cert12996629 : Nat.Prime 12996629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 73, 947] }])

theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])

theorem cert22859 : Nat.Prime 22859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1039] }]) [cert1039]

theorem cert131302097 : Nat.Prime 131302097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 359, 22859] }]) [cert22859]

theorem cert3999999999983094473 : Nat.Prime 3999999999983094473 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 293, 12996629, 131302097] }]) [cert12996629, cert131302097]

theorem cert4481 : Nat.Prime 4481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7] }])

theorem cert8963 : Nat.Prime 8963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4481] }]) [cert4481]

theorem cert179261 : Nat.Prime 179261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 8963] }]) [cert8963]

theorem cert3371 : Nat.Prime 3371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 337] }])

theorem cert2948445151 : Nat.Prime 2948445151 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 17, 3371] }]) [cert3371]

theorem cert3999999999983094449 : Nat.Prime 3999999999983094449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 43, 179261, 2948445151] }]) [cert179261, cert2948445151]

theorem cert1747 : Nat.Prime 1747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97] }])

theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert11393 : Nat.Prime 11393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89] }])

theorem cert15601 : Nat.Prime 15601 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 13] }])

theorem cert7895308213061 : Nat.Prime 7895308213061 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 2221, 11393, 15601] }]) [cert2221, cert11393, cert15601]

theorem cert3999999999983094431 : Nat.Prime 3999999999983094431 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 29, 1747, 7895308213061] }]) [cert1747, cert7895308213061]

theorem cert1439 : Nat.Prime 1439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 719] }])

theorem cert26863 : Nat.Prime 26863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 37] }])

theorem cert225223475177 : Nat.Prime 225223475177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 26863, 149717] }]) [cert26863, cert149717]

theorem cert3999999999983094427 : Nat.Prime 3999999999983094427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17, 1439, 225223475177] }]) [cert1439, cert225223475177]

theorem cert3079 : Nat.Prime 3079 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19] }])

theorem cert1330129 : Nat.Prime 1330129 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 3079] }]) [cert3079]

theorem cert26417 : Nat.Prime 26417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 127] }])

theorem cert8136437 : Nat.Prime 8136437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 26417] }]) [cert26417]

theorem cert895008071 : Nat.Prime 895008071 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 5, 11, 8136437] }]) [cert8136437]

theorem cert35714285714134771 : Nat.Prime 35714285714134771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1330129, 895008071] }]) [cert1330129, cert895008071]

theorem cert3999999999983094353 : Nat.Prime 3999999999983094353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 35714285714134771] }]) [cert35714285714134771]

theorem cert1553 : Nat.Prime 1553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97] }])

theorem cert9319 : Nat.Prime 9319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1553] }]) [cert1553]

theorem cert94273 : Nat.Prime 94273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 491] }])

theorem cert48079231 : Nat.Prime 48079231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 94273] }]) [cert94273]

theorem cert8064906366403 : Nat.Prime 8064906366403 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 9319, 48079231] }]) [cert9319, cert48079231]

theorem cert3999999999983094329 : Nat.Prime 3999999999983094329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 19, 251, 8064906366403] }]) [cert8064906366403]

theorem cert5779 : Nat.Prime 5779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107] }])

theorem cert75721 : Nat.Prime 75721 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 631] }])

theorem cert2423 : Nat.Prime 2423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 173] }])

theorem cert18493 : Nat.Prime 18493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 67] }])

theorem cert89617079 : Nat.Prime 89617079 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 2423, 18493] }]) [cert2423, cert18493]

theorem cert3999999999983094223 : Nat.Prime 3999999999983094223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 5779, 75721, 89617079] }]) [cert5779, cert75721, cert89617079]

theorem cert4657381 : Nat.Prime 4657381 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 13, 853] }])

theorem cert5381 : Nat.Prime 5381 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 269] }])

theorem cert107621 : Nat.Prime 107621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 5381] }]) [cert5381]

theorem cert18080329 : Nat.Prime 18080329 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 7, 107621] }]) [cert107621]

theorem cert3999999999983094199 : Nat.Prime 3999999999983094199 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 13, 29, 4657381, 18080329] }]) [cert4657381, cert18080329]

theorem cert4951 : Nat.Prime 4951 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11] }])

theorem cert1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])

theorem cert59243 : Nat.Prime 59243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 1559] }]) [cert1559]

theorem cert4157729 : Nat.Prime 4157729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 3169] }]) [cert3169]

theorem cert3999999999983094161 : Nat.Prime 3999999999983094161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 41, 4951, 59243, 4157729] }]) [cert4951, cert59243, cert4157729]

theorem cert2339 : Nat.Prime 2339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 167] }])

theorem cert4679 : Nat.Prime 4679 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2339] }]) [cert2339]

theorem cert2477 : Nat.Prime 2477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 619] }])

theorem cert590921 : Nat.Prime 590921 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 17, 79] }])

theorem cert61063108722607 : Nat.Prime 61063108722607 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 409, 2477, 590921] }]) [cert2477, cert590921]

theorem cert3999999999983094143 : Nat.Prime 3999999999983094143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 4679, 61063108722607] }]) [cert4679, cert61063108722607]

theorem cert364883 : Nat.Prime 364883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67, 389] }])

theorem cert2020609 : Nat.Prime 2020609 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 877] }])

theorem cert3999999999983094089 : Nat.Prime 3999999999983094089 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47, 307, 364883, 2020609] }]) [cert364883, cert2020609]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert89963 : Nat.Prime 89963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 1451] }]) [cert1451]

theorem cert36809 : Nat.Prime 36809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 107] }])

theorem cert86574769 : Nat.Prime 86574769 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 36809] }]) [cert36809]

theorem cert3999999999983094073 : Nat.Prime 3999999999983094073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1019, 89963, 86574769] }]) [cert1019, cert89963, cert86574769]

theorem cert102967 : Nat.Prime 102967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 131] }])

theorem cert275951561 : Nat.Prime 275951561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 67, 102967] }]) [cert102967]

end Rolled15Anchors
