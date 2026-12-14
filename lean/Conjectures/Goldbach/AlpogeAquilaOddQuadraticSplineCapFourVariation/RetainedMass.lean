import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RectProjection

noncomputable section

namespace AquilaSpline
namespace KernelCert

theorem massJoin {a b c x y : ℕ} (ha : a ≤ b) (hb : b ≤ c) (h₁ : (∑ j ∈ Finset.Ico a b, grains j) = x)
    (h₂ : (∑ j ∈ Finset.Ico b c, grains j) = y) : (∑ j ∈ Finset.Ico a c, grains j) = x+y := by
  rw [← Finset.sum_Ico_consecutive _ ha hb,h₁,h₂]

theorem massRow64 : (∑ j ∈ Finset.Ico 64 128, grains j) = 2220249560 := by decide

theorem massRow128 : (∑ j ∈ Finset.Ico 128 192, grains j) = 939638255 := by decide

theorem massRow192 : (∑ j ∈ Finset.Ico 192 256, grains j) = 323590355 := by decide

theorem massRow256 : (∑ j ∈ Finset.Ico 256 320, grains j) = 153714138 := by decide

theorem massRow320 : (∑ j ∈ Finset.Ico 320 384, grains j) = 94940287 := by decide

theorem massRow384 : (∑ j ∈ Finset.Ico 384 448, grains j) = 66287717 := by decide

theorem massRow448 : (∑ j ∈ Finset.Ico 448 512, grains j) = 49460500 := by decide

theorem massRow512 : (∑ j ∈ Finset.Ico 512 576, grains j) = 38561175 := by decide

theorem massRow576 : (∑ j ∈ Finset.Ico 576 640, grains j) = 31039408 := by decide

theorem massRow640 : (∑ j ∈ Finset.Ico 640 704, grains j) = 25603735 := by decide

theorem massRow704 : (∑ j ∈ Finset.Ico 704 768, grains j) = 21533843 := by decide

theorem massRow768 : (∑ j ∈ Finset.Ico 768 832, grains j) = 18399239 := by decide

theorem massRow832 : (∑ j ∈ Finset.Ico 832 896, grains j) = 15928563 := by decide

theorem massRow896 : (∑ j ∈ Finset.Ico 896 960, grains j) = 13943275 := by decide

theorem massRow960 : (∑ j ∈ Finset.Ico 960 1024, grains j) = 12321743 := by decide

theorem massRow1024 : (∑ j ∈ Finset.Ico 1024 1088, grains j) = 10978591 := by decide

theorem massRow1088 : (∑ j ∈ Finset.Ico 1088 1152, grains j) = 9852365 := by decide

theorem massRow1152 : (∑ j ∈ Finset.Ico 1152 1216, grains j) = 8897885 := by decide

theorem massRow1216 : (∑ j ∈ Finset.Ico 1216 1280, grains j) = 8081267 := by decide

theorem massRow1280 : (∑ j ∈ Finset.Ico 1280 1344, grains j) = 7376674 := by decide

theorem massRow1344 : (∑ j ∈ Finset.Ico 1344 1408, grains j) = 6764131 := by decide

theorem massRow1408 : (∑ j ∈ Finset.Ico 1408 1472, grains j) = 6227964 := by decide

theorem massRow1472 : (∑ j ∈ Finset.Ico 1472 1536, grains j) = 5755741 := by decide

theorem massRow1536 : (∑ j ∈ Finset.Ico 1536 1600, grains j) = 5337487 := by decide

theorem massRow1600 : (∑ j ∈ Finset.Ico 1600 1664, grains j) = 4965129 := by decide

theorem massRow1664 : (∑ j ∈ Finset.Ico 1664 1728, grains j) = 4632044 := by decide

theorem massRow1728 : (∑ j ∈ Finset.Ico 1728 1792, grains j) = 4332798 := by decide

theorem massRow1792 : (∑ j ∈ Finset.Ico 1792 1856, grains j) = 4062864 := by decide

theorem massRow1856 : (∑ j ∈ Finset.Ico 1856 1920, grains j) = 3818459 := by decide

theorem massRow1920 : (∑ j ∈ Finset.Ico 1920 1984, grains j) = 3596408 := by decide

theorem massRow1984 : (∑ j ∈ Finset.Ico 1984 2048, grains j) = 3393997 := by decide

theorem massRow2048 : (∑ j ∈ Finset.Ico 2048 2112, grains j) = 3208941 := by decide

theorem massRow2112 : (∑ j ∈ Finset.Ico 2112 2176, grains j) = 3039273 := by decide

theorem massRow2176 : (∑ j ∈ Finset.Ico 2176 2240, grains j) = 2883283 := by decide

theorem massRow2240 : (∑ j ∈ Finset.Ico 2240 2304, grains j) = 2739529 := by decide

theorem massRow2304 : (∑ j ∈ Finset.Ico 2304 2368, grains j) = 2606723 := by decide

theorem massRow2368 : (∑ j ∈ Finset.Ico 2368 2432, grains j) = 2483763 := by decide

theorem massRow2432 : (∑ j ∈ Finset.Ico 2432 2496, grains j) = 2369687 := by decide

theorem massRow2496 : (∑ j ∈ Finset.Ico 2496 2560, grains j) = 2263630 := by decide

theorem massRow2560 : (∑ j ∈ Finset.Ico 2560 2624, grains j) = 2164849 := by decide

theorem massRow2624 : (∑ j ∈ Finset.Ico 2624 2688, grains j) = 2072679 := by decide

theorem massRow2688 : (∑ j ∈ Finset.Ico 2688 2752, grains j) = 1986531 := by decide

theorem massRow2752 : (∑ j ∈ Finset.Ico 2752 2816, grains j) = 1905885 := by decide

theorem massRow2816 : (∑ j ∈ Finset.Ico 2816 2880, grains j) = 1830262 := by decide

theorem massRow2880 : (∑ j ∈ Finset.Ico 2880 2944, grains j) = 1759254 := by decide

theorem massRow2944 : (∑ j ∈ Finset.Ico 2944 3008, grains j) = 1692476 := by decide

theorem massRow3008 : (∑ j ∈ Finset.Ico 3008 3072, grains j) = 1629604 := by decide

theorem massRow3072 : (∑ j ∈ Finset.Ico 3072 3136, grains j) = 1570322 := by decide

theorem massRow3136 : (∑ j ∈ Finset.Ico 3136 3200, grains j) = 1514362 := by decide

theorem massRow3200 : (∑ j ∈ Finset.Ico 3200 3264, grains j) = 1461476 := by decide

theorem massRow3264 : (∑ j ∈ Finset.Ico 3264 3328, grains j) = 1411430 := by decide

theorem massRow3328 : (∑ j ∈ Finset.Ico 3328 3392, grains j) = 1364033 := by decide

theorem massRow3392 : (∑ j ∈ Finset.Ico 3392 3456, grains j) = 1319090 := by decide

theorem massRow3456 : (∑ j ∈ Finset.Ico 3456 3520, grains j) = 1276429 := by decide

theorem massRow3520 : (∑ j ∈ Finset.Ico 3520 3584, grains j) = 1235892 := by decide

theorem massRow3584 : (∑ j ∈ Finset.Ico 3584 3648, grains j) = 1197352 := by decide

theorem massRow3648 : (∑ j ∈ Finset.Ico 3648 3712, grains j) = 1160657 := by decide

theorem massRow3712 : (∑ j ∈ Finset.Ico 3712 3776, grains j) = 1125709 := by decide

theorem massRow3776 : (∑ j ∈ Finset.Ico 3776 3840, grains j) = 1092375 := by decide

theorem massRow3840 : (∑ j ∈ Finset.Ico 3840 3904, grains j) = 1060577 := by decide

theorem massRow3904 : (∑ j ∈ Finset.Ico 3904 3968, grains j) = 1030205 := by decide

theorem massRow3968 : (∑ j ∈ Finset.Ico 3968 4032, grains j) = 1001187 := by decide

theorem massRow4032 : (∑ j ∈ Finset.Ico 4032 4096, grains j) = 973416 := by decide

theorem massRange64_192 : (∑ j ∈ Finset.Ico 64 192, grains j) = 3159887815 :=
  massJoin (by decide) (by decide) massRow64 massRow128

theorem massRange192_320 : (∑ j ∈ Finset.Ico 192 320, grains j) = 477304493 :=
  massJoin (by decide) (by decide) massRow192 massRow256

theorem massRange320_448 : (∑ j ∈ Finset.Ico 320 448, grains j) = 161228004 :=
  massJoin (by decide) (by decide) massRow320 massRow384

theorem massRange448_576 : (∑ j ∈ Finset.Ico 448 576, grains j) = 88021675 :=
  massJoin (by decide) (by decide) massRow448 massRow512

theorem massRange576_704 : (∑ j ∈ Finset.Ico 576 704, grains j) = 56643143 :=
  massJoin (by decide) (by decide) massRow576 massRow640

theorem massRange704_832 : (∑ j ∈ Finset.Ico 704 832, grains j) = 39933082 :=
  massJoin (by decide) (by decide) massRow704 massRow768

theorem massRange832_960 : (∑ j ∈ Finset.Ico 832 960, grains j) = 29871838 :=
  massJoin (by decide) (by decide) massRow832 massRow896

theorem massRange960_1088 : (∑ j ∈ Finset.Ico 960 1088, grains j) = 23300334 :=
  massJoin (by decide) (by decide) massRow960 massRow1024

theorem massRange1088_1216 : (∑ j ∈ Finset.Ico 1088 1216, grains j) = 18750250 :=
  massJoin (by decide) (by decide) massRow1088 massRow1152

theorem massRange1216_1344 : (∑ j ∈ Finset.Ico 1216 1344, grains j) = 15457941 :=
  massJoin (by decide) (by decide) massRow1216 massRow1280

theorem massRange1344_1472 : (∑ j ∈ Finset.Ico 1344 1472, grains j) = 12992095 :=
  massJoin (by decide) (by decide) massRow1344 massRow1408

theorem massRange1472_1600 : (∑ j ∈ Finset.Ico 1472 1600, grains j) = 11093228 :=
  massJoin (by decide) (by decide) massRow1472 massRow1536

theorem massRange1600_1728 : (∑ j ∈ Finset.Ico 1600 1728, grains j) = 9597173 :=
  massJoin (by decide) (by decide) massRow1600 massRow1664

theorem massRange1728_1856 : (∑ j ∈ Finset.Ico 1728 1856, grains j) = 8395662 :=
  massJoin (by decide) (by decide) massRow1728 massRow1792

theorem massRange1856_1984 : (∑ j ∈ Finset.Ico 1856 1984, grains j) = 7414867 :=
  massJoin (by decide) (by decide) massRow1856 massRow1920

theorem massRange1984_2112 : (∑ j ∈ Finset.Ico 1984 2112, grains j) = 6602938 :=
  massJoin (by decide) (by decide) massRow1984 massRow2048

theorem massRange2112_2240 : (∑ j ∈ Finset.Ico 2112 2240, grains j) = 5922556 :=
  massJoin (by decide) (by decide) massRow2112 massRow2176

theorem massRange2240_2368 : (∑ j ∈ Finset.Ico 2240 2368, grains j) = 5346252 :=
  massJoin (by decide) (by decide) massRow2240 massRow2304

theorem massRange2368_2496 : (∑ j ∈ Finset.Ico 2368 2496, grains j) = 4853450 :=
  massJoin (by decide) (by decide) massRow2368 massRow2432

theorem massRange2496_2624 : (∑ j ∈ Finset.Ico 2496 2624, grains j) = 4428479 :=
  massJoin (by decide) (by decide) massRow2496 massRow2560

theorem massRange2624_2752 : (∑ j ∈ Finset.Ico 2624 2752, grains j) = 4059210 :=
  massJoin (by decide) (by decide) massRow2624 massRow2688

theorem massRange2752_2880 : (∑ j ∈ Finset.Ico 2752 2880, grains j) = 3736147 :=
  massJoin (by decide) (by decide) massRow2752 massRow2816

theorem massRange2880_3008 : (∑ j ∈ Finset.Ico 2880 3008, grains j) = 3451730 :=
  massJoin (by decide) (by decide) massRow2880 massRow2944

theorem massRange3008_3136 : (∑ j ∈ Finset.Ico 3008 3136, grains j) = 3199926 :=
  massJoin (by decide) (by decide) massRow3008 massRow3072

theorem massRange3136_3264 : (∑ j ∈ Finset.Ico 3136 3264, grains j) = 2975838 :=
  massJoin (by decide) (by decide) massRow3136 massRow3200

theorem massRange3264_3392 : (∑ j ∈ Finset.Ico 3264 3392, grains j) = 2775463 :=
  massJoin (by decide) (by decide) massRow3264 massRow3328

theorem massRange3392_3520 : (∑ j ∈ Finset.Ico 3392 3520, grains j) = 2595519 :=
  massJoin (by decide) (by decide) massRow3392 massRow3456

theorem massRange3520_3648 : (∑ j ∈ Finset.Ico 3520 3648, grains j) = 2433244 :=
  massJoin (by decide) (by decide) massRow3520 massRow3584

theorem massRange3648_3776 : (∑ j ∈ Finset.Ico 3648 3776, grains j) = 2286366 :=
  massJoin (by decide) (by decide) massRow3648 massRow3712

theorem massRange3776_3904 : (∑ j ∈ Finset.Ico 3776 3904, grains j) = 2152952 :=
  massJoin (by decide) (by decide) massRow3776 massRow3840

theorem massRange3904_4032 : (∑ j ∈ Finset.Ico 3904 4032, grains j) = 2031392 :=
  massJoin (by decide) (by decide) massRow3904 massRow3968

theorem massRange64_320 : (∑ j ∈ Finset.Ico 64 320, grains j) = 3637192308 :=
  massJoin (by decide) (by decide) massRange64_192 massRange192_320

theorem massRange320_576 : (∑ j ∈ Finset.Ico 320 576, grains j) = 249249679 :=
  massJoin (by decide) (by decide) massRange320_448 massRange448_576

theorem massRange576_832 : (∑ j ∈ Finset.Ico 576 832, grains j) = 96576225 :=
  massJoin (by decide) (by decide) massRange576_704 massRange704_832

theorem massRange832_1088 : (∑ j ∈ Finset.Ico 832 1088, grains j) = 53172172 :=
  massJoin (by decide) (by decide) massRange832_960 massRange960_1088

theorem massRange1088_1344 : (∑ j ∈ Finset.Ico 1088 1344, grains j) = 34208191 :=
  massJoin (by decide) (by decide) massRange1088_1216 massRange1216_1344

theorem massRange1344_1600 : (∑ j ∈ Finset.Ico 1344 1600, grains j) = 24085323 :=
  massJoin (by decide) (by decide) massRange1344_1472 massRange1472_1600

theorem massRange1600_1856 : (∑ j ∈ Finset.Ico 1600 1856, grains j) = 17992835 :=
  massJoin (by decide) (by decide) massRange1600_1728 massRange1728_1856

theorem massRange1856_2112 : (∑ j ∈ Finset.Ico 1856 2112, grains j) = 14017805 :=
  massJoin (by decide) (by decide) massRange1856_1984 massRange1984_2112

theorem massRange2112_2368 : (∑ j ∈ Finset.Ico 2112 2368, grains j) = 11268808 :=
  massJoin (by decide) (by decide) massRange2112_2240 massRange2240_2368

theorem massRange2368_2624 : (∑ j ∈ Finset.Ico 2368 2624, grains j) = 9281929 :=
  massJoin (by decide) (by decide) massRange2368_2496 massRange2496_2624

theorem massRange2624_2880 : (∑ j ∈ Finset.Ico 2624 2880, grains j) = 7795357 :=
  massJoin (by decide) (by decide) massRange2624_2752 massRange2752_2880

theorem massRange2880_3136 : (∑ j ∈ Finset.Ico 2880 3136, grains j) = 6651656 :=
  massJoin (by decide) (by decide) massRange2880_3008 massRange3008_3136

theorem massRange3136_3392 : (∑ j ∈ Finset.Ico 3136 3392, grains j) = 5751301 :=
  massJoin (by decide) (by decide) massRange3136_3264 massRange3264_3392

theorem massRange3392_3648 : (∑ j ∈ Finset.Ico 3392 3648, grains j) = 5028763 :=
  massJoin (by decide) (by decide) massRange3392_3520 massRange3520_3648

theorem massRange3648_3904 : (∑ j ∈ Finset.Ico 3648 3904, grains j) = 4439318 :=
  massJoin (by decide) (by decide) massRange3648_3776 massRange3776_3904

theorem massRange3904_4096 : (∑ j ∈ Finset.Ico 3904 4096, grains j) = 3004808 :=
  massJoin (by decide) (by decide) massRange3904_4032 massRow4032

theorem massRange64_576 : (∑ j ∈ Finset.Ico 64 576, grains j) = 3886441987 :=
  massJoin (by decide) (by decide) massRange64_320 massRange320_576

theorem massRange576_1088 : (∑ j ∈ Finset.Ico 576 1088, grains j) = 149748397 :=
  massJoin (by decide) (by decide) massRange576_832 massRange832_1088

theorem massRange1088_1600 : (∑ j ∈ Finset.Ico 1088 1600, grains j) = 58293514 :=
  massJoin (by decide) (by decide) massRange1088_1344 massRange1344_1600

theorem massRange1600_2112 : (∑ j ∈ Finset.Ico 1600 2112, grains j) = 32010640 :=
  massJoin (by decide) (by decide) massRange1600_1856 massRange1856_2112

theorem massRange2112_2624 : (∑ j ∈ Finset.Ico 2112 2624, grains j) = 20550737 :=
  massJoin (by decide) (by decide) massRange2112_2368 massRange2368_2624

theorem massRange2624_3136 : (∑ j ∈ Finset.Ico 2624 3136, grains j) = 14447013 :=
  massJoin (by decide) (by decide) massRange2624_2880 massRange2880_3136

theorem massRange3136_3648 : (∑ j ∈ Finset.Ico 3136 3648, grains j) = 10780064 :=
  massJoin (by decide) (by decide) massRange3136_3392 massRange3392_3648

theorem massRange3648_4096 : (∑ j ∈ Finset.Ico 3648 4096, grains j) = 7444126 :=
  massJoin (by decide) (by decide) massRange3648_3904 massRange3904_4096

theorem massRange64_1088 : (∑ j ∈ Finset.Ico 64 1088, grains j) = 4036190384 :=
  massJoin (by decide) (by decide) massRange64_576 massRange576_1088

theorem massRange1088_2112 : (∑ j ∈ Finset.Ico 1088 2112, grains j) = 90304154 :=
  massJoin (by decide) (by decide) massRange1088_1600 massRange1600_2112

theorem massRange2112_3136 : (∑ j ∈ Finset.Ico 2112 3136, grains j) = 34997750 :=
  massJoin (by decide) (by decide) massRange2112_2624 massRange2624_3136

theorem massRange3136_4096 : (∑ j ∈ Finset.Ico 3136 4096, grains j) = 18224190 :=
  massJoin (by decide) (by decide) massRange3136_3648 massRange3648_4096

theorem massRange64_2112 : (∑ j ∈ Finset.Ico 64 2112, grains j) = 4126494538 :=
  massJoin (by decide) (by decide) massRange64_1088 massRange1088_2112

theorem massRange2112_4096 : (∑ j ∈ Finset.Ico 2112 4096, grains j) = 53221940 :=
  massJoin (by decide) (by decide) massRange2112_3136 massRange3136_4096

theorem massRange64_4096 : (∑ j ∈ Finset.Ico 64 4096, grains j) = 4179716478 :=
  massJoin (by decide) (by decide) massRange64_2112 massRange2112_4096

theorem retained_ticks : (∑ k ∈ fineSet, grains k) = 4179716478 := massRange64_4096

theorem retained_error : 1-retained ≤ 26834/1000000 := by
  unfold retained fineMass
  rw [← Finset.sum_div,← Nat.cast_sum,retained_ticks]
  norm_num

end KernelCert
end AquilaSpline
