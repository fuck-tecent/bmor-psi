import Conjectures.Erdos.P124.Part02
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPGChordTapeData
lemma ept_tape_0_202 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 0 202 :=
  ept_piece (by decide +kernel)

lemma ept_tape_202_405 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 202 405 :=
  ept_piece (by decide +kernel)

lemma ept_tape_0_405 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 0 405 :=
  ept_join ept_tape_0_202 ept_tape_202_405

lemma ept_tape_405_607 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 405 607 :=
  ept_piece (by decide +kernel)

lemma ept_tape_607_810 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 607 810 :=
  ept_piece (by decide +kernel)

lemma ept_tape_405_810 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 405 810 :=
  ept_join ept_tape_405_607 ept_tape_607_810

lemma ept_tape_0_810 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 0 810 :=
  ept_join ept_tape_0_405 ept_tape_405_810

lemma ept_tape_810_1012 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 810 1012 :=
  ept_piece (by decide +kernel)

lemma ept_tape_1012_1215 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1012 1215 :=
  ept_piece (by decide +kernel)

lemma ept_tape_810_1215 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 810 1215 :=
  ept_join ept_tape_810_1012 ept_tape_1012_1215

lemma ept_tape_1215_1417 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1215 1417 :=
  ept_piece (by decide +kernel)

lemma ept_tape_1417_1620 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1417 1620 :=
  ept_piece (by decide +kernel)

lemma ept_tape_1215_1620 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1215 1620 :=
  ept_join ept_tape_1215_1417 ept_tape_1417_1620

lemma ept_tape_810_1620 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 810 1620 :=
  ept_join ept_tape_810_1215 ept_tape_1215_1620

lemma ept_tape_0_1620 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 0 1620 :=
  ept_join ept_tape_0_810 ept_tape_810_1620

lemma ept_tape_1620_1822 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1620 1822 :=
  ept_piece (by decide +kernel)

lemma ept_tape_1822_2025 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1822 2025 :=
  ept_piece (by decide +kernel)

lemma ept_tape_1620_2025 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1620 2025 :=
  ept_join ept_tape_1620_1822 ept_tape_1822_2025

lemma ept_tape_2025_2227 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2025 2227 :=
  ept_piece (by decide +kernel)

lemma ept_tape_2227_2430 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2227 2430 :=
  ept_piece (by decide +kernel)

lemma ept_tape_2025_2430 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2025 2430 :=
  ept_join ept_tape_2025_2227 ept_tape_2227_2430

lemma ept_tape_1620_2430 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1620 2430 :=
  ept_join ept_tape_1620_2025 ept_tape_2025_2430

lemma ept_tape_2430_2632 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2430 2632 :=
  ept_piece (by decide +kernel)

lemma ept_tape_2632_2835 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2632 2835 :=
  ept_piece (by decide +kernel)

lemma ept_tape_2430_2835 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2430 2835 :=
  ept_join ept_tape_2430_2632 ept_tape_2632_2835

lemma ept_tape_2835_3037 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2835 3037 :=
  ept_piece (by decide +kernel)

lemma ept_tape_3037_3240 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3037 3240 :=
  ept_piece (by decide +kernel)

lemma ept_tape_2835_3240 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2835 3240 :=
  ept_join ept_tape_2835_3037 ept_tape_3037_3240

lemma ept_tape_2430_3240 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 2430 3240 :=
  ept_join ept_tape_2430_2835 ept_tape_2835_3240

lemma ept_tape_1620_3240 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 1620 3240 :=
  ept_join ept_tape_1620_2430 ept_tape_2430_3240

lemma ept_tape_0_3240 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 0 3240 :=
  ept_join ept_tape_0_1620 ept_tape_1620_3240

lemma ept_tape_3240_3442 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3240 3442 :=
  ept_piece (by decide +kernel)

lemma ept_tape_3442_3645 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3442 3645 :=
  ept_piece (by decide +kernel)

lemma ept_tape_3240_3645 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3240 3645 :=
  ept_join ept_tape_3240_3442 ept_tape_3442_3645

lemma ept_tape_3645_3847 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3645 3847 :=
  ept_piece (by decide +kernel)

lemma ept_tape_3847_4050 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3847 4050 :=
  ept_piece (by decide +kernel)

lemma ept_tape_3645_4050 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3645 4050 :=
  ept_join ept_tape_3645_3847 ept_tape_3847_4050

lemma ept_tape_3240_4050 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3240 4050 :=
  ept_join ept_tape_3240_3645 ept_tape_3645_4050

lemma ept_tape_4050_4252 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4050 4252 :=
  ept_piece (by decide +kernel)

lemma ept_tape_4252_4455 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4252 4455 :=
  ept_piece (by decide +kernel)

lemma ept_tape_4050_4455 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4050 4455 :=
  ept_join ept_tape_4050_4252 ept_tape_4252_4455

lemma ept_tape_4455_4657 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4455 4657 :=
  ept_piece (by decide +kernel)

lemma ept_tape_4657_4860 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4657 4860 :=
  ept_piece (by decide +kernel)

lemma ept_tape_4455_4860 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4455 4860 :=
  ept_join ept_tape_4455_4657 ept_tape_4657_4860

lemma ept_tape_4050_4860 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4050 4860 :=
  ept_join ept_tape_4050_4455 ept_tape_4455_4860

lemma ept_tape_3240_4860 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3240 4860 :=
  ept_join ept_tape_3240_4050 ept_tape_4050_4860

lemma ept_tape_4860_5062 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4860 5062 :=
  ept_piece (by decide +kernel)

lemma ept_tape_5062_5265 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5062 5265 :=
  ept_piece (by decide +kernel)

lemma ept_tape_4860_5265 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4860 5265 :=
  ept_join ept_tape_4860_5062 ept_tape_5062_5265

lemma ept_tape_5265_5467 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5265 5467 :=
  ept_piece (by decide +kernel)

lemma ept_tape_5467_5670 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5467 5670 :=
  ept_piece (by decide +kernel)

lemma ept_tape_5265_5670 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5265 5670 :=
  ept_join ept_tape_5265_5467 ept_tape_5467_5670

lemma ept_tape_4860_5670 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4860 5670 :=
  ept_join ept_tape_4860_5265 ept_tape_5265_5670

lemma ept_tape_5670_5872 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5670 5872 :=
  ept_piece (by decide +kernel)

lemma ept_tape_5872_6075 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5872 6075 :=
  ept_piece (by decide +kernel)

lemma ept_tape_5670_6075 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5670 6075 :=
  ept_join ept_tape_5670_5872 ept_tape_5872_6075

lemma ept_tape_6075_6277 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6075 6277 :=
  ept_piece (by decide +kernel)

lemma ept_tape_6277_6480 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6277 6480 :=
  ept_piece (by decide +kernel)

lemma ept_tape_6075_6480 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6075 6480 :=
  ept_join ept_tape_6075_6277 ept_tape_6277_6480

lemma ept_tape_5670_6480 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 5670 6480 :=
  ept_join ept_tape_5670_6075 ept_tape_6075_6480

lemma ept_tape_4860_6480 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 4860 6480 :=
  ept_join ept_tape_4860_5670 ept_tape_5670_6480

lemma ept_tape_3240_6480 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 3240 6480 :=
  ept_join ept_tape_3240_4860 ept_tape_4860_6480

lemma ept_tape_0_6480 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 0 6480 :=
  ept_join ept_tape_0_3240 ept_tape_3240_6480

lemma ept_tape_6480_6682 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6480 6682 :=
  ept_piece (by decide +kernel)

lemma ept_tape_6682_6885 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6682 6885 :=
  ept_piece (by decide +kernel)

lemma ept_tape_6480_6885 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6480 6885 :=
  ept_join ept_tape_6480_6682 ept_tape_6682_6885

lemma ept_tape_6885_7087 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6885 7087 :=
  ept_piece (by decide +kernel)

lemma ept_tape_7087_7290 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7087 7290 :=
  ept_piece (by decide +kernel)

lemma ept_tape_6885_7290 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6885 7290 :=
  ept_join ept_tape_6885_7087 ept_tape_7087_7290

lemma ept_tape_6480_7290 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6480 7290 :=
  ept_join ept_tape_6480_6885 ept_tape_6885_7290

lemma ept_tape_7290_7492 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7290 7492 :=
  ept_piece (by decide +kernel)

lemma ept_tape_7492_7695 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7492 7695 :=
  ept_piece (by decide +kernel)

lemma ept_tape_7290_7695 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7290 7695 :=
  ept_join ept_tape_7290_7492 ept_tape_7492_7695

lemma ept_tape_7695_7897 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7695 7897 :=
  ept_piece (by decide +kernel)

lemma ept_tape_7897_8100 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7897 8100 :=
  ept_piece (by decide +kernel)

lemma ept_tape_7695_8100 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7695 8100 :=
  ept_join ept_tape_7695_7897 ept_tape_7897_8100

lemma ept_tape_7290_8100 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 7290 8100 :=
  ept_join ept_tape_7290_7695 ept_tape_7695_8100

lemma ept_tape_6480_8100 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6480 8100 :=
  ept_join ept_tape_6480_7290 ept_tape_7290_8100

lemma ept_tape_8100_8302 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8100 8302 :=
  ept_piece (by decide +kernel)

lemma ept_tape_8302_8505 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8302 8505 :=
  ept_piece (by decide +kernel)

lemma ept_tape_8100_8505 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8100 8505 :=
  ept_join ept_tape_8100_8302 ept_tape_8302_8505

lemma ept_tape_8505_8707 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8505 8707 :=
  ept_piece (by decide +kernel)

lemma ept_tape_8707_8910 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8707 8910 :=
  ept_piece (by decide +kernel)

lemma ept_tape_8505_8910 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8505 8910 :=
  ept_join ept_tape_8505_8707 ept_tape_8707_8910

lemma ept_tape_8100_8910 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8100 8910 :=
  ept_join ept_tape_8100_8505 ept_tape_8505_8910

lemma ept_tape_8910_9112 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8910 9112 :=
  ept_piece (by decide +kernel)

lemma ept_tape_9112_9315 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9112 9315 :=
  ept_piece (by decide +kernel)

lemma ept_tape_8910_9315 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8910 9315 :=
  ept_join ept_tape_8910_9112 ept_tape_9112_9315

lemma ept_tape_9315_9517 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9315 9517 :=
  ept_piece (by decide +kernel)

lemma ept_tape_9517_9720 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9517 9720 :=
  ept_piece (by decide +kernel)

lemma ept_tape_9315_9720 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9315 9720 :=
  ept_join ept_tape_9315_9517 ept_tape_9517_9720

lemma ept_tape_8910_9720 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8910 9720 :=
  ept_join ept_tape_8910_9315 ept_tape_9315_9720

lemma ept_tape_8100_9720 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 8100 9720 :=
  ept_join ept_tape_8100_8910 ept_tape_8910_9720

lemma ept_tape_6480_9720 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6480 9720 :=
  ept_join ept_tape_6480_8100 ept_tape_8100_9720

lemma ept_tape_9720_9922 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9720 9922 :=
  ept_piece (by decide +kernel)

lemma ept_tape_9922_10125 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9922 10125 :=
  ept_piece (by decide +kernel)

lemma ept_tape_9720_10125 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9720 10125 :=
  ept_join ept_tape_9720_9922 ept_tape_9922_10125

lemma ept_tape_10125_10327 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10125 10327 :=
  ept_piece (by decide +kernel)

lemma ept_tape_10327_10530 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10327 10530 :=
  ept_piece (by decide +kernel)

lemma ept_tape_10125_10530 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10125 10530 :=
  ept_join ept_tape_10125_10327 ept_tape_10327_10530

lemma ept_tape_9720_10530 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9720 10530 :=
  ept_join ept_tape_9720_10125 ept_tape_10125_10530

lemma ept_tape_10530_10732 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10530 10732 :=
  ept_piece (by decide +kernel)

lemma ept_tape_10732_10935 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10732 10935 :=
  ept_piece (by decide +kernel)

lemma ept_tape_10530_10935 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10530 10935 :=
  ept_join ept_tape_10530_10732 ept_tape_10732_10935

lemma ept_tape_10935_11137 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10935 11137 :=
  ept_piece (by decide +kernel)

lemma ept_tape_11137_11340 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11137 11340 :=
  ept_piece (by decide +kernel)

lemma ept_tape_10935_11340 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10935 11340 :=
  ept_join ept_tape_10935_11137 ept_tape_11137_11340

lemma ept_tape_10530_11340 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 10530 11340 :=
  ept_join ept_tape_10530_10935 ept_tape_10935_11340

lemma ept_tape_9720_11340 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9720 11340 :=
  ept_join ept_tape_9720_10530 ept_tape_10530_11340

lemma ept_tape_11340_11542 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11340 11542 :=
  ept_piece (by decide +kernel)

lemma ept_tape_11542_11745 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11542 11745 :=
  ept_piece (by decide +kernel)

lemma ept_tape_11340_11745 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11340 11745 :=
  ept_join ept_tape_11340_11542 ept_tape_11542_11745

lemma ept_tape_11745_11947 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11745 11947 :=
  ept_piece (by decide +kernel)

lemma ept_tape_11947_12150 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11947 12150 :=
  ept_piece (by decide +kernel)

lemma ept_tape_11745_12150 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11745 12150 :=
  ept_join ept_tape_11745_11947 ept_tape_11947_12150

lemma ept_tape_11340_12150 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11340 12150 :=
  ept_join ept_tape_11340_11745 ept_tape_11745_12150

lemma ept_tape_12150_12352 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 12150 12352 :=
  ept_piece (by decide +kernel)

lemma ept_tape_12352_12555 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 12352 12555 :=
  ept_piece (by decide +kernel)

lemma ept_tape_12150_12555 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 12150 12555 :=
  ept_join ept_tape_12150_12352 ept_tape_12352_12555

lemma ept_tape_12555_12757 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 12555 12757 :=
  ept_piece (by decide +kernel)

lemma ept_tape_12757_12960 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 12757 12960 :=
  ept_piece (by decide +kernel)

lemma ept_tape_12555_12960 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 12555 12960 :=
  ept_join ept_tape_12555_12757 ept_tape_12757_12960

lemma ept_tape_12150_12960 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 12150 12960 :=
  ept_join ept_tape_12150_12555 ept_tape_12555_12960

lemma ept_tape_11340_12960 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 11340 12960 :=
  ept_join ept_tape_11340_12150 ept_tape_12150_12960

lemma ept_tape_9720_12960 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 9720 12960 :=
  ept_join ept_tape_9720_11340 ept_tape_11340_12960

lemma ept_tape_6480_12960 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 6480 12960 :=
  ept_join ept_tape_6480_9720 ept_tape_9720_12960

lemma ept_tape_0_12960 : eptSlice (fun i => Nat.beq (epgDigitN epcTape6480 i 32) (epcAngle 6480 i / epcU)) 0 12960 :=
  ept_join ept_tape_0_6480 ept_tape_6480_12960

lemma epc_tape_6480 : epcTapeGood 6480 epcTape6480 := by
  refine ⟨by norm_num,?_⟩
  exact fun i hi => Nat.beq_eq.mp (ept_tape_0_12960 i (Nat.zero_le _) hi)

def epcTape504 : ℕ := epcJoin 16128
      (epcJoin 8064
      (0x3b3bad413adc91753a7d778d3a1e607c39bf4d3339603ea5390135c438a23382384338d037e446a137855de737267f9236c7ac953668e5e1360a2c6735ab8119354ce4e734ee58c3348fdd9e3431746733d31e0f3374db873316adbf32b895a5325a942b31fcaa3f319ed8d0314120ce30e38326308600c830289aa22fcb51a02f6e26b22f111ac32eb42ec22e57639a2dfaba372d9e33872d41d0742ce591ea2c8978d32c2d861a2bd1baaa2b76176b2b1a9d482abf4d292a6427f72a092e9929ae61f82953c2fb28f95288289f1185284500d927eb216a2791741a2737f9d026deb36f2685a1da262cc5f425d4209f257bb2bd25237d3024cb80d72473be93241c374423c4ebc7236ddcfc23170bc022c078f1226a256a2214120721be3fa42168af1c2113614720be57002069911e2015107a1fc0d5eb1f6ce2481f1936651ec5d3181e72b9361e1fe9921dcd64ff1d7b2c501d2940541cd7a1de1c8651bc1c3550be1be49fb31b943f671b4430a81af474401aa50afc1a55f5a51a07350519b8c9e5196ab50b191cf73f18cf9147188283e81835cfe617e97604179d77051751d3aa17068cb516bba2e4167116f61626e9a915dd1bba1593ade6154aa0e61501f57514b9ac4c1471c623142a43b213e325ae139c6ccc135619c013102d3e12caa7f712858a9d1240d5df11fc8a6d11b8a8f511753222113226a210ef871e10ad5441106b8eb3102a371b0fe94e200fa8d4670f68ca940f29314b0eea092d0eab52db0e6d0ef40e2f3e180df1e0e40db4f7f40d7883e30d3c854b0d00fcc50cc5eae80c8b504b0c512d830c1783240bde51c10ba599ec0b6d5c340b35992a0afe515b0ac785530a91359f0a5b62c90a260d5a09f135d909bcdccd098902bc0955a82a0922cd9808f0738a08be9a7e088d42f4085c6d6a082c1a5b07fc4a4407ccfd9d079e34df076ff082074230fa0714f6bd06e8423e06bc13ee06906c3f06654b9e063ab27b0610a14105e7185c05be18350595a134056db3c205465043051f771c04f928b004d3655f04ae2d8c04898193046561d30441cea7041ec86b03fc4f7703da642303b906c5039837b30377f73f035845bd0339237d031a90cd02fc8dfd02df1b5802c2392902a5e7ba028a2753026ef83a02545ab6023a4f090220d5750207ee3d01ef999f01d7d7d901c0a92801aa0dc7019405ee017e91d70169b1b8015565c70141ae36012e8b38011bfcfd010a03b600f89f9000e7d0b600d7975500c7f39500b8e59d00aa6d95009c8ba1008f3fe500828a8200766b99006ae348005ff1ae005596e5004bd3080042a631003a1075003211ed002aaaaa0023dac2001da244001801400012f7c6000e85e2000aab9f000769060004be210002aaf700012f8b00004be300000000)
      (0x7735481c773464747732e9087730d5de772e2af9772ae86077270e1d77229c39771d92bf7717f1bb7711b93d770ae9557703821276fb838a76f2edce76e9c0f776dffd1a76d5a25176cab0b776bf286676b3097d76a6541a7699085e768b266a767cae62766da06a765dfcaa764dc349763cf46f762b904976199702760708c775f3e5c975e02e3875cbe24775b7022875a18e11758b86387574ead7755dbc267545fa60752da5c27514be8a74fb44f674e1394974c69bc574ab6cac748fac4574735ad6745678a774390602741b033273fc708273dd4e4273bd9cc0739d5c4c737c8d3a735b2fdc733944887316cb9472f3c55872d0322c72ac126c7287667372622ea0723c6b4f72161ce371ef43bc71c7e03d719ff2cb71777bca714e7ba37124f2be70fae18470d0486170a527c070798011704d51c170209d426ff363056fc5a37d6f975f206f6896626f3949bb6f0979a46ed926956ea8510b6e76f9816e4520756e12c6676ddfebd56dac91436d78b7326d445e266d0f86a56cda31366ca45e606c6e0eac6c3742a46bfffad56bc837cb6b8ffa136b57423e6b1e10db6ae4667c6aaa43b46a6fa9176a34973a69f90eb469bd101c69809c0b6943b31b690655e768c8850b688a4124684b8ad2680c62b467ccc96b678cbf98674c45df670b5ce466ca054c66883fbe66460ce166036d5d65c061dd657ceb0a6539099264f4be2064b00962646aec08642566c163df7a3f6399273363526e51630b504d62c3cddc627be7b362339e8a61eaf31961a1e61961587845610eaa5660c47d096079f11b602f074a5fe3c0555f981cfa5f4c1dfb5effc4195eb310175e6602b85e189cc05dcadef45d7cca1a5d2e5efa5cdf9e5a5c9089035c411fbf5bf163575ba154985b50f44c5b0043415aaf42435a5df2215a0c53ab59ba67af59682f005915aa6d58c2dac9586fc0e7581c5d9a57c8b1b75774be145720838556cc02e156773cff562232b855cce4e35577545b552181f854cb6e9554751b0e541e883f53c7b7035370a83853195cbb52c1d56c526a1328521216cf51b9e142516173605108ce0b50aff2255056e0904ffd9a2f4fa41fe54f4a72954ef093264e96827a4e3c41774de1d1044d8732074d2c65664cd16c084c7646d64c1af6b74bbf7c944b63d9554b080de54aac1b2c4a50021549f3c38b49976078493ad9c848de30654881653d4824793c47c76d4d476a425f470cf95d46af9337465210d945f473314596bb2f4538e9c044daffd4447cfe5a441ee64043c0b878436275f043041f9842a5b66142473b3c41e8af18418a12e6412b679840ccae1e406de76a400f146d3fb036183f514d5e3ef25b2f3e93607d3e345e3b3dd5555a3d7646cc3d1733833cb81c723c59028a3bf9e6be3b9ac9ff))
      (epcJoin 8064
      (0x3bf9e6be3c59028a3cb81c723d1733833d7646cc3dd5555a3e345e3b3e93607d3ef25b2f3f514d5e3fb03618400f146d406de76a40ccae1e412b6798418a12e641e8af1842473b3c42a5b66143041f98436275f043c0b878441ee640447cfe5a44daffd44538e9c04596bb2f45f47331465210d946af9337470cf95d476a425f47c76d4d4824793c4881653d48de3065493ad9c84997607849f3c38b4a5002154aac1b2c4b080de54b63d9554bbf7c944c1af6b74c7646d64cd16c084d2c65664d8732074de1d1044e3c41774e96827a4ef093264f4a72954fa41fe54ffd9a2f5056e09050aff2255108ce0b5161736051b9e142521216cf526a132852c1d56c53195cbb5370a83853c7b703541e883f54751b0e54cb6e95552181f85577545b55cce4e3562232b856773cff56cc02e1572083855774be1457c8b1b7581c5d9a586fc0e758c2dac95915aa6d59682eff59ba67af5a0c53ab5a5df2215aaf42435b0043415b50f44c5ba154985bf163575c411fbf5c9089035cdf9e5a5d2e5efa5d7cca1a5dcadef45e189cc05e6602b85eb310175effc4195f4c1dfb5f981cfa5fe3c055602f074a6079f11b60c47d09610eaa566158784561a1e61961eaf31962339e8a627be7b362c3cddc630b504d63526e516399273363df7a3f642566c1646aec0864b0096264f4be2065390992657ceb0a65c061dd66036d5d66460ce166883fbe66ca054c670b5ce4674c45df678cbf9867ccc96b680c62b4684b8ad2688a412468c8850b690655e76943b31b69809c0b69bd101c69f90eb46a34973a6a6fa9176aaa43b46ae4667c6b1e10db6b57423e6b8ffa136bc837cb6bfffad56c3742a46c6e0eac6ca45e606cda31366d0f86a56d445e266d78b7326dac91436ddfebd56e12c6676e4520756e76f9816ea8510b6ed926956f0979a46f3949bb6f6896626f975f206fc5a37d6ff3630570209d42704d51c17079801170a527c070d0486170fae1847124f2be714e7ba371777bca719ff2cb71c7e03d71ef43bc72161ce3723c6b4f72622ea07287667372ac126c72d0322c72f3c5587316cb9473394488735b2fdc737c8d3a739d5c4c73bd9cc073dd4e4273fc7082741b033274390602745678a774735ad6748fac4574ab6cac74c69bc574e1394974fb44f67514be8a752da5c27545fa60755dbc267574ead7758b863875a18e1175b7022875cbe24775e02e3875f3e5c9760708c776199702762b9049763cf46f764dc349765dfcaa766da06a767cae62768b266a7699085e76a6541a76b3097d76bf286676cab0b776d5a25176dffd1a76e9c0f776f2edce76fb838a77038212770ae9557711b93d7717f1bb771d92bf77229c3977270e1d772ae860772e2af97730d5de7732e908773464747735481c773593ff)
      (0x00004be300012f8b0002aaf70004be2100076906000aab9f000e85e20012f7c600180140001da2440023dac2002aaaaa003211ed003a10750042a631004bd308005596e5005ff1ae006ae34800766b9900828a82008f3fe5009c8ba100aa6d9500b8e59d00c7f39500d7975500e7d0b600f89f90010a03b6011bfcfd012e8b380141ae36015565c70169b1b8017e91d7019405ee01aa0dc701c0a92801d7d7d901ef999f0207ee3d0220d575023a4f0902545ab6026ef83a028a275302a5e7ba02c2392902df1b5802fc8dfd031a90cd0339237d035845bd0377f73f039837b303b906c503da642303fc4f77041ec86b0441cea7046561d30489819304ae2d8c04d3655f04f928b0051f771c05465043056db3c20595a13405be183505e7185c0610a141063ab27b06654b9e06906c3f06bc13ee06e8423e0714f6bd074230fa076ff082079e34df07ccfd9d07fc4a44082c1a5b085c6d6a088d42f408be9a7e08f0738a0922cd980955a82a098902bc09bcdccd09f135d90a260d5a0a5b62c90a91359f0ac785530afe515b0b35992a0b6d5c340ba599ec0bde51c10c1783240c512d830c8b504b0cc5eae80d00fcc50d3c854b0d7883e30db4f7f40df1e0e40e2f3e180e6d0ef40eab52db0eea092d0f29314b0f68ca940fa8d4670fe94e20102a371b106b8eb310ad544110ef871e113226a21175322211b8a8f511fc8a6d1240d5df12858a9d12caa7f713102d3e135619c0139c6ccc13e325ae142a43b21471c62314b9ac4c1501f575154aa0e61593ade615dd1bba1626e9a9167116f616bba2e417068cb51751d3aa179d770517e976041835cfe6188283e818cf9147191cf73f196ab50b19b8c9e51a0735051a55f5a51aa50afc1af474401b4430a81b943f671be49fb31c3550be1c8651bc1cd7a1de1d2940541d7b2c501dcd64ff1e1fe9921e72b9361ec5d3181f1936651f6ce2481fc0d5eb2015107a2069911e20be5700211361472168af1c21be3fa422141207226a256a22c078f123170bc0236ddcfc23c4ebc7241c37442473be9324cb80d725237d30257bb2bd25d4209f262cc5f42685a1da26deb36f2737f9d02791741a27eb216a284500d9289f118528f952882953c2fb29ae61f82a092e992a6427f72abf4d292b1a9d482b76176b2bd1baaa2c2d861a2c8978d32ce591ea2d41d0742d9e33872dfaba372e57639a2eb42ec22f111ac32f6e26b22fcb51a030289aa2308600c830e38326314120ce319ed8d031fcaa3f325a942b32b895a53316adbf3374db8733d31e0f34317467348fdd9e34ee58c3354ce4e735ab8119360a2c673668e5e136c7ac9537267f9237855de737e446a1384338d038a23382390135c439603ea539bf4d333a1e607c3a7d778d3adc91753b3bad413b9ac9ff))

lemma epc_tape_504 : epcTapeGood 504 epcTape504 :=
  epc_validate (a:=28) (b:=36) (by decide +kernel)

end EPGChordTapeData

section EPGChordAffine
open Finset
open scoped Classical
variable {n m a b i j N : ℕ} {u t δ x y z d X Y Z : ℝ} {w : ℕ → ℕ}

noncomputable def epcLin (t x y : ℝ) := (1-t)*x+t*y

lemma epc_lin_mono (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ X) (hy : y ≤ Y) :
    epcLin t x y ≤ epcLin t X Y :=
  (add_le_add) (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)

lemma epc_lin_self (t x : ℝ) : epcLin t x x = x := by unfold epcLin;ring

lemma epc_lin_nn (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ epcLin t x y :=
  (epc_lin_self t 0).ge.trans (epc_lin_mono ht hx hy)

lemma epc_lin_pos (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < epcLin t x y :=
  (lt_min hx hy).trans_le ((epc_lin_self t (min x y)).ge.trans
    (epc_lin_mono ht (min_le_left _ _) (min_le_right _ _)))

lemma epc_lin_abs (ht : t ∈ Set.Icc (0:ℝ) 1) (h : |x| ≤ X) (h' : |y| ≤ Y) :
    |epcLin t x y| ≤ epcLin t X Y := by
  apply le_trans _ (epc_lin_mono ht h h')
  unfold epcLin
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]

lemma epc_tangent (x : ℝ) (hd : |d| ≤ 3/5) :
    |Real.cos (x+d) - (Real.cos x - Real.sin x*d)| ≤ 3/5*d^2 := by
  have hc : |Real.cos d-1| ≤ d^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x:=d)]
  have hs : |d-Real.sin d| ≤ d^2/10 := by
    apply (Real.abs_sub_sin_le d).trans
    rw [pow_succ,sq_abs]
    linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg d)]
  rw [Real.cos_add,show Real.cos x * Real.cos d - Real.sin x * Real.sin d -
    (Real.cos x - Real.sin x*d) = Real.cos x * (Real.cos d-1)+Real.sin x*(d-Real.sin d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)).trans hc
  have h₂ := (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)).trans hs
  linarith only [h₁,h₂]

lemma epc_interpolate (x : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 3/5)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |Real.cos x - epcLin t (Real.cos (x-t*d)) (Real.cos (x+(1-t)*d))| ≤
      3/20*d^2 := by
  have h₁ := epc_tangent x (show |-(t*d)| ≤ 3/5 by
    rw [abs_neg,abs_of_nonneg (mul_nonneg ht.1 hd)]
    exact (mul_le_of_le_one_left hd ht.2).trans hd')
  have h₂ := epc_tangent x (show |(1-t)*d| ≤ 3/5 by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hd)]
    exact (mul_le_of_le_one_left hd (by linarith [ht.1])).trans hd')
  have he := epc_lin_abs ht h₁ h₂
  rw [show epcLin t (Real.cos (x + -(t*d)) - (Real.cos x - Real.sin x * -(t*d)))
      (Real.cos (x+(1-t)*d)-(Real.cos x-Real.sin x*((1-t)*d))) =
      epcLin t (Real.cos (x-t*d)) (Real.cos (x+(1-t)*d))-Real.cos x by
        unfold epcLin
        rw [← sub_eq_add_neg]
        ring] at he
  rw [abs_sub_comm]
  apply he.trans
  unfold epcLin
  linarith only [mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg d)]

lemma epc_freq_chord (hN : 0 < N) (ha : 6*a ≤ N) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    |Real.cos (a*Real.pi*((i+t)/N)) - epcLin t
      (Real.cos (a*Real.pi*(i/(N:ℝ)))) (Real.cos (a*Real.pi*((i+1:ℝ)/N)))|
      ≤ 12*(a:ℝ)^2/(8*N^2) := by
  let d := a*Real.pi/N
  have hp : (0:ℝ)<N := by positivity
  have hd : d ≤ 3/5 := by
    unfold d;rw [div_le_iff₀ hp]
    have h : (6:ℝ)*a ≤ N := by exact_mod_cast ha
    linarith [mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (Nat.cast_nonneg (α:=ℝ) a)]
  have he := epc_interpolate (a*Real.pi*((i+t)/N)) (show 0 ≤ d by unfold d;positivity) hd ht
  rw [show a*Real.pi*((i+t)/N)-t*d=a*Real.pi*(i/(N:ℝ)) by unfold d;ring,
    show a*Real.pi*((i+t)/N)+(1-t)*d=a*Real.pi*((i+1:ℝ)/N) by unfold d;ring] at he
  apply he.trans
  unfold d
  rw [div_pow,mul_pow,le_div_iff₀ (by positivity)]
  have hπ : Real.pi^2 ≤ 10 := (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2).trans
    (by norm_num)
  field_simp
  <;> linarith [mul_le_mul_of_nonneg_left hπ (sq_nonneg (a:ℝ))]

end EPGChordAffine

section EPGChordMixed
open Finset
open scoped Classical
variable {n m a b i j N : ℕ} {u t δ x y z d X Y Z : ℝ} {w : ℕ → ℕ} {L : epgMix}

def epcTabVal (w : ℕ → ℕ) (i : ℕ) : epgMix → ℕ
  | [] => 0
  | (a,c)::L => c*w (a*i) + epcTabVal w i L

noncomputable def epcY (w : ℕ → ℕ) (L : epgMix) (i : ℕ) :=
  (epgMixTot L:ℝ) - (epcTabVal w i L:ℝ)/epcD

noncomputable def epcPoint (w : ℕ → ℕ) (L : epgMix) (i : ℕ) :=
  epcY w L i / epgMixTot L

noncomputable def epcError (N : ℕ) (L : epgMix) :=
  2/(epcD:ℝ) + 12*(epgMixSq L:ℝ)/(8*N^2*epgMixTot L)

lemma epc_y_add (w : ℕ → ℕ) (a c i : ℕ) (L : epgMix) :
    epcY w ((a,c)::L) i = c*(1-(w (a*i):ℝ)/epcD) + epcY w L i := by
  simp only [epcY,epcTabVal,epgMixTot,Nat.cast_add,Nat.cast_mul]
  ring

lemma epc_table_freq (h : epcTable N w) (a i : ℕ) :
    |Real.cos (a*Real.pi*(i/(N:ℝ)))-(1-(w (a*i):ℝ)/epcD)| ≤ 2/(epcD:ℝ) := by
  rw [abs_sub_comm,show a*Real.pi*(i/(N:ℝ))=Real.pi*((↑(a*i):ℝ)/N) by
    rw [Nat.cast_mul];ring]
  exact h _

lemma epc_mixed_point (h : epcTable N w) (i : ℕ) (L : epgMix) :
    |epgMixVal L (i/(N:ℝ)) - epcY w L i| ≤ (epgMixTot L:ℝ)*(2/(epcD:ℝ)) := by
  induction L with
  | nil => simp [epgMixVal,epcY,epgMixTot,epcTabVal]
  | cons p L ih =>
    obtain ⟨a,c⟩ := p
    rw [epgMixVal,epc_y_add,add_sub_add_comm,← mul_sub,epgMixTot,Nat.cast_add,add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg c)]
    exact add_le_add (mul_le_mul_of_nonneg_left (epc_table_freq h a i) (Nat.cast_nonneg _)) ih

lemma epc_mixed_chord (hN : 0 < N) (hs : epcSmall N L = true)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    |epgMixVal L ((i+t)/N) - epcLin t
       (epgMixVal L (i/(N:ℝ))) (epgMixVal L ((↑(i+1):ℝ)/N))| ≤
      12*(epgMixSq L:ℝ)/(8*N^2) := by
  induction L with
  | nil => simp [epgMixVal,epcLin,epgMixSq]
  | cons p L ih =>
    obtain ⟨a,c⟩ := p
    rw [epcSmall,Bool.and_eq_true,Nat.ble_eq] at hs
    specialize ih hs.2
    have hh := epc_freq_chord hN hs.1 ht i
    have he := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) c)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c),← abs_mul] at he
    have h := (abs_add_le _ _).trans (add_le_add he ih)
    rw [epgMixVal,epgMixVal,epgMixVal,epgMixSq]
    convert h using 1
    · congr 1
      unfold epcLin
      push_cast
      ring
    · push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg c)]
      ring

lemma epc_mixed (hN : 0 < N) (h : epcTable N w) (hs : epcSmall N L = true)
    (hp : 0 < epgMixTot L) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    |epgCosLaw L ((i+t)/N) - epcLin t (epcPoint w L i) (epcPoint w L (i+1))| ≤
      epcError N L := by
  have hh := epc_lin_abs ht (epc_mixed_point h i L) (epc_mixed_point h (i+1) L)
  rw [epc_lin_self] at hh
  have ht' : (0:ℝ) < epgMixTot L := by exact_mod_cast hp
  have he := (abs_add_le _ _).trans (add_le_add (epc_mixed_chord hN hs ht i) hh)
  have he' := div_le_div_of_nonneg_right he ht'.le
  rw [← abs_of_pos ht',← abs_div] at he'
  convert he' using 1
  · congr 1
    unfold epgCosLaw epcPoint epcLin
    ring
  · unfold epcError
    rw [abs_of_pos ht']
    field_simp
    <;> ring

end EPGChordMixed

section EPGChordEndpoints
open Finset
open scoped Classical
variable {n m a b i j N : ℕ} {u t δ x y z d X Y Z : ℝ} {w : ℕ → ℕ} {L : epgMix}

def epcGap (a b : ℕ) := (a-b)+(b-a)

def epcTop (N : ℕ) (w : ℕ → ℕ) (L : epgMix) (i : ℕ) :=
  epcGap (epcD*epgMixTot L) (epcTabVal w i L) / epgMixTot L + epcErr N L

def epcBot (N : ℕ) (w : ℕ → ℕ) (L : epgMix) (i : ℕ) :=
  epcD - (epcTabVal w i L / epgMixTot L + epcErr N L)

lemma epc_gap (a b : ℕ) : (epcGap a b:ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · rw [epcGap,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [epcGap,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma epc_error_scale (hN : 0 < N) (hp : 0 < epgMixTot L) :
    (epcD:ℝ)*epcError N L + 1 ≤ epcErr N L := by
  have hd : (0:ℝ)<epcD := by rw [epc_d];norm_num
  have he := (epc_div (12*epcD*epgMixSq L)
    (show 0 < 8*N^2*epgMixTot L by positivity)).2
  push_cast at he
  rw [epcErr,Nat.cast_add,Nat.cast_ofNat,epcError,mul_add,mul_div_cancel₀ _ hd.ne',
    ← mul_div_assoc,mul_left_comm,← mul_assoc (12:ℝ)]
  linarith

lemma epc_point_scale (hp : 0 < epgMixTot L) (w : ℕ → ℕ) (i : ℕ) :
    (epcD:ℝ)*epcPoint w L i = ((epcD:ℝ)*epgMixTot L-epcTabVal w i L)/epgMixTot L := by
  have hd : (0:ℝ)<epcD := by rw [epc_d];norm_num
  unfold epcPoint epcY
  field_simp

lemma epc_point_top (hN : 0 < N) (hp : 0 < epgMixTot L) (w : ℕ → ℕ) (i : ℕ) :
    |epcPoint w L i| + epcError N L ≤ (epcTop N w L i:ℝ)/epcD := by
  have hd : (0:ℝ)<epcD := by rw [epc_d];norm_num
  have he := (epc_div (epcGap (epcD*epgMixTot L) (epcTabVal w i L)) hp).2
  rw [epc_gap,Nat.cast_mul] at he
  have hs := congrArg abs (epc_point_scale hp w i)
  rw [abs_mul,abs_of_pos hd,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (epgMixTot L))] at hs
  rw [le_div_iff₀' hd,epcTop,Nat.cast_add]
  linarith only [hs,he,epc_error_scale hN hp]

lemma epc_point_bot (hN : 0 < N) (hp : 0 < epgMixTot L) (hb : 0 < epcBot N w L i) :
    (epcBot N w L i:ℝ)/epcD + epcError N L ≤ epcPoint w L i := by
  have hd : (0:ℝ)<epcD := by rw [epc_d];norm_num
  have he := (epc_div (epcTabVal w i L) hp).2
  have hs := epc_point_scale hp w i
  rw [sub_div,mul_div_cancel_right₀ _ (by positivity : (epgMixTot L:ℝ) ≠ 0)] at hs
  have hn := (Nat.sub_pos_iff_lt.mp hb).le
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_div_cancel₀ _ hd.ne',epcBot,Nat.cast_sub hn,Nat.cast_add]
  linarith only [hs,he,epc_error_scale hN hp]

def epcAbove (N : ℕ) (F : ℝ → ℝ) (Z : ℕ → ℕ) :=
  ∀ i < N, ∀ t ∈ Set.Icc (0:ℝ) 1, F ((i+t)/N) ≤ epcLin t ((Z i:ℝ)/epcD) (Z (i+1)/epcD)

def epcBelow (N : ℕ) (F : ℝ → ℝ) (Z : ℕ → ℕ) :=
  ∀ i < N, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < epcLin t ((Z i:ℝ)/epcD) (Z (i+1)/epcD) ∧
    epcLin t ((Z i:ℝ)/epcD) (Z (i+1)/epcD) ≤ F ((i+t)/N)

lemma epc_upper (hN : 0 < N) (h : epcTable N w) (hs : epcSmall N L = true)
    (hp : 0 < epgMixTot L) :
    epcAbove N (fun x => |epgCosLaw L x|) (epcTop N w L) := by
  intro i _ t ht
  apply le_trans _ (epc_lin_mono ht (epc_point_top hN hp w i) (epc_point_top hN hp w (i+1)))
  have he := epc_mixed hN h hs hp ht i
  have ha := epc_lin_abs ht (le_refl |epcPoint w L i|) (le_refl |epcPoint w L (i+1)|)
  have he' := (abs_sub_abs_le_abs_sub _ _).trans he
  change |epgCosLaw L _| ≤ _
  unfold epcLin at ha he' ⊢
  linarith only [ha,he']

lemma epc_lower (hN : 0 < N) (h : epcTable N w) (hs : epcSmall N L = true)
    (hp : 0 < epgMixTot L) (hz : ∀ i ≤ N, 0 < epcBot N w L i) :
    epcBelow N (epgCosLaw L) (epcBot N w L) := by
  intro i hi t ht
  have h₁ := hz i hi.le
  have h₂ := hz (i+1) hi
  have hd : (0:ℝ)<epcD := by rw [epc_d];norm_num
  refine ⟨epc_lin_pos ht (by positivity) (by positivity),?_⟩
  have he := (abs_le.mp (epc_mixed hN h hs hp ht i)).1
  have ha := epc_lin_mono ht (epc_point_bot hN hp h₁) (epc_point_bot hN hp h₂)
  unfold epcLin at ha he ⊢
  linarith only [ha,he]

end EPGChordEndpoints

section EPGChordAGM
open Finset
open scoped Classical
variable {x y z d X Y Z D t u v a b c e : ℝ}

lemma epc_agm (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    (x^21*y*z*d)^((24:ℝ)⁻¹) ≤ (21*x+y+z+d)/24 := by
  let w : Fin 4 → ℝ := ![21,1,1,1]
  let f : Fin 4 → ℝ := ![x,y,z,d]
  have hw (i : Fin 4) (_ : i ∈ (univ:Finset (Fin 4))) : 0 ≤ w i := by
    fin_cases i <;> norm_num [w]
  have hf (i : Fin 4) (_ : i ∈ (univ:Finset (Fin 4))) : 0 ≤ f i := by
    fin_cases i <;> simp [f,hx,hy,hz,hd]
  have hw' : 0 < ∑ i, w i := by norm_num [Fin.sum_univ_succ,w]
  have he := Real.geom_mean_le_arith_mean univ w f hw hw' hf
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_succ,w,f] at he
  simpa only [mul_assoc,add_assoc,one_div] using he

noncomputable def epcMean (x y z d X Y Z D : ℝ) :=
  (21*(x/X)+y/Y+z/Z+d/D)/24

lemma epc_scaled (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hD : 0 < D)
    (hu : 0 ≤ u) (he : u^24 ≤ x^21*y*z*d) :
    u ≤ epcMean x y z d X Y Z D * (X^21*Y*Z*D)^((24:ℝ)⁻¹) := by
  let R := X^21*Y*Z*D
  have hp : 0 < R := by unfold R;positivity
  have h := epc_agm (div_nonneg hx hX.le) (div_nonneg hy hY.le) (div_nonneg hz hZ.le)
    (div_nonneg hd hD.le)
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,Real.div_rpow
    (by positivity) hp.le] at h
  have hh : (u^24)^((24:ℝ)⁻¹) = u := by
    simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast hu (by decide : (24:ℕ) ≠ 0)
  rw [← hh]
  exact (Real.rpow_le_rpow (by positivity) he (by norm_num)).trans
    ((div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp h)

lemma epc_mean_lin (_ht : t ∈ Set.Icc (0:ℝ) 1) (hX : X = epcLin t x a)
    (hY : Y = epcLin t y b) (hZ : Z = epcLin t z c) (hD : D = epcLin t d e)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) (hd : 0 < D) :
    epcLin t (epcMean x y z d X Y Z D) (epcMean a b c e X Y Z D) = 1 := by
  have he (r s m : ℝ) (hm : m = epcLin t r s) (hm' : 0 < m) :
      epcLin t (r/m) (s/m) = 1 := by
    unfold epcLin at *
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← hm,div_self hm'.ne']
  have h₁ := he _ _ _ hX hx
  have h₂ := he _ _ _ hY hy
  have h₃ := he _ _ _ hZ hz
  have h₄ := he _ _ _ hD hd
  unfold epcLin epcMean at *
  linarith only [h₁,h₂,h₃,h₄]

lemma epc_holder (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u^24 ≤ x^21*y*z*d) (hv' : v^24 ≤ a^21*b*c*e) :
    epcLin t u v ^ 24 ≤ epcLin t x a ^ 21 * epcLin t y b * epcLin t z c * epcLin t d e := by
  have hX := epc_lin_pos ht hx ha
  have hY := epc_lin_pos ht hy hb
  have hZ := epc_lin_pos ht hz hc
  have hD := epc_lin_pos ht hd he
  have he' := epc_lin_mono ht (epc_scaled hx.le hy.le hz.le hd.le hX hY hZ hD hu hu')
    (epc_scaled ha.le hb.le hc.le he.le hX hY hZ hD hv hv')
  have hl (A B C : ℝ) : epcLin t (A*C) (B*C) = epcLin t A B*C := by unfold epcLin;ring
  rw [hl,epc_mean_lin ht rfl rfl rfl rfl hX hY hZ hD,one_mul] at he'
  have hpow (r : ℝ) (hr : 0 ≤ r) : (r^((24:ℝ)⁻¹))^24 = r := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hr (by decide : (24:ℕ) ≠ 0)
  exact (pow_le_pow_left₀ (epc_lin_nn ht hu hv) he' 24).trans (hpow _ (by positivity)).le

end EPGChordAGM

section EPGChordRoot
open Finset
open scoped Classical
variable {n m a b i j N : ℕ} {u t δ x y z d X Y Z : ℝ} {w : ℕ → ℕ}
    {A B C J : ℕ → ℕ} {L M P Q : epgMix}

def epcRootNode (x z a b c : ℕ) :=
  Nat.ble 1 z && Nat.ble 1 a && Nat.ble 1 b && Nat.ble 1 c &&
    Nat.ble (x^24) (z^21*a*b*c)

lemma epc_node {x z a b c : ℕ} (h : epcRootNode x z a b c = true) :
    0 < (z:ℝ)/epcD ∧ 0 < (a:ℝ)/epcD ∧ 0 < (b:ℝ)/epcD ∧ 0 < (c:ℝ)/epcD ∧
    ((x:ℝ)/epcD)^24 ≤ ((z:ℝ)/epcD)^21*((a:ℝ)/epcD)*((b:ℝ)/epcD)*((c:ℝ)/epcD) := by
  simp only [epcRootNode,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hz,ha⟩,hb⟩,hc⟩,he⟩ := h
  have hp : (0:ℝ)<epcD := by rw [epc_d];norm_num
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_⟩
  rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    ← pow_succ,← pow_succ,← pow_succ]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)

lemma epc_root_unit {F G H I : ℝ → ℝ} {D : ℕ → ℕ}
    (hF : epcAbove N F D) (hnn : ∀ x, 0 ≤ F x)
    (hG : epcBelow N G A) (hH : epcBelow N H B) (hI : epcBelow N I C)
    (hc : ∀ i ≤ N, epcRootNode (D i) (J i) (A i) (B i) (C i) = true) :
    epcAbove N (epfLowWt F (fun x => G x * H x * I x)) J := by
  intro i hi t ht
  obtain ⟨hx,hy,hz,hd,hu⟩ := epc_node (hc i hi.le)
  obtain ⟨ha,hb,hc,he,hv⟩ := epc_node (hc (i+1) hi)
  have hD (j : ℕ) : 0 ≤ (D j:ℝ)/epcD := by positivity
  have hh := epc_holder ht hx hy hz hd ha hb hc he (hD _) (hD _) hu hv
  obtain ⟨hg,hg'⟩ := hG i hi t ht
  obtain ⟨hh₀,hh'⟩ := hH i hi t ht
  obtain ⟨hi₀,hi'⟩ := hI i hi t ht
  have hJ := epc_lin_pos ht hx ha
  have hg₁ := hg.trans_le hg'
  have hh₁ := hh₀.trans_le hh'
  have hi₁ := hi₀.trans_le hi'
  let r := (i+t)/N
  let V := G r * H r * I r
  let Z := epcLin t ((J i:ℝ)/epcD) ((J (i+1):ℝ)/epcD)
  have hV : 0 < V := mul_pos (mul_pos hg₁ hh₁) hi₁
  have hb' : (F r)^24 ≤ Z^21*V := by
    apply (pow_le_pow_left₀ (hnn _) (hF i hi t ht) 24).trans
    apply hh.trans
    unfold V
    rw [mul_assoc,mul_assoc,mul_assoc (G r)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hg' (mul_le_mul hh' hi' hi₀.le hh₁.le)
        (mul_nonneg hh₀.le hi₀.le) hg₁.le) (pow_nonneg hJ.le _)
  have hp : 0 ≤ (F r)^24/V := div_nonneg (by positivity) hV.le
  have hpow : (Z^21)^((1:ℝ)/21) = Z := by
    simpa only [Nat.cast_ofNat,one_div] using
      Real.pow_rpow_inv_natCast hJ.le (by decide : (21:ℕ) ≠ 0)
  exact (Real.rpow_le_rpow hp ((div_le_iff₀ hV).mpr hb') (by norm_num : (0:ℝ) ≤ 1/21)).trans hpow.le

def epcAdmissible (N : ℕ) (L : epgMix) : Bool :=
  epcSmall N L && Nat.ble 1 (epgMixTot L)

def epcNode (N : ℕ) (w : ℕ → ℕ) (L M P Q : epgMix) (J : ℕ → ℕ) (i : ℕ) :=
  epcRootNode (epcTop N w L i) (J i) (epcBot N w M i) (epcBot N w P i) (epcBot N w Q i)

def epcNodes (b m : ℕ) (w : ℕ → ℕ) (L M P Q : epgMix) (J : ℕ → ℕ) :=
  let N := m*b
  let f := epcNode N w L M P Q J
  epcAdmissible N L && epcAdmissible N M && epcAdmissible N P && epcAdmissible N Q &&
    epcAll b m f && f N

noncomputable def epcLow (L M P Q : epgMix) :=
  epfLowWt (fun x => |epgCosLaw L x|)
    (fun x => epgCosLaw M x * epgCosLaw P x * epgCosLaw Q x)

lemma epc_nodes (hb : 0 < b) (hm : 0 < m) (h : epcTable (m*b) w)
    (hc : epcNodes b m w L M P Q J = true) :
    epcAbove (m*b) (epcLow L M P Q) J := by
  simp only [epcNodes,epcAdmissible,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨hL,hM⟩,hP⟩,hQ⟩,ha⟩,ht⟩ := hc
  have hn (i : ℕ) (hi : i ≤ m*b) :
      epcNode (m*b) w L M P Q J i = true := by
    rcases hi.eq_or_lt with rfl|hi
    · exact ht
    · exact epc_all hb ha _ hi
  have h0 := hn
  simp only [epcNode,epcRootNode,Bool.and_eq_true,Nat.ble_eq] at h0
  have hp := Nat.mul_pos hm hb
  exact epc_root_unit (epc_upper hp h hL.1 hL.2) (fun _ => abs_nonneg _)
    (epc_lower hp h hM.1 hM.2 (fun i hi => (h0 i hi).1.1.1.2))
    (epc_lower hp h hP.1 hP.2 (fun i hi => (h0 i hi).1.1.2))
    (epc_lower hp h hQ.1 hQ.2 (fun i hi => (h0 i hi).1.2)) hn

end EPGChordRoot

section EPGChordSpline
open Finset
open scoped Classical
variable {n m a b i j N : ℕ} {u t δ x y z d X Y Z : ℝ} {w h : ℕ → ℕ}

noncomputable def epcSpline (m : ℕ) (h : ℕ → ℕ) (x : ℝ) :=
  let j := ⌊m*x⌋₊
  epcLin (m*x-(j:ℝ)) (h j) (h (j+1))

lemma epc_lin_zero (x y : ℝ) : epcLin 0 x y = x := by simp [epcLin]
lemma epc_lin_one (x y : ℝ) : epcLin 1 x y = y := by simp [epcLin]

lemma epc_mesh (hm : 0 < m) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j < m, ∃ t ∈ Set.Icc (0:ℝ) 1, x = (j+t)/m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rcases hx.2.eq_or_lt with he|hl
  · have hh : ((↑(m-1):ℝ)+1) = m := by rw [Nat.cast_sub hm,Nat.cast_one,sub_add_cancel]
    exact ⟨m-1,by omega,1,⟨zero_le_one,le_refl _⟩,by rw [hh,div_self hp.ne',he]⟩
  let j := ⌊m*x⌋₊
  have hj : (j:ℝ) ≤ m*x := Nat.floor_le (mul_nonneg hp.le hx.1)
  have hj' : j < m := by exact_mod_cast hj.trans_lt (mul_lt_of_lt_one_right hp hl)
  refine ⟨j,hj',m*x-(j:ℝ),⟨sub_nonneg.mpr hj,?_⟩,?_⟩
  · have hh : m*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  · rw [add_sub_cancel, mul_div_cancel_left₀ _ hp.ne']

lemma epc_spline_at (hm : 0 < m) (h : ℕ → ℕ) (j : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    epcSpline m h ((j+t)/m) = epcLin t (h j) (h (j+1)) := by
  unfold epcSpline
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  rcases ht.2.eq_or_lt with rfl|h'
  · simp only [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.floor_natCast,sub_self]
    simp [epcLin]
  have hj : ⌊(j:ℝ)+t⌋₊ = j := by
    exact (Nat.floor_eq_iff (by linarith [ht.1,Nat.cast_nonneg (α:=ℝ) j])).mpr
      ⟨le_add_of_nonneg_right ht.1,add_lt_add_right h' _⟩
  simp only [hj,add_sub_cancel_left]

def epcPiece (b : ℕ) (h : ℕ → ℕ) (i d : ℕ) :=
  (b-(i % b+d))*h (i/b)+(i % b+d)*h (i/b+1)

lemma epc_piece (hb : 0 < b) (h : ℕ → ℕ) (i : ℕ) (hd : j ≤ 1) :
    (epcPiece b h i j:ℝ)/b =
      epcLin ((((i % b:ℕ):ℝ)+j)/b) (h (i/b)) (h (i/b+1)) := by
  have hp : i % b+j ≤ b := by have := Nat.mod_lt i hb;omega
  rw [epcPiece]
  push_cast [Nat.cast_sub hp]
  unfold epcLin
  field_simp

lemma epc_spline_pull (hm : 0 < m) (hb : 0 < b) (h : ℕ → ℕ) (i : ℕ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    epcSpline m h ((i+t)/(↑(m*b):ℝ)) =
      epcLin t ((epcPiece b h i 0:ℝ)/b) ((epcPiece b h i 1:ℝ)/b) := by
  have hi : (↑(i % b):ℝ)+1 ≤ b := by exact_mod_cast Nat.mod_lt i hb
  have he : (↑(i % b):ℝ)+(↑(i/b):ℝ)*b=i := by exact_mod_cast Nat.mod_add_div' i b
  have hh : (i+t)/(↑(m*b):ℝ)=((↑(i/b):ℝ)+(((i % b:ℕ):ℝ)+t)/b)/m := by
    rw [Nat.cast_mul]
    field_simp
    linarith
  have hs : (((i % b:ℕ):ℝ)+t)/b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ht.1) (Nat.cast_nonneg _),
      (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
  rw [hh,epc_spline_at hm h _ hs,epc_piece hb h i (by decide : 0 ≤ 1),
    epc_piece hb h i (by decide : 1 ≤ 1)]
  unfold epcLin
  push_cast
  ring

lemma epc_spline_bounds (hm : 0 < m) (hp : ∀ j ≤ m, 0 < h j) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, l ≤ epcSpline m h x ∧ epcSpline m h x ≤ U := by
  let U := ∑ j ∈ range (m+1), (h j:ℝ)
  have h₀ (j : ℕ) (hj : j ≤ m) : (1:ℝ) ≤ h j := by exact_mod_cast hp j hj
  have h₁ (j : ℕ) (hj : j ≤ m) : (h j:ℝ) ≤ U :=
    single_le_sum (f:=fun i => (h i:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨1,U,zero_lt_one,zero_lt_one.trans_le ((h₀ 0 (Nat.zero_le _)).trans (h₁ 0 (Nat.zero_le _))),?_⟩
  intro x hx
  obtain ⟨j,hj,t,ht,rfl⟩ := epc_mesh hm hx
  rw [epc_spline_at hm _ _ ht]
  exact ⟨(epc_lin_self t 1).ge.trans (epc_lin_mono ht (h₀ _ hj.le) (h₀ _ hj)),
    (epc_lin_mono ht (h₁ _ hj.le) (h₁ _ hj)).trans (epc_lin_self _ _).le⟩

end EPGChordSpline

section EPGChordProduct
open Finset
open scoped Classical
variable {n m a b i j N : ℕ} {u t δ x y z d X Y Z : ℝ} {w h g : ℕ → ℕ} {F : ℝ → ℝ}

lemma epc_lin_product (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ z)
    (he : x*Y + y*X - (x*X + y*Y) ≤ z) :
    4*epcLin t x y*epcLin t X Y ≤ epcLin t (4*x*X+z) (4*y*Y+z) := by
  have hh : 0 ≤ 4*t*(1-t) := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  have he' : 4*t*(1-t) ≤ 1 := by linarith [sq_nonneg (2*t-1)]
  have hs := (mul_le_mul_of_nonneg_left he hh).trans (mul_le_of_le_one_left hz he')
  unfold epcLin
  linarith only [hs]

def epcCross (u v x y : ℕ) := u*y + v*x - (u*x + v*y)

def epcTerm (b : ℕ) (h w : ℕ → ℕ) (i j : ℕ) :=
  let x := epcPiece b h i 0
  let y := epcPiece b h i 1
  4*w (i+j)*epcPiece b h i j + epcCross (w i) (w (i+1)) x y

lemma epc_cross (u v x y : ℕ) :
    (u:ℝ)*y + (v:ℝ)*x - (u*x + v*y) ≤ epcCross u v x y := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show u*y+v*x ≤ epcCross u v x y+(u*x+v*y) by unfold epcCross;omega)

lemma epc_term (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b) (h w : ℕ → ℕ) (i : ℕ) :
    (4*b*epcD:ℝ) *
      (epcLin t ((w i:ℝ)/epcD) ((w (i+1):ℝ)/epcD) *
       epcLin t ((epcPiece b h i 0:ℝ)/b) ((epcPiece b h i 1:ℝ)/b)) ≤
      epcLin t (epcTerm b h w i 0) (epcTerm b h w i 1) := by
  let x := epcPiece b h i 0
  let y := epcPiece b h i 1
  have hd : (0:ℝ) < epcD := by rw [epc_d];norm_num
  have hh := epc_lin_product ht (Nat.cast_nonneg (α:=ℝ) _) (epc_cross (w i) (w (i+1)) x y)
  apply le_trans _ (hh.trans (le_of_eq ?_))
  · apply le_of_eq
    unfold epcLin x y
    field_simp
  · simp only [epcTerm,x,y,Nat.add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

lemma epc_product (hm : 0 < m) (hb : 0 < b) (hF : epcAbove (m*b) F w)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ℕ → ℕ) (hi : i < m*b) :
    (4*b*epcD:ℝ) *
      (F ((i+t)/(↑(m*b):ℝ)) * epcSpline m h ((i+t)/(↑(m*b):ℝ))) ≤
      epcLin t (epcTerm b h w i 0) (epcTerm b h w i 1) := by
  rw [epc_spline_pull hm hb h i ht]
  apply le_trans _ (epc_term ht hb h w i)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF i hi t ht)
    (epc_lin_nn ht (by positivity) (by positivity))) (by positivity)

lemma epc_sum_lin (n : ℕ) (t : ℝ) (f g : ℕ → ℝ) :
    ∑ i ∈ range n, epcLin t (f i) (g i) =
      epcLin t (∑ i ∈ range n, f i) (∑ i ∈ range n, g i) := by
  unfold epcLin
  rw [sum_add_distrib,← mul_sum,← mul_sum]

end EPGChordProduct

section EPGChordTransfer
open Finset
open scoped Classical
variable {n m a b i j N Q : ℕ} {u t δ x y z d X Y Z : ℝ} {w h g : ℕ → ℕ} {F : ℝ → ℝ}

def epcSum (b m : ℕ) (w h : ℕ → ℕ) (j r : ℕ) :=
  epgNatSum (fun a => epcTerm b h w (a*m+j) r) b

def epcStep (b m : ℕ) (w h g : ℕ → ℕ) (Q : ℕ) :=
  epgNatAll (fun j => Nat.ble (epcSum b m w h j 0) (4*b*Q*g j) &&
    Nat.ble (epcSum b m w h j 1) (4*b*Q*g (j+1))) m

def epcPositive (m : ℕ) (h : ℕ → ℕ) :=
  epgNatAll (fun j => Nat.ble 1 (h j)) (m+1)

lemma epc_positive (hp : epcPositive m h=true) : ∀ j ≤ m, 0 < h j := by
  simp only [epcPositive,epg_nat_all,Nat.ble_eq] at hp
  exact fun j hj => hp j (Nat.lt_succ_of_le hj)

lemma epc_sum_step (hm : 0 < m) (hb : 0 < b) (hF : epcAbove (m*b) F w)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ℕ → ℕ) (hj : j < m) :
    (4*b*epcD:ℝ) * epgTr b F (epcSpline m h) ((j+t)/m) ≤
      epcLin t (epcSum b m w h j 0) (epcSum b m w h j 1) := by
  rw [epgTr,mul_sum,epcSum,epcSum,epg_nat_sum,epg_nat_sum,Nat.cast_sum,Nat.cast_sum,← epc_sum_lin]
  apply sum_le_sum
  intro i hi
  have he : (i+(j+t)/m)/b = (((↑(i*m+j):ℝ)+t)/(↑(m*b):ℝ)) := by
    push_cast
    field_simp
    <;> ring
  have hi' : i*m + j < m*b := by
    calc
      _ < i*m + m := Nat.add_lt_add_left hj _
      _ = (i+1)*m := by ring
      _ ≤ m*b := by rw [mul_comm m];exact Nat.mul_le_mul_right m (mem_range.mp hi)
  rw [he]
  exact epc_product hm hb hF ht h hi'

lemma epc_transfer (hm : 0 < m) (hb : 0 < b) (hF : epcAbove (m*b) F w)
    (hc : epcStep b m w h g Q = true) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    epgTr b F (epcSpline m h) x ≤ (Q/(epcD:ℝ))*epcSpline m g x := by
  obtain ⟨j,hj,t,ht,rfl⟩ := epc_mesh hm hx
  have hd : (0:ℝ) < epcD := by rw [epc_d];norm_num
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*b*epcD by positivity)
  apply (epc_sum_step hm hb hF ht h hj).trans
  rw [epcStep,epg_nat_all] at hc
  specialize hc j hj
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at hc
  have h₀ : (epcSum b m w h j 0:ℝ) ≤ 4*b*Q*g j := by exact_mod_cast hc.1
  have h₁ : (epcSum b m w h j 1:ℝ) ≤ 4*b*Q*g (j+1) := by exact_mod_cast hc.2
  rw [epc_spline_at hm g j ht]
  apply (epc_lin_mono ht h₀ h₁).trans
  apply le_of_eq
  unfold epcLin
  field_simp

lemma epc_super (hm : 0 < m) (hb : 0 < b) (hF : epcAbove (m*b) F w)
    (hc : epcStep b m w h h Q = true) (hp : epcPositive m h = true) :
    epgSuper b F (Q/(epcD:ℝ)) := by
  obtain ⟨l,U,hl,hU,hg⟩ := epc_spline_bounds hm (epc_positive hp)
  exact ⟨epcSpline m h,l,U,hl,hU,fun x hx =>
    ⟨(hg x hx).1,(hg x hx).2,epc_transfer hm hb hF hc x hx⟩⟩

end EPGChordTransfer

section EPGChordLow
open Finset
open scoped Classical
variable {b n m i c a r D R S T W H J Q : ℕ} {aux : Bool} {x s : ℝ} {p : ℕ → ℝ}

def epcUnit : epgMix := [(0,1)]
def epcPair : epgMix := [(0,5000),(2,3100),(6,3100),(4,961),(8,961)]

def epcFirst (b : ℕ) (aux : Bool) :=
  if aux then (if b=4 then epgMaskMix true 1 else epcUnit)
  else if b=81 then epcPair else epgMaskMix false 1

def epcNext (b : ℕ) (aux : Bool) (z : ℕ) :=
  if aux then epcUnit else if b=81 then epgMaskMix false z else epcUnit

lemma epc_unit (x : ℝ) : epgCosLaw epcUnit x = 1 := by
  simp [epgCosLaw,epcUnit,epgMixVal,epgMixTot]

lemma epc_pair (x : ℝ) :
    epgCosLaw epcPair x = epgSingle false x * epgSingle false (3*x) := by
  have he := epg_freq_add (a:=8) (b:=4) (c:=6) (d:=2) x (by norm_num) (by norm_num)
  unfold epgFreq at he
  norm_num [epgCosLaw,epcPair,epgMixVal,epgMixTot,epgSingle,epfCos]
  ring_nf at he ⊢
  linarith

lemma epc_masks (b : ℕ) (aux : Bool) (x : ℝ) :
    epgCosLaw (epcFirst b aux) x * epgCosLaw (epcNext b aux 9) x *
      epgCosLaw (epcNext b aux 27) x = epgMask aux b x := by
  cases aux
  · by_cases h : b=81
    · norm_num [epcFirst,epcNext,h,epc_pair,epg_mask_mix_eq,epgMask,epfVM,prod_range_succ,epgSingle]
      <;> ring
    simp [epcFirst,epcNext,h,epc_unit,epg_mask_mix_eq,epgMask,epfVM,epgSingle]
  · by_cases h : b=4 <;>
      simp [epcFirst,epcNext,h,epc_unit,epg_mask_mix_eq,epgMask,epfVA,epgSingle]

noncomputable def epcLowLaw (b : ℕ) (aux : Bool) :=
  epcLow (epgRootMix b) (epcFirst b aux) (epcNext b aux 9) (epcNext b aux 27)

lemma epc_low_eq (hb : b=81 ∨ b=4 ∨ b=6 ∨ b=7)
    (hp : ∀ i < b, p i = epgTripleDigit b i) (aux : Bool) :
    epcLowLaw b aux = epfLowWt (fun x => ‖epfRay b p x‖) (epgMask aux b) := by
  unfold epcLowLaw epcLow
  simp only [epc_masks,epg_root_norm hb hp]

def epcVec (A : ℕ) := fun i => epgDigitN A i 32

def epcLowCheck (b : ℕ) (aux : Bool) (m R W H J Q : ℕ) :=
  let w := epcTapeVal R W (m*b)
  Nat.ble 1 m && Nat.ble 2 b && Nat.ble 1 Q && Nat.beq (R % (m*b)) 0 &&
    epcPositive m (epcVec H) &&
    epcNodes b m w (epgRootMix b) (epcFirst b aux) (epcNext b aux 9) (epcNext b aux 27) (epcVec J) &&
    epcStep b m (epcVec J) (epcVec H) (epcVec H) Q

def epcLowProof (b : ℕ) (aux : Bool) (s : ℝ) :=
  ∃ q : ℝ, 0 < q ∧ q < (b:ℝ)^s ∧ epgSuper b (epcLowLaw b aux) q

lemma epc_low_check (ht : epcTapeGood R W) (hc : epcLowCheck b aux m R W H J Q = true)
    (h : Q^a < epcD^a*b^n) (he : (n:ℝ) ≤ s*a) : epcLowProof b aux s := by
  simp only [epcLowCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hm,hb⟩,hq⟩,hd⟩,hp⟩,hn⟩,hs⟩ := hc
  have hm' : 0 < m := hm
  have hb' : 0 < b := by omega
  have hD : 0 < epcD := by decide
  have hw := epc_tape ht (Nat.mul_pos hm' hb') (Nat.dvd_of_mod_eq_zero hd)
  exact ⟨(Q/(epcD:ℝ)),by positivity,epg_rational_lt hb hD h he,
    epc_super hm' hb' (epc_nodes hb' hm' hw hn) hs hp⟩

end EPGChordLow

section EPTNodes

def eptLowNodes (b : ℕ) (aux : Bool) (m R W J : ℕ) :=
  epcNode (m*b) (epcTapeVal R W (m*b)) (epgRootMix b) (epcFirst b aux)
    (epcNext b aux 9) (epcNext b aux 27) (epcVec J)

def eptStep (b m H J Q : ℕ) (j : ℕ) :=
  Nat.ble (epcSum b m (epcVec J) (epcVec H) j 0) (4*b*Q*epcVec H j) &&
    Nat.ble (epcSum b m (epcVec J) (epcVec H) j 1) (4*b*Q*epcVec H (j+1))

def eptLowBasic (b : ℕ) (aux : Bool) (m R H Q : ℕ) :=
  Nat.ble 1 m && Nat.ble 2 b && Nat.ble 1 Q && Nat.beq (R % (m*b)) 0 &&
    epcPositive m (epcVec H) &&
    (epcAdmissible (m*b) (epgRootMix b) && epcAdmissible (m*b) (epcFirst b aux) &&
    epcAdmissible (m*b) (epcNext b aux 9) && epcAdmissible (m*b) (epcNext b aux 27))

lemma ept_low {b m R W H J Q : ℕ} {aux : Bool}
    (h : eptLowBasic b aux m R H Q = true)
    (hn : eptSlice (eptLowNodes b aux m R W J) 0 (m*b+1))
    (hs : eptSlice (eptStep b m H J Q) 0 m) :
    epcLowCheck b aux m R W H J Q = true := by
  let f := eptLowNodes b aux m R W J
  have hh : epcAll b m f = true := ept_array
    (fun j hj hj' => hn j hj (Nat.lt_succ_of_lt hj'))
  have hh' : f (m*b) = true := hn _ (Nat.zero_le _) (Nat.lt_succ_self _)
  have he := ept_all hs
  simp only [eptLowBasic,Bool.and_eq_true] at h
  simp only [epcLowCheck,epcNodes,Bool.and_eq_true]
  exact ⟨⟨h.1,⟨⟨h.2,hh⟩,hh'⟩⟩,he⟩

end EPTNodes
