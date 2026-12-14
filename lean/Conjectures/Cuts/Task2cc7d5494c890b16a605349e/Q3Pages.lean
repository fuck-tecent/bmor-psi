import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3KnotsG
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Part

namespace PrimeAP.Q3Pages
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimeAP.Group3 PrimeAP.PackedPower3 PrimeAP.ScalarLayers3 PrimeAP.CellPages3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 1024 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg5 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 1280 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg6 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 1536 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg7 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 1792 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg8 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 2048 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg9 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 2304 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg10 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 2560 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg11 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 2816 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg12 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 3072 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg13 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 3328 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg14 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 3584 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg15 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 3840 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg16 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 4096 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg17 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 4352 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg18 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 4608 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg19 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 4864 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg20 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 5120 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg21 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 5376 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg22 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 5632 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg23 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 5888 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg24 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 6144 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg25 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 6400 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg26 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 6656 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg27 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 6912 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg28 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 7168 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg29 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 7424 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg30 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 7680 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg31 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 7936 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg32 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 8192 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg33 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 8448 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg34 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 8704 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg35 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 8960 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg36 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 9216 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg37 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 9472 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg38 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 9728 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg39 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 9984 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg40 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 10240 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg41 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 10496 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg42 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 10752 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg43 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 11008 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg44 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 11264 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg45 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 11520 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg46 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 11776 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg47 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 12032 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg48 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 12288 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg49 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 12544 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg50 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 12800 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg51 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 13056 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg52 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 13312 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg53 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 13568 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg54 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 13824 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg55 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 14080 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg56 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 14336 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg57 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 14592 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg58 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 14848 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg59 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 15104 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg60 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 15360 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg61 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 15616 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg62 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 15872 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg63 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 16128 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg64 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 16384 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg65 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 16640 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg66 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 16896 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg67 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 17152 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg68 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 17408 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg69 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 17664 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg70 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 17920 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg71 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 18176 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg72 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 18432 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg73 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 18688 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg74 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 18944 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg75 : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 19200 79 :=
  page_ok3 hm (by decide +kernel)

theorem ok : PageOK3 3 PrimeAP.Q3KnotsG.knots (PrimeAP.regTable3 hm) 0 19279 :=
  (page_join3 (page_join3 (page_join3 (page_join3 (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 pg3)) (page_join3 (page_join3 pg4 pg5) (page_join3 pg6 (page_join3 pg7 pg8)))) (page_join3 (page_join3 (page_join3 pg9 pg10) (page_join3 pg11 (page_join3 pg12 pg13))) (page_join3 (page_join3 pg14 pg15) (page_join3 pg16 (page_join3 pg17 pg18))))) (page_join3 (page_join3 (page_join3 (page_join3 pg19 pg20) (page_join3 pg21 pg22)) (page_join3 (page_join3 pg23 pg24) (page_join3 pg25 (page_join3 pg26 pg27)))) (page_join3 (page_join3 (page_join3 pg28 pg29) (page_join3 pg30 (page_join3 pg31 pg32))) (page_join3 (page_join3 pg33 pg34) (page_join3 pg35 (page_join3 pg36 pg37)))))) (page_join3 (page_join3 (page_join3 (page_join3 (page_join3 pg38 pg39) (page_join3 pg40 pg41)) (page_join3 (page_join3 pg42 pg43) (page_join3 pg44 (page_join3 pg45 pg46)))) (page_join3 (page_join3 (page_join3 pg47 pg48) (page_join3 pg49 (page_join3 pg50 pg51))) (page_join3 (page_join3 pg52 pg53) (page_join3 pg54 (page_join3 pg55 pg56))))) (page_join3 (page_join3 (page_join3 (page_join3 pg57 pg58) (page_join3 pg59 pg60)) (page_join3 (page_join3 pg61 pg62) (page_join3 pg63 (page_join3 pg64 pg65)))) (page_join3 (page_join3 (page_join3 pg66 pg67) (page_join3 pg68 (page_join3 pg69 pg70))) (page_join3 (page_join3 pg71 pg72) (page_join3 pg73 (page_join3 pg74 pg75)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def gLo_val : {v : ℕ // v = gridWord3 3 PrimeAP.Q3KnotsG.knots false} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def gLo : ℕ := gLo_val.val
theorem gLo_eq : gLo = gridWord3 3 PrimeAP.Q3KnotsG.knots false := gLo_val.property

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def gHi_val : {v : ℕ // v = gridWord3 3 PrimeAP.Q3KnotsG.knots true} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def gHi : ℕ := gHi_val.val
theorem gHi_eq : gHi = gridWord3 3 PrimeAP.Q3KnotsG.knots true := gHi_val.property

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_0_val : {v : ℕ // v = spreadOneBlock3 3 0 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_0 : ℕ := s1_0_val.val
private theorem s1_0_ok : ScalarBlockOK 3 1 0 s1_0 := by
  unfold s1_0; rw [s1_0_val.property]
  exact spreadOneBlock3_ok (t := 0) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_1_val : {v : ℕ // v = spreadOneBlock3 3 1 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_1 : ℕ := s1_1_val.val
private theorem s1_1_ok : ScalarBlockOK 3 1 1 s1_1 := by
  unfold s1_1; rw [s1_1_val.property]
  exact spreadOneBlock3_ok (t := 1) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_2_val : {v : ℕ // v = spreadOneBlock3 3 2 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_2 : ℕ := s1_2_val.val
private theorem s1_2_ok : ScalarBlockOK 3 1 2 s1_2 := by
  unfold s1_2; rw [s1_2_val.property]
  exact spreadOneBlock3_ok (t := 2) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_3_val : {v : ℕ // v = spreadOneBlock3 3 3 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_3 : ℕ := s1_3_val.val
private theorem s1_3_ok : ScalarBlockOK 3 1 3 s1_3 := by
  unfold s1_3; rw [s1_3_val.property]
  exact spreadOneBlock3_ok (t := 3) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_4_val : {v : ℕ // v = spreadOneBlock3 3 4 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_4 : ℕ := s1_4_val.val
private theorem s1_4_ok : ScalarBlockOK 3 1 4 s1_4 := by
  unfold s1_4; rw [s1_4_val.property]
  exact spreadOneBlock3_ok (t := 4) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_5_val : {v : ℕ // v = spreadOneBlock3 3 5 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_5 : ℕ := s1_5_val.val
private theorem s1_5_ok : ScalarBlockOK 3 1 5 s1_5 := by
  unfold s1_5; rw [s1_5_val.property]
  exact spreadOneBlock3_ok (t := 5) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_6_val : {v : ℕ // v = spreadOneBlock3 3 6 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_6 : ℕ := s1_6_val.val
private theorem s1_6_ok : ScalarBlockOK 3 1 6 s1_6 := by
  unfold s1_6; rw [s1_6_val.property]
  exact spreadOneBlock3_ok (t := 6) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_7_val : {v : ℕ // v = spreadOneBlock3 3 7 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_7 : ℕ := s1_7_val.val
private theorem s1_7_ok : ScalarBlockOK 3 1 7 s1_7 := by
  unfold s1_7; rw [s1_7_val.property]
  exact spreadOneBlock3_ok (t := 7) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def s1_8_val : {v : ℕ // v = spreadOneBlock3 3 8 PrimeAP.Q3Part.merged} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def s1_8 : ℕ := s1_8_val.val
private theorem s1_8_ok : ScalarBlockOK 3 1 8 s1_8 := by
  unfold s1_8; rw [s1_8_val.property]
  exact spreadOneBlock3_ok (t := 8) hm (by decide) PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.1 PrimeAP.Q3Part.merged_ok.2

noncomputable def s1 : List ℕ := [s1_0, s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8]
theorem s1_ok : ∀ i ≤ 11, ScalarBlockOK 3 1 i (s1.getD i 0) := by
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1_0_ok
  · exact s1_1_ok
  · exact s1_2_ok
  · exact s1_3_ok
  · exact s1_4_ok
  · exact s1_5_ok
  · exact s1_6_ok
  · exact s1_7_ok
  · exact s1_8_ok
  · exact scalarBlockOK_one_zero hm (by decide) (by decide)
  · exact scalarBlockOK_one_zero hm (by decide) (by decide)
  · exact scalarBlockOK_one_zero hm (by decide) (by decide)

theorem fits1 : Fits (PrimeAP.width 3) (PrimeAP.span 3 1) (SP3 3 1).coeff :=
  fits_layer1_3 hm (by decide)

end PrimeAP.Q3Pages
