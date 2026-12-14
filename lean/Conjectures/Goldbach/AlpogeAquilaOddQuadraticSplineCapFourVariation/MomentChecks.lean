import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MomentColumns0
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MomentColumns1
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.AtomData

section

namespace AquilaSpline
namespace KernelCert

def positiveMoment (p : ℕ) : ℕ → ℤ
  | k => match p with
    | 0 => column0 k
    | 1 => column1 k
    | 2 => column2 k
    | 3 => column3 k
    | 4 => column4 k
    | 5 => column5 k
    | _ => 0

def cumMoment (n p : ℕ) : ℤ :=
  if n ≤ 1024 then (-1)^p*(positiveMoment p 1024-positiveMoment p (1024-n))
  else (-1)^p*(positiveMoment p 1024-corrTable 0*0^p)+positiveMoment p (n-1025)

def stepIndex (i : ℕ) : ℤ := i-1024

def momentStepTest (k : ℕ) : Bool := (List.range 6).all (fun p ↦
  cumMoment (k+1) p == cumMoment k p+corrTable (stepIndex k).natAbs*(stepIndex k)^p)

end KernelCert
end AquilaSpline

end

section

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 4096 in
theorem stepMomEval0 : (List.range (24-0)).all (fun r ↦ momentStepTest (0+r)) = true := by decide

theorem stepMomR0_24 : validRange momentStepTest 0 24 := validRange_list stepMomEval0

set_option maxRecDepth 4096 in
theorem stepMomEval24 : (List.range (48-24)).all (fun r ↦ momentStepTest (24+r)) = true := by decide

theorem stepMomR24_48 : validRange momentStepTest 24 48 := validRange_list stepMomEval24

set_option maxRecDepth 4096 in
theorem stepMomEval48 : (List.range (72-48)).all (fun r ↦ momentStepTest (48+r)) = true := by decide

theorem stepMomR48_72 : validRange momentStepTest 48 72 := validRange_list stepMomEval48

set_option maxRecDepth 4096 in
theorem stepMomEval72 : (List.range (96-72)).all (fun r ↦ momentStepTest (72+r)) = true := by decide

theorem stepMomR72_96 : validRange momentStepTest 72 96 := validRange_list stepMomEval72

set_option maxRecDepth 4096 in
theorem stepMomEval96 : (List.range (120-96)).all (fun r ↦ momentStepTest (96+r)) = true := by decide

theorem stepMomR96_120 : validRange momentStepTest 96 120 := validRange_list stepMomEval96

set_option maxRecDepth 4096 in
theorem stepMomEval120 : (List.range (144-120)).all (fun r ↦ momentStepTest (120+r)) = true := by decide

theorem stepMomR120_144 : validRange momentStepTest 120 144 := validRange_list stepMomEval120

set_option maxRecDepth 4096 in
theorem stepMomEval144 : (List.range (168-144)).all (fun r ↦ momentStepTest (144+r)) = true := by decide

theorem stepMomR144_168 : validRange momentStepTest 144 168 := validRange_list stepMomEval144

set_option maxRecDepth 4096 in
theorem stepMomEval168 : (List.range (192-168)).all (fun r ↦ momentStepTest (168+r)) = true := by decide

theorem stepMomR168_192 : validRange momentStepTest 168 192 := validRange_list stepMomEval168

set_option maxRecDepth 4096 in
theorem stepMomEval192 : (List.range (216-192)).all (fun r ↦ momentStepTest (192+r)) = true := by decide

theorem stepMomR192_216 : validRange momentStepTest 192 216 := validRange_list stepMomEval192

set_option maxRecDepth 4096 in
theorem stepMomEval216 : (List.range (240-216)).all (fun r ↦ momentStepTest (216+r)) = true := by decide

theorem stepMomR216_240 : validRange momentStepTest 216 240 := validRange_list stepMomEval216

set_option maxRecDepth 4096 in
theorem stepMomEval240 : (List.range (264-240)).all (fun r ↦ momentStepTest (240+r)) = true := by decide

theorem stepMomR240_264 : validRange momentStepTest 240 264 := validRange_list stepMomEval240

set_option maxRecDepth 4096 in
theorem stepMomEval264 : (List.range (288-264)).all (fun r ↦ momentStepTest (264+r)) = true := by decide

theorem stepMomR264_288 : validRange momentStepTest 264 288 := validRange_list stepMomEval264

set_option maxRecDepth 4096 in
theorem stepMomEval288 : (List.range (312-288)).all (fun r ↦ momentStepTest (288+r)) = true := by decide

theorem stepMomR288_312 : validRange momentStepTest 288 312 := validRange_list stepMomEval288

set_option maxRecDepth 4096 in
theorem stepMomEval312 : (List.range (336-312)).all (fun r ↦ momentStepTest (312+r)) = true := by decide

theorem stepMomR312_336 : validRange momentStepTest 312 336 := validRange_list stepMomEval312

set_option maxRecDepth 4096 in
theorem stepMomEval336 : (List.range (360-336)).all (fun r ↦ momentStepTest (336+r)) = true := by decide

theorem stepMomR336_360 : validRange momentStepTest 336 360 := validRange_list stepMomEval336

set_option maxRecDepth 4096 in
theorem stepMomEval360 : (List.range (384-360)).all (fun r ↦ momentStepTest (360+r)) = true := by decide

theorem stepMomR360_384 : validRange momentStepTest 360 384 := validRange_list stepMomEval360

set_option maxRecDepth 4096 in
theorem stepMomEval384 : (List.range (408-384)).all (fun r ↦ momentStepTest (384+r)) = true := by decide

theorem stepMomR384_408 : validRange momentStepTest 384 408 := validRange_list stepMomEval384

set_option maxRecDepth 4096 in
theorem stepMomEval408 : (List.range (432-408)).all (fun r ↦ momentStepTest (408+r)) = true := by decide

theorem stepMomR408_432 : validRange momentStepTest 408 432 := validRange_list stepMomEval408

set_option maxRecDepth 4096 in
theorem stepMomEval432 : (List.range (456-432)).all (fun r ↦ momentStepTest (432+r)) = true := by decide

theorem stepMomR432_456 : validRange momentStepTest 432 456 := validRange_list stepMomEval432

set_option maxRecDepth 4096 in
theorem stepMomEval456 : (List.range (480-456)).all (fun r ↦ momentStepTest (456+r)) = true := by decide

theorem stepMomR456_480 : validRange momentStepTest 456 480 := validRange_list stepMomEval456

set_option maxRecDepth 4096 in
theorem stepMomEval480 : (List.range (504-480)).all (fun r ↦ momentStepTest (480+r)) = true := by decide

theorem stepMomR480_504 : validRange momentStepTest 480 504 := validRange_list stepMomEval480

set_option maxRecDepth 4096 in
theorem stepMomEval504 : (List.range (528-504)).all (fun r ↦ momentStepTest (504+r)) = true := by decide

theorem stepMomR504_528 : validRange momentStepTest 504 528 := validRange_list stepMomEval504

set_option maxRecDepth 4096 in
theorem stepMomEval528 : (List.range (552-528)).all (fun r ↦ momentStepTest (528+r)) = true := by decide

theorem stepMomR528_552 : validRange momentStepTest 528 552 := validRange_list stepMomEval528

set_option maxRecDepth 4096 in
theorem stepMomEval552 : (List.range (576-552)).all (fun r ↦ momentStepTest (552+r)) = true := by decide

theorem stepMomR552_576 : validRange momentStepTest 552 576 := validRange_list stepMomEval552

set_option maxRecDepth 4096 in
theorem stepMomEval576 : (List.range (600-576)).all (fun r ↦ momentStepTest (576+r)) = true := by decide

theorem stepMomR576_600 : validRange momentStepTest 576 600 := validRange_list stepMomEval576

set_option maxRecDepth 4096 in
theorem stepMomEval600 : (List.range (624-600)).all (fun r ↦ momentStepTest (600+r)) = true := by decide

theorem stepMomR600_624 : validRange momentStepTest 600 624 := validRange_list stepMomEval600

set_option maxRecDepth 4096 in
theorem stepMomEval624 : (List.range (648-624)).all (fun r ↦ momentStepTest (624+r)) = true := by decide

theorem stepMomR624_648 : validRange momentStepTest 624 648 := validRange_list stepMomEval624

set_option maxRecDepth 4096 in
theorem stepMomEval648 : (List.range (672-648)).all (fun r ↦ momentStepTest (648+r)) = true := by decide

theorem stepMomR648_672 : validRange momentStepTest 648 672 := validRange_list stepMomEval648

set_option maxRecDepth 4096 in
theorem stepMomEval672 : (List.range (696-672)).all (fun r ↦ momentStepTest (672+r)) = true := by decide

theorem stepMomR672_696 : validRange momentStepTest 672 696 := validRange_list stepMomEval672

set_option maxRecDepth 4096 in
theorem stepMomEval696 : (List.range (720-696)).all (fun r ↦ momentStepTest (696+r)) = true := by decide

theorem stepMomR696_720 : validRange momentStepTest 696 720 := validRange_list stepMomEval696

set_option maxRecDepth 4096 in
theorem stepMomEval720 : (List.range (744-720)).all (fun r ↦ momentStepTest (720+r)) = true := by decide

theorem stepMomR720_744 : validRange momentStepTest 720 744 := validRange_list stepMomEval720

set_option maxRecDepth 4096 in
theorem stepMomEval744 : (List.range (768-744)).all (fun r ↦ momentStepTest (744+r)) = true := by decide

theorem stepMomR744_768 : validRange momentStepTest 744 768 := validRange_list stepMomEval744

set_option maxRecDepth 4096 in
theorem stepMomEval768 : (List.range (792-768)).all (fun r ↦ momentStepTest (768+r)) = true := by decide

theorem stepMomR768_792 : validRange momentStepTest 768 792 := validRange_list stepMomEval768

set_option maxRecDepth 4096 in
theorem stepMomEval792 : (List.range (816-792)).all (fun r ↦ momentStepTest (792+r)) = true := by decide

theorem stepMomR792_816 : validRange momentStepTest 792 816 := validRange_list stepMomEval792

set_option maxRecDepth 4096 in
theorem stepMomEval816 : (List.range (840-816)).all (fun r ↦ momentStepTest (816+r)) = true := by decide

theorem stepMomR816_840 : validRange momentStepTest 816 840 := validRange_list stepMomEval816

set_option maxRecDepth 4096 in
theorem stepMomEval840 : (List.range (864-840)).all (fun r ↦ momentStepTest (840+r)) = true := by decide

theorem stepMomR840_864 : validRange momentStepTest 840 864 := validRange_list stepMomEval840

set_option maxRecDepth 4096 in
theorem stepMomEval864 : (List.range (888-864)).all (fun r ↦ momentStepTest (864+r)) = true := by decide

theorem stepMomR864_888 : validRange momentStepTest 864 888 := validRange_list stepMomEval864

set_option maxRecDepth 4096 in
theorem stepMomEval888 : (List.range (912-888)).all (fun r ↦ momentStepTest (888+r)) = true := by decide

theorem stepMomR888_912 : validRange momentStepTest 888 912 := validRange_list stepMomEval888

set_option maxRecDepth 4096 in
theorem stepMomEval912 : (List.range (936-912)).all (fun r ↦ momentStepTest (912+r)) = true := by decide

theorem stepMomR912_936 : validRange momentStepTest 912 936 := validRange_list stepMomEval912

set_option maxRecDepth 4096 in
theorem stepMomEval936 : (List.range (960-936)).all (fun r ↦ momentStepTest (936+r)) = true := by decide

theorem stepMomR936_960 : validRange momentStepTest 936 960 := validRange_list stepMomEval936

set_option maxRecDepth 4096 in
theorem stepMomEval960 : (List.range (984-960)).all (fun r ↦ momentStepTest (960+r)) = true := by decide

theorem stepMomR960_984 : validRange momentStepTest 960 984 := validRange_list stepMomEval960

set_option maxRecDepth 4096 in
theorem stepMomEval984 : (List.range (1008-984)).all (fun r ↦ momentStepTest (984+r)) = true := by decide

theorem stepMomR984_1008 : validRange momentStepTest 984 1008 := validRange_list stepMomEval984

set_option maxRecDepth 4096 in
theorem stepMomEval1008 : (List.range (1032-1008)).all (fun r ↦ momentStepTest (1008+r)) = true := by decide

theorem stepMomR1008_1032 : validRange momentStepTest 1008 1032 := validRange_list stepMomEval1008

set_option maxRecDepth 4096 in
theorem stepMomEval1032 : (List.range (1056-1032)).all (fun r ↦ momentStepTest (1032+r)) = true := by decide

theorem stepMomR1032_1056 : validRange momentStepTest 1032 1056 := validRange_list stepMomEval1032

set_option maxRecDepth 4096 in
theorem stepMomEval1056 : (List.range (1080-1056)).all (fun r ↦ momentStepTest (1056+r)) = true := by decide

theorem stepMomR1056_1080 : validRange momentStepTest 1056 1080 := validRange_list stepMomEval1056

set_option maxRecDepth 4096 in
theorem stepMomEval1080 : (List.range (1104-1080)).all (fun r ↦ momentStepTest (1080+r)) = true := by decide

theorem stepMomR1080_1104 : validRange momentStepTest 1080 1104 := validRange_list stepMomEval1080

set_option maxRecDepth 4096 in
theorem stepMomEval1104 : (List.range (1128-1104)).all (fun r ↦ momentStepTest (1104+r)) = true := by decide

theorem stepMomR1104_1128 : validRange momentStepTest 1104 1128 := validRange_list stepMomEval1104

set_option maxRecDepth 4096 in
theorem stepMomEval1128 : (List.range (1152-1128)).all (fun r ↦ momentStepTest (1128+r)) = true := by decide

theorem stepMomR1128_1152 : validRange momentStepTest 1128 1152 := validRange_list stepMomEval1128

set_option maxRecDepth 4096 in
theorem stepMomEval1152 : (List.range (1176-1152)).all (fun r ↦ momentStepTest (1152+r)) = true := by decide

theorem stepMomR1152_1176 : validRange momentStepTest 1152 1176 := validRange_list stepMomEval1152

set_option maxRecDepth 4096 in
theorem stepMomEval1176 : (List.range (1200-1176)).all (fun r ↦ momentStepTest (1176+r)) = true := by decide

theorem stepMomR1176_1200 : validRange momentStepTest 1176 1200 := validRange_list stepMomEval1176

set_option maxRecDepth 4096 in
theorem stepMomEval1200 : (List.range (1224-1200)).all (fun r ↦ momentStepTest (1200+r)) = true := by decide

theorem stepMomR1200_1224 : validRange momentStepTest 1200 1224 := validRange_list stepMomEval1200

set_option maxRecDepth 4096 in
theorem stepMomEval1224 : (List.range (1248-1224)).all (fun r ↦ momentStepTest (1224+r)) = true := by decide

theorem stepMomR1224_1248 : validRange momentStepTest 1224 1248 := validRange_list stepMomEval1224

set_option maxRecDepth 4096 in
theorem stepMomEval1248 : (List.range (1272-1248)).all (fun r ↦ momentStepTest (1248+r)) = true := by decide

theorem stepMomR1248_1272 : validRange momentStepTest 1248 1272 := validRange_list stepMomEval1248

set_option maxRecDepth 4096 in
theorem stepMomEval1272 : (List.range (1296-1272)).all (fun r ↦ momentStepTest (1272+r)) = true := by decide

theorem stepMomR1272_1296 : validRange momentStepTest 1272 1296 := validRange_list stepMomEval1272

set_option maxRecDepth 4096 in
theorem stepMomEval1296 : (List.range (1320-1296)).all (fun r ↦ momentStepTest (1296+r)) = true := by decide

theorem stepMomR1296_1320 : validRange momentStepTest 1296 1320 := validRange_list stepMomEval1296

set_option maxRecDepth 4096 in
theorem stepMomEval1320 : (List.range (1344-1320)).all (fun r ↦ momentStepTest (1320+r)) = true := by decide

theorem stepMomR1320_1344 : validRange momentStepTest 1320 1344 := validRange_list stepMomEval1320

set_option maxRecDepth 4096 in
theorem stepMomEval1344 : (List.range (1368-1344)).all (fun r ↦ momentStepTest (1344+r)) = true := by decide

theorem stepMomR1344_1368 : validRange momentStepTest 1344 1368 := validRange_list stepMomEval1344

set_option maxRecDepth 4096 in
theorem stepMomEval1368 : (List.range (1392-1368)).all (fun r ↦ momentStepTest (1368+r)) = true := by decide

theorem stepMomR1368_1392 : validRange momentStepTest 1368 1392 := validRange_list stepMomEval1368

set_option maxRecDepth 4096 in
theorem stepMomEval1392 : (List.range (1416-1392)).all (fun r ↦ momentStepTest (1392+r)) = true := by decide

theorem stepMomR1392_1416 : validRange momentStepTest 1392 1416 := validRange_list stepMomEval1392

set_option maxRecDepth 4096 in
theorem stepMomEval1416 : (List.range (1440-1416)).all (fun r ↦ momentStepTest (1416+r)) = true := by decide

theorem stepMomR1416_1440 : validRange momentStepTest 1416 1440 := validRange_list stepMomEval1416

set_option maxRecDepth 4096 in
theorem stepMomEval1440 : (List.range (1464-1440)).all (fun r ↦ momentStepTest (1440+r)) = true := by decide

theorem stepMomR1440_1464 : validRange momentStepTest 1440 1464 := validRange_list stepMomEval1440

set_option maxRecDepth 4096 in
theorem stepMomEval1464 : (List.range (1488-1464)).all (fun r ↦ momentStepTest (1464+r)) = true := by decide

theorem stepMomR1464_1488 : validRange momentStepTest 1464 1488 := validRange_list stepMomEval1464

set_option maxRecDepth 4096 in
theorem stepMomEval1488 : (List.range (1512-1488)).all (fun r ↦ momentStepTest (1488+r)) = true := by decide

theorem stepMomR1488_1512 : validRange momentStepTest 1488 1512 := validRange_list stepMomEval1488

set_option maxRecDepth 4096 in
theorem stepMomEval1512 : (List.range (1536-1512)).all (fun r ↦ momentStepTest (1512+r)) = true := by decide

theorem stepMomR1512_1536 : validRange momentStepTest 1512 1536 := validRange_list stepMomEval1512

set_option maxRecDepth 4096 in
theorem stepMomEval1536 : (List.range (1560-1536)).all (fun r ↦ momentStepTest (1536+r)) = true := by decide

theorem stepMomR1536_1560 : validRange momentStepTest 1536 1560 := validRange_list stepMomEval1536

set_option maxRecDepth 4096 in
theorem stepMomEval1560 : (List.range (1584-1560)).all (fun r ↦ momentStepTest (1560+r)) = true := by decide

theorem stepMomR1560_1584 : validRange momentStepTest 1560 1584 := validRange_list stepMomEval1560

set_option maxRecDepth 4096 in
theorem stepMomEval1584 : (List.range (1608-1584)).all (fun r ↦ momentStepTest (1584+r)) = true := by decide

theorem stepMomR1584_1608 : validRange momentStepTest 1584 1608 := validRange_list stepMomEval1584

set_option maxRecDepth 4096 in
theorem stepMomEval1608 : (List.range (1632-1608)).all (fun r ↦ momentStepTest (1608+r)) = true := by decide

theorem stepMomR1608_1632 : validRange momentStepTest 1608 1632 := validRange_list stepMomEval1608

set_option maxRecDepth 4096 in
theorem stepMomEval1632 : (List.range (1656-1632)).all (fun r ↦ momentStepTest (1632+r)) = true := by decide

theorem stepMomR1632_1656 : validRange momentStepTest 1632 1656 := validRange_list stepMomEval1632

set_option maxRecDepth 4096 in
theorem stepMomEval1656 : (List.range (1680-1656)).all (fun r ↦ momentStepTest (1656+r)) = true := by decide

theorem stepMomR1656_1680 : validRange momentStepTest 1656 1680 := validRange_list stepMomEval1656

set_option maxRecDepth 4096 in
theorem stepMomEval1680 : (List.range (1704-1680)).all (fun r ↦ momentStepTest (1680+r)) = true := by decide

theorem stepMomR1680_1704 : validRange momentStepTest 1680 1704 := validRange_list stepMomEval1680

set_option maxRecDepth 4096 in
theorem stepMomEval1704 : (List.range (1728-1704)).all (fun r ↦ momentStepTest (1704+r)) = true := by decide

theorem stepMomR1704_1728 : validRange momentStepTest 1704 1728 := validRange_list stepMomEval1704

set_option maxRecDepth 4096 in
theorem stepMomEval1728 : (List.range (1752-1728)).all (fun r ↦ momentStepTest (1728+r)) = true := by decide

theorem stepMomR1728_1752 : validRange momentStepTest 1728 1752 := validRange_list stepMomEval1728

set_option maxRecDepth 4096 in
theorem stepMomEval1752 : (List.range (1776-1752)).all (fun r ↦ momentStepTest (1752+r)) = true := by decide

theorem stepMomR1752_1776 : validRange momentStepTest 1752 1776 := validRange_list stepMomEval1752

set_option maxRecDepth 4096 in
theorem stepMomEval1776 : (List.range (1800-1776)).all (fun r ↦ momentStepTest (1776+r)) = true := by decide

theorem stepMomR1776_1800 : validRange momentStepTest 1776 1800 := validRange_list stepMomEval1776

set_option maxRecDepth 4096 in
theorem stepMomEval1800 : (List.range (1824-1800)).all (fun r ↦ momentStepTest (1800+r)) = true := by decide

theorem stepMomR1800_1824 : validRange momentStepTest 1800 1824 := validRange_list stepMomEval1800

set_option maxRecDepth 4096 in
theorem stepMomEval1824 : (List.range (1848-1824)).all (fun r ↦ momentStepTest (1824+r)) = true := by decide

theorem stepMomR1824_1848 : validRange momentStepTest 1824 1848 := validRange_list stepMomEval1824

set_option maxRecDepth 4096 in
theorem stepMomEval1848 : (List.range (1872-1848)).all (fun r ↦ momentStepTest (1848+r)) = true := by decide

theorem stepMomR1848_1872 : validRange momentStepTest 1848 1872 := validRange_list stepMomEval1848

set_option maxRecDepth 4096 in
theorem stepMomEval1872 : (List.range (1896-1872)).all (fun r ↦ momentStepTest (1872+r)) = true := by decide

theorem stepMomR1872_1896 : validRange momentStepTest 1872 1896 := validRange_list stepMomEval1872

set_option maxRecDepth 4096 in
theorem stepMomEval1896 : (List.range (1920-1896)).all (fun r ↦ momentStepTest (1896+r)) = true := by decide

theorem stepMomR1896_1920 : validRange momentStepTest 1896 1920 := validRange_list stepMomEval1896

set_option maxRecDepth 4096 in
theorem stepMomEval1920 : (List.range (1944-1920)).all (fun r ↦ momentStepTest (1920+r)) = true := by decide

theorem stepMomR1920_1944 : validRange momentStepTest 1920 1944 := validRange_list stepMomEval1920

set_option maxRecDepth 4096 in
theorem stepMomEval1944 : (List.range (1968-1944)).all (fun r ↦ momentStepTest (1944+r)) = true := by decide

theorem stepMomR1944_1968 : validRange momentStepTest 1944 1968 := validRange_list stepMomEval1944

set_option maxRecDepth 4096 in
theorem stepMomEval1968 : (List.range (1992-1968)).all (fun r ↦ momentStepTest (1968+r)) = true := by decide

theorem stepMomR1968_1992 : validRange momentStepTest 1968 1992 := validRange_list stepMomEval1968

set_option maxRecDepth 4096 in
theorem stepMomEval1992 : (List.range (2016-1992)).all (fun r ↦ momentStepTest (1992+r)) = true := by decide

theorem stepMomR1992_2016 : validRange momentStepTest 1992 2016 := validRange_list stepMomEval1992

set_option maxRecDepth 4096 in
theorem stepMomEval2016 : (List.range (2040-2016)).all (fun r ↦ momentStepTest (2016+r)) = true := by decide

theorem stepMomR2016_2040 : validRange momentStepTest 2016 2040 := validRange_list stepMomEval2016

set_option maxRecDepth 4096 in
theorem stepMomEval2040 : (List.range (2049-2040)).all (fun r ↦ momentStepTest (2040+r)) = true := by decide

theorem stepMomR2040_2049 : validRange momentStepTest 2040 2049 := validRange_list stepMomEval2040

theorem stepMomR0_48 : validRange momentStepTest 0 48 := validRange_join stepMomR0_24 stepMomR24_48

theorem stepMomR48_96 : validRange momentStepTest 48 96 := validRange_join stepMomR48_72 stepMomR72_96

theorem stepMomR96_144 : validRange momentStepTest 96 144 := validRange_join stepMomR96_120 stepMomR120_144

theorem stepMomR144_192 : validRange momentStepTest 144 192 := validRange_join stepMomR144_168 stepMomR168_192

theorem stepMomR192_240 : validRange momentStepTest 192 240 := validRange_join stepMomR192_216 stepMomR216_240

theorem stepMomR240_288 : validRange momentStepTest 240 288 := validRange_join stepMomR240_264 stepMomR264_288

theorem stepMomR288_336 : validRange momentStepTest 288 336 := validRange_join stepMomR288_312 stepMomR312_336

theorem stepMomR336_384 : validRange momentStepTest 336 384 := validRange_join stepMomR336_360 stepMomR360_384

theorem stepMomR384_432 : validRange momentStepTest 384 432 := validRange_join stepMomR384_408 stepMomR408_432

theorem stepMomR432_480 : validRange momentStepTest 432 480 := validRange_join stepMomR432_456 stepMomR456_480

theorem stepMomR480_528 : validRange momentStepTest 480 528 := validRange_join stepMomR480_504 stepMomR504_528

theorem stepMomR528_576 : validRange momentStepTest 528 576 := validRange_join stepMomR528_552 stepMomR552_576

theorem stepMomR576_624 : validRange momentStepTest 576 624 := validRange_join stepMomR576_600 stepMomR600_624

theorem stepMomR624_672 : validRange momentStepTest 624 672 := validRange_join stepMomR624_648 stepMomR648_672

theorem stepMomR672_720 : validRange momentStepTest 672 720 := validRange_join stepMomR672_696 stepMomR696_720

theorem stepMomR720_768 : validRange momentStepTest 720 768 := validRange_join stepMomR720_744 stepMomR744_768

theorem stepMomR768_816 : validRange momentStepTest 768 816 := validRange_join stepMomR768_792 stepMomR792_816

theorem stepMomR816_864 : validRange momentStepTest 816 864 := validRange_join stepMomR816_840 stepMomR840_864

theorem stepMomR864_912 : validRange momentStepTest 864 912 := validRange_join stepMomR864_888 stepMomR888_912

theorem stepMomR912_960 : validRange momentStepTest 912 960 := validRange_join stepMomR912_936 stepMomR936_960

theorem stepMomR960_1008 : validRange momentStepTest 960 1008 := validRange_join stepMomR960_984 stepMomR984_1008

theorem stepMomR1008_1056 : validRange momentStepTest 1008 1056 := validRange_join stepMomR1008_1032 stepMomR1032_1056

theorem stepMomR1056_1104 : validRange momentStepTest 1056 1104 := validRange_join stepMomR1056_1080 stepMomR1080_1104

theorem stepMomR1104_1152 : validRange momentStepTest 1104 1152 := validRange_join stepMomR1104_1128 stepMomR1128_1152

theorem stepMomR1152_1200 : validRange momentStepTest 1152 1200 := validRange_join stepMomR1152_1176 stepMomR1176_1200

theorem stepMomR1200_1248 : validRange momentStepTest 1200 1248 := validRange_join stepMomR1200_1224 stepMomR1224_1248

theorem stepMomR1248_1296 : validRange momentStepTest 1248 1296 := validRange_join stepMomR1248_1272 stepMomR1272_1296

theorem stepMomR1296_1344 : validRange momentStepTest 1296 1344 := validRange_join stepMomR1296_1320 stepMomR1320_1344

theorem stepMomR1344_1392 : validRange momentStepTest 1344 1392 := validRange_join stepMomR1344_1368 stepMomR1368_1392

theorem stepMomR1392_1440 : validRange momentStepTest 1392 1440 := validRange_join stepMomR1392_1416 stepMomR1416_1440

theorem stepMomR1440_1488 : validRange momentStepTest 1440 1488 := validRange_join stepMomR1440_1464 stepMomR1464_1488

theorem stepMomR1488_1536 : validRange momentStepTest 1488 1536 := validRange_join stepMomR1488_1512 stepMomR1512_1536

theorem stepMomR1536_1584 : validRange momentStepTest 1536 1584 := validRange_join stepMomR1536_1560 stepMomR1560_1584

theorem stepMomR1584_1632 : validRange momentStepTest 1584 1632 := validRange_join stepMomR1584_1608 stepMomR1608_1632

theorem stepMomR1632_1680 : validRange momentStepTest 1632 1680 := validRange_join stepMomR1632_1656 stepMomR1656_1680

theorem stepMomR1680_1728 : validRange momentStepTest 1680 1728 := validRange_join stepMomR1680_1704 stepMomR1704_1728

theorem stepMomR1728_1776 : validRange momentStepTest 1728 1776 := validRange_join stepMomR1728_1752 stepMomR1752_1776

theorem stepMomR1776_1824 : validRange momentStepTest 1776 1824 := validRange_join stepMomR1776_1800 stepMomR1800_1824

theorem stepMomR1824_1872 : validRange momentStepTest 1824 1872 := validRange_join stepMomR1824_1848 stepMomR1848_1872

theorem stepMomR1872_1920 : validRange momentStepTest 1872 1920 := validRange_join stepMomR1872_1896 stepMomR1896_1920

theorem stepMomR1920_1968 : validRange momentStepTest 1920 1968 := validRange_join stepMomR1920_1944 stepMomR1944_1968

theorem stepMomR1968_2016 : validRange momentStepTest 1968 2016 := validRange_join stepMomR1968_1992 stepMomR1992_2016

theorem stepMomR2016_2049 : validRange momentStepTest 2016 2049 := validRange_join stepMomR2016_2040 stepMomR2040_2049

theorem stepMomR0_96 : validRange momentStepTest 0 96 := validRange_join stepMomR0_48 stepMomR48_96

theorem stepMomR96_192 : validRange momentStepTest 96 192 := validRange_join stepMomR96_144 stepMomR144_192

theorem stepMomR192_288 : validRange momentStepTest 192 288 := validRange_join stepMomR192_240 stepMomR240_288

theorem stepMomR288_384 : validRange momentStepTest 288 384 := validRange_join stepMomR288_336 stepMomR336_384

theorem stepMomR384_480 : validRange momentStepTest 384 480 := validRange_join stepMomR384_432 stepMomR432_480

theorem stepMomR480_576 : validRange momentStepTest 480 576 := validRange_join stepMomR480_528 stepMomR528_576

theorem stepMomR576_672 : validRange momentStepTest 576 672 := validRange_join stepMomR576_624 stepMomR624_672

theorem stepMomR672_768 : validRange momentStepTest 672 768 := validRange_join stepMomR672_720 stepMomR720_768

theorem stepMomR768_864 : validRange momentStepTest 768 864 := validRange_join stepMomR768_816 stepMomR816_864

theorem stepMomR864_960 : validRange momentStepTest 864 960 := validRange_join stepMomR864_912 stepMomR912_960

theorem stepMomR960_1056 : validRange momentStepTest 960 1056 := validRange_join stepMomR960_1008 stepMomR1008_1056

theorem stepMomR1056_1152 : validRange momentStepTest 1056 1152 := validRange_join stepMomR1056_1104 stepMomR1104_1152

theorem stepMomR1152_1248 : validRange momentStepTest 1152 1248 := validRange_join stepMomR1152_1200 stepMomR1200_1248

theorem stepMomR1248_1344 : validRange momentStepTest 1248 1344 := validRange_join stepMomR1248_1296 stepMomR1296_1344

theorem stepMomR1344_1440 : validRange momentStepTest 1344 1440 := validRange_join stepMomR1344_1392 stepMomR1392_1440

theorem stepMomR1440_1536 : validRange momentStepTest 1440 1536 := validRange_join stepMomR1440_1488 stepMomR1488_1536

theorem stepMomR1536_1632 : validRange momentStepTest 1536 1632 := validRange_join stepMomR1536_1584 stepMomR1584_1632

theorem stepMomR1632_1728 : validRange momentStepTest 1632 1728 := validRange_join stepMomR1632_1680 stepMomR1680_1728

theorem stepMomR1728_1824 : validRange momentStepTest 1728 1824 := validRange_join stepMomR1728_1776 stepMomR1776_1824

theorem stepMomR1824_1920 : validRange momentStepTest 1824 1920 := validRange_join stepMomR1824_1872 stepMomR1872_1920

theorem stepMomR1920_2016 : validRange momentStepTest 1920 2016 := validRange_join stepMomR1920_1968 stepMomR1968_2016

theorem stepMomR0_192 : validRange momentStepTest 0 192 := validRange_join stepMomR0_96 stepMomR96_192

theorem stepMomR192_384 : validRange momentStepTest 192 384 := validRange_join stepMomR192_288 stepMomR288_384

theorem stepMomR384_576 : validRange momentStepTest 384 576 := validRange_join stepMomR384_480 stepMomR480_576

theorem stepMomR576_768 : validRange momentStepTest 576 768 := validRange_join stepMomR576_672 stepMomR672_768

theorem stepMomR768_960 : validRange momentStepTest 768 960 := validRange_join stepMomR768_864 stepMomR864_960

theorem stepMomR960_1152 : validRange momentStepTest 960 1152 := validRange_join stepMomR960_1056 stepMomR1056_1152

theorem stepMomR1152_1344 : validRange momentStepTest 1152 1344 := validRange_join stepMomR1152_1248 stepMomR1248_1344

theorem stepMomR1344_1536 : validRange momentStepTest 1344 1536 := validRange_join stepMomR1344_1440 stepMomR1440_1536

theorem stepMomR1536_1728 : validRange momentStepTest 1536 1728 := validRange_join stepMomR1536_1632 stepMomR1632_1728

theorem stepMomR1728_1920 : validRange momentStepTest 1728 1920 := validRange_join stepMomR1728_1824 stepMomR1824_1920

theorem stepMomR1920_2049 : validRange momentStepTest 1920 2049 := validRange_join stepMomR1920_2016 stepMomR2016_2049

theorem stepMomR0_384 : validRange momentStepTest 0 384 := validRange_join stepMomR0_192 stepMomR192_384

theorem stepMomR384_768 : validRange momentStepTest 384 768 := validRange_join stepMomR384_576 stepMomR576_768

theorem stepMomR768_1152 : validRange momentStepTest 768 1152 := validRange_join stepMomR768_960 stepMomR960_1152

theorem stepMomR1152_1536 : validRange momentStepTest 1152 1536 := validRange_join stepMomR1152_1344 stepMomR1344_1536

theorem stepMomR1536_1920 : validRange momentStepTest 1536 1920 := validRange_join stepMomR1536_1728 stepMomR1728_1920

theorem stepMomR0_768 : validRange momentStepTest 0 768 := validRange_join stepMomR0_384 stepMomR384_768

theorem stepMomR768_1536 : validRange momentStepTest 768 1536 := validRange_join stepMomR768_1152 stepMomR1152_1536

theorem stepMomR1536_2049 : validRange momentStepTest 1536 2049 := validRange_join stepMomR1536_1920 stepMomR1920_2049

theorem stepMomR0_1536 : validRange momentStepTest 0 1536 := validRange_join stepMomR0_768 stepMomR768_1536

theorem stepMomR0_2049 : validRange momentStepTest 0 2049 := validRange_join stepMomR0_1536 stepMomR1536_2049

theorem moment_step_num {k p : ℕ} (hk : k < 2049) (hp : p < 6) :
    cumMoment (k+1) p = cumMoment k p+corrTable (stepIndex k).natAbs*(stepIndex k)^p :=
  beq_iff_eq.mp (List.all_eq_true.mp (stepMomR0_2049 k (Nat.zero_le _) hk) p (List.mem_range.mpr hp))

end KernelCert
end AquilaSpline

end
