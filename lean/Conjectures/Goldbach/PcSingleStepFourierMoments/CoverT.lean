import Conjectures.Goldbach.PcSingleStepFourierMoments.Cover
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table0
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table1
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table2
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table3
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table4
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table5
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table6
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table7
import Conjectures.Goldbach.PcSingleStepFourierMoments.Table8

namespace PCMom

theorem cov_test_eq100 : Covers (fun i j => scalarTest 10000000000 10000000000 3431372549 6 10607181496 25696972494 i j = true) 0 5000000000 :=
  (connect (patch test_eq100_0)
    (patch test_eq100_4669917685))

theorem cov_test_eq205 : Covers (fun i j => scalarTest 10000000000 10000000000 3431372549 6 10705093119 25804397869 i j = true) 0 5000000000 :=
  (connect (patch test_eq205_0)
    (patch test_eq205_4746899201))

theorem cov_test_multiA00 : Covers (fun i j => scalarTest 9950000000 10000000000 3301886792 6 11120040472 26876601309 i j = true) 0 5000000000 :=
  (patch test_multiA00_0)

theorem cov_test_multiA01 : Covers (fun i j => scalarTest 9910000000 9950000000 3301886792 6 11120040472 26984129473 i j = true) 0 5000000000 :=
  (patch test_multiA01_0)

theorem cov_test_multiA1 : Covers (fun i j => scalarTest 9840000000 9910000000 3070175439 6 11120040472 29160896545 i j = true) 0 5000000000 :=
  (connect (patch test_multiA1_0)
    (patch test_multiA1_4471353583))

theorem cov_test_multiA2 : Covers (fun i j => scalarTest 9790000000 9840000000 3070175439 6 11120040472 29308856811 i j = true) 0 5000000000 :=
  (patch test_multiA2_0)

theorem cov_test_multiA3 : Covers (fun i j => scalarTest 9750000000 9790000000 3070175439 6 11120040472 29428317541 i j = true) 0 5000000000 :=
  (patch test_multiA3_0)

theorem cov_test_multiA4 : Covers (fun i j => scalarTest 9715000000 9750000000 3070175439 6 11120040472 29533652940 i j = true) 0 5000000000 :=
  (patch test_multiA4_0)

theorem cov_test_multiB0 : Covers (fun i j => scalarTest 9690000000 9715000000 2651515152 12 11120040472 34184174597 i j = true) 0 5000000000 :=
  (connect (patch test_multiB0_0)
    (patch test_multiB0_3532291691))

theorem cov_test_multiB1 : Covers (fun i j => scalarTest 9670000000 9690000000 2651515152 12 11120040472 34254625635 i j = true) 0 5000000000 :=
  (connect (patch test_multiB1_0)
    (patch test_multiB1_3114008907))

theorem cov_test_multiB2 : Covers (fun i j => scalarTest 9655000000 9670000000 2651515152 12 11120040472 34307655214 i j = true) 0 5000000000 :=
  (connect (patch test_multiB2_0)
    (patch test_multiB2_2763696147))

theorem cov_test_multiB30 : Covers (fun i j => scalarTest 9648000000 9655000000 2364864865 16 11120040472 38442443745 i j = true) 0 5000000000 :=
  (connect (connect (patch test_multiB30_0)
    (patch test_multiB30_2505917667))
    (patch test_multiB30_4673124962))

theorem cov_test_multiB31 : Covers (fun i j => scalarTest 9642000000 9648000000 2364864865 16 11120040472 38466312037 i j = true) 0 5000000000 :=
  (connect (connect (patch test_multiB31_0)
    (patch test_multiB31_2357936429))
    (patch test_multiB31_4588685396))

theorem cov_test_multiC0 : Covers (fun i j => scalarTest 9632000000 9642000000 2215189873 20 11120040472 41086011568 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch test_multiC0_0)
    (patch test_multiC0_1321517910))
    (patch test_multiC0_2627970950))
    (patch test_multiC0_4035701738))

theorem cov_test_multiC1 : Covers (fun i j => scalarTest 9624000000 9632000000 2215189873 20 11120040472 41120107026 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch test_multiC1_0)
    (patch test_multiC1_1070505575))
    (patch test_multiC1_2327866861))
    (patch test_multiC1_3807746965))

theorem cov_test_multiC2 : Covers (fun i j => scalarTest 9618000000 9624000000 2215189873 20 11120040472 41145715834 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch test_multiC2_0)
    (patch test_multiC2_859643431))
    (patch test_multiC2_2064273265))
    (patch test_multiC2_3580033122))

theorem cov_test_multiC3 : Covers (fun i j => scalarTest 9613000000 9618000000 2215189873 20 11120040472 41167080123 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (patch test_multiC3_0)
    (patch test_multiC3_341130724))
    (patch test_multiC3_1350701118))
    (patch test_multiC3_2712918742))
    (patch test_multiC3_4263099226))

theorem cov_test_multiC40 : Covers (fun i j => scalarTest 9611000000 9613000000 2187500000 20 11120040472 41693211565 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch test_multiC40_0)
    (patch test_multiC40_975913749))
    (patch test_multiC40_2335556668))
    (patch test_multiC40_3931893904))

theorem cov_test_multiC41 : Covers (fun i j => scalarTest 9609000000 9611000000 2187500000 20 11120040472 41701875664 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch test_multiC41_0)
    (patch test_multiC41_762357269))
    (patch test_multiC41_2023626839))
    (patch test_multiC41_3649675403))

theorem cov_test_multiD0 : Covers (fun i j => scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (patch test_multiD0_0)
    (patch test_multiD0_258000001))
    (patch test_multiD0_707039416))
    (patch test_multiD0_1206474160))
    (patch test_multiD0_1765108680))
    (patch test_multiD0_2399133415))
    (patch test_multiD0_3105973123))
    (patch test_multiD0_3827125263))
    (patch test_multiD0_4528313531))

theorem cov_test_multiD1 : Covers (fun i j => scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (patch test_multiD1_0)
    (patch test_multiD1_335514651))
    (patch test_multiD1_834515853))
    (patch test_multiD1_1377486133))
    (patch test_multiD1_1982944703))
    (patch test_multiD1_2668979860))
    (patch test_multiD1_3421277041))
    (patch test_multiD1_4179663713))
    (patch test_multiD1_4851930789))

theorem cov_test_multiD2 : Covers (fun i j => scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (patch test_multiD2_0)
    (patch test_multiD2_240194001))
    (patch test_multiD2_671050254))
    (patch test_multiD2_1176959162))
    (patch test_multiD2_1749664803))
    (patch test_multiD2_2402269603))
    (patch test_multiD2_3125920287))
    (patch test_multiD2_3878989427))
    (patch test_multiD2_4593111899))

theorem cov_test_multiD3 : Covers (fun i j => scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (patch test_multiD3_0)
    (patch test_multiD3_365806873))
    (patch test_multiD3_898295845))
    (patch test_multiD3_1466292085))
    (patch test_multiD3_2107939376))
    (patch test_multiD3_2833471409))
    (patch test_multiD3_3569663669))
    (patch test_multiD3_4305855929))
    (patch test_multiD3_4976847450))

theorem cov_test_multiD4 : Covers (fun i j => scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (patch test_multiD4_0)
    (patch test_multiD4_319828017))
    (patch test_multiD4_827163200))
    (patch test_multiD4_1378533736))
    (patch test_multiD4_2002960338))
    (patch test_multiD4_2711563294))
    (patch test_multiD4_3480135710))
    (patch test_multiD4_4256844678))
    (patch test_multiD4_4934984228))

theorem cov_test_one100 : Covers (fun i j => scalarTest 9900000000 9914529915 3431372549 6 10607181496 25894758204 i j = true) 0 5000000000 :=
  (connect (connect (patch test_one100_0)
    (patch test_one100_3614166086))
    (patch test_one100_4931357902))

theorem cov_test_one118 : Covers (fun i j => scalarTest 9915254237 9928571429 3431372549 6 10629677531 25863567114 i j = true) 0 5000000000 :=
  (connect (patch test_one118_0)
    (patch test_one118_4253223926))

theorem cov_test_one141 : Covers (fun i j => scalarTest 9929078014 9941860466 3431372549 6 10653934063 25842956166 i j = true) 0 5000000000 :=
  (connect (patch test_one141_0)
    (patch test_one141_4601011826))

theorem cov_test_one173 : Covers (fun i j => scalarTest 9942196531 9955156951 3431372549 6 10681862667 25837640119 i j = true) 0 5000000000 :=
  (connect (patch test_one173_0)
    (patch test_one173_4718047481))

theorem cov_test_one224 : Covers (fun i j => scalarTest 9955357142 9967637541 3431372549 6 10717245387 25856404789 i j = true) 0 5000000000 :=
  (connect (patch test_one224_0)
    (patch test_one224_4685500202))

theorem cov_test_one310 : Covers (fun i j => scalarTest 9967741935 9977220957 3431372549 6 10761911830 25908009162 i j = true) 0 5000000000 :=
  (connect (patch test_one310_0)
    (patch test_one310_4542626191))

theorem cov_test_one440 : Covers (fun i j => scalarTest 9977272727 9984709481 3070175439 6 10810261365 28791842022 i j = true) 0 5000000000 :=
  (patch test_one440_0)

theorem cov_test_one655 : Covers (fun i j => scalarTest 9984732824 10000000000 3431372549 6 10865454278 25821961318 i j = true) 0 5000000000 :=
  (patch test_one655_0)

theorem cov_test_two115 : Covers (fun i j => scalarTest 9826086956 9830508475 3301886792 7 10626174227 27082845229 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch test_two115_0)
    (patch test_two115_1657329173))
    (patch test_two115_2608388346))
    (patch test_two115_4637702140))

theorem cov_test_two119 : Covers (fun i j => scalarTest 9831932773 9838709678 3301886792 7 10630825784 27068472961 i j = true) 0 5000000000 :=
  (connect (connect (patch test_two119_0)
    (patch test_two119_2049841050))
    (patch test_two119_3602450305))

theorem cov_test_two125 : Covers (fun i j => scalarTest 9840000000 9849624061 3301886792 7 10637521433 27049039471 i j = true) 0 5000000000 :=
  (connect (connect (patch test_two125_0)
    (patch test_two125_2501274327))
    (patch test_two125_4335466056))

theorem cov_test_two134 : Covers (fun i j => scalarTest 9850746268 9864864865 3301886792 7 10646992335 27024787608 i j = true) 0 5000000000 :=
  (connect (connect (patch test_two134_0)
    (patch test_two134_2851737895))
    (patch test_two134_4538246634))

theorem cov_test_two149 : Covers (fun i j => scalarTest 9865771812 9884393064 3301886792 7 10661462513 26993071975 i j = true) 0 5000000000 :=
  (connect (connect (patch test_two149_0)
    (patch test_two149_3188195741))
    (patch test_two149_4679655390))

theorem cov_test_two174 : Covers (fun i j => scalarTest 9885057471 9906103287 3301886792 7 10682650755 26956642722 i j = true) 0 5000000000 :=
  (connect (connect (patch test_two174_0)
    (patch test_two174_3595605066))
    (patch test_two174_4898925757))

theorem cov_test_two214 : Covers (fun i j => scalarTest 9906542056 9925650558 3301886792 7 10710982168 26922193809 i j = true) 0 5000000000 :=
  (connect (patch test_two214_0)
    (patch test_two214_4137854573))

theorem cov_test_two270 : Covers (fun i j => scalarTest 9925925925 9941860466 3301886792 7 10742898096 26904152373 i j = true) 0 5000000000 :=
  (connect (patch test_two270_0)
    (patch test_two270_4520175107))

theorem cov_test_two345 : Covers (fun i j => scalarTest 9942028985 9955456571 3301886792 7 10776657597 26911890952 i j = true) 0 5000000000 :=
  (connect (patch test_two345_0)
    (patch test_two345_4626539440))

theorem cov_test_two450 : Covers (fun i j => scalarTest 9955555555 9965457686 3301886792 7 10813371412 26940598906 i j = true) 0 5000000000 :=
  (connect (patch test_two450_0)
    (patch test_two450_4663095016))

theorem cov_test_two580 : Covers (fun i j => scalarTest 9965517241 9973297731 3301886792 7 10848554580 27001312858 i j = true) 0 5000000000 :=
  (connect (patch test_two580_0)
    (patch test_two580_4330690601))

theorem cov_test_two750 : Covers (fun i j => scalarTest 9973333333 10000000000 3301886792 7 10884307032 26823229861 i j = true) 0 5000000000 :=
  (patch test_two750_0)

theorem cov_test_ve101 : Covers (fun i j => ∃ k t, vecTest 10000000000 10000000000 101 3645833333 6 13190439989 24123079559 i j k t = true) 0 2500000000 :=
  (connect (vpatch test_ve101_0)
    (vpatch test_ve101_1452111574))

theorem cov_test_ve142 : Covers (fun i j => ∃ k t, vecTest 10000000000 10000000000 142 3645833333 6 13462859103 24227964745 i j k t = true) 0 2500000000 :=
  (vpatch test_ve142_0)

theorem cov_test_ve240 : Covers (fun i j => ∃ k t, vecTest 10000000000 10000000000 240 3125000000 6 13893532281 28148429586 i j k t = true) 0 2500000000 :=
  (vpatch test_ve240_0)

theorem cov_test_ve435 : Covers (fun i j => ∃ k t, vecTest 10000000000 10000000000 435 3125000000 6 14398238242 28867227390 i j k t = true) 0 2500000000 :=
  (vpatch test_ve435_0)

theorem cov_test_vm0 : Covers (fun i j => ∃ k t, vecTest 9800000000 10000000000 3920 3365384615 6 16448397752 27610800712 i j k t = true) 0 2500000000 :=
  (vpatch test_vm0_0)

theorem cov_test_vm1 : Covers (fun i j => ∃ k t, vecTest 9600000000 9800000000 3840 3365384615 6 16448397752 28163521801 i j k t = true) 0 2500000000 :=
  (vpatch test_vm1_0)

theorem cov_test_vo101 : Covers (fun i j => ∃ k t, vecTest 9801980198 9807692308 99 3854625551 6 13190439989 23281862284 i j k t = true) 0 2500000000 :=
  (connect (connect (connect (vpatch test_vo101_0)
    (vpatch test_vo101_510753648))
    (vpatch test_vo101_1021507296))
    (vpatch test_vo101_1693459620))

theorem cov_test_vo105 : Covers (fun i j => ∃ k t, vecTest 9809523809 9818181819 103 3854625551 6 13221214703 23273535928 i j k t = true) 0 2500000000 :=
  (connect (connect (vpatch test_vo105_0)
    (vpatch test_vo105_712600094))
    (vpatch test_vo105_1744468252))

theorem cov_test_vo111 : Covers (fun i j => ∃ k t, vecTest 9819819819 9834710744 109 3854625551 6 13265370330 23266658128 i j k t = true) 0 2500000000 :=
  (connect (vpatch test_vo111_0)
    (vpatch test_vo111_943888366))

theorem cov_test_vo122 : Covers (fun i j => ∃ k t, vecTest 9836065573 9859154930 120 3854625551 6 13340791288 23261667507 i j k t = true) 0 2500000000 :=
  (connect (vpatch test_vo122_0)
    (vpatch test_vo122_1617728784))

theorem cov_test_vo143 : Covers (fun i j => ∃ k t, vecTest 9860139860 9889502763 141 3854625551 6 13468528892 23266958200 i j k t = true) 0 2500000000 :=
  (vpatch test_vo143_0)

theorem cov_test_vo182 : Covers (fun i j => ∃ k t, vecTest 9890109890 9922779923 180 3854625551 6 13664831577 23320471033 i j k t = true) 0 2500000000 :=
  (vpatch test_vo182_0)

theorem cov_test_vo260 : Covers (fun i j => ∃ k t, vecTest 9923076923 9953917051 258 3854625551 6 13960417319 23520799528 i j k t = true) 0 2500000000 :=
  (vpatch test_vo260_0)

theorem cov_test_vo435 : Covers (fun i j => ∃ k t, vecTest 9954022988 10000000000 433 3125000000 6 14398238242 28996557645 i j k t = true) 0 2500000000 :=
  (vpatch test_vo435_0)


end PCMom
