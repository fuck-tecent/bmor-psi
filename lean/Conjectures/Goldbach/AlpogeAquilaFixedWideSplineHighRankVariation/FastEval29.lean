import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.Span29
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.Spline29
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.PythagTail
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.GridData29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

section

open AquilaSpline AquilaSpline.KernelCert AquilaSpline.NodeCert

namespace WideSpline29

def knotSpan29 (i j : Jump29) : ℤ := signedPlace29 j - signedPlace29 i

def activeSpan29 : Finset ℤ := (spanPairs29.map Prod.fst).toFinset

def knotWeight29 (d : ℤ) : ℤ :=
  ∑ i : Jump29, ∑ j : Jump29, if knotSpan29 i j = d then jumpNum29 i * jumpNum29 j else 0

def lookupJump29 (p : ℤ) : ℤ :=
  if p = 0 then 0
  else
    let a := p.natAbs
    if h : a ≤ 60 ∧ 2 * (a / 2) = a then
      changeNum29 ⟨a / 2 - 1, by omega⟩
    else 0

def fastWeight29 (d : ℤ) : ℤ :=
  ∑ i : Jump29, jumpNum29 i * lookupJump29 (signedPlace29 i + d)

private theorem signedPlace29_inj : Function.Injective signedPlace29 := by
  rintro ⟨k1, b1⟩ ⟨k2, b2⟩ h
  simp only [signedPlace29, placeNum29] at h
  cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h
  · have : k1.val = k2.val := by omega
    cases Fin.ext this; rfl
  · omega
  · omega
  · have : k1.val = k2.val := by omega
    cases Fin.ext this; rfl

private theorem lookupJump29_signedPlace (j : Jump29) : lookupJump29 (signedPlace29 j) = jumpNum29 j := by
  rcases j with ⟨k, b⟩
  unfold lookupJump29 signedPlace29 placeNum29 jumpNum29
  have hk : k.val < 30 := k.isLt
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have hne : -((2 : ℤ) * ((k.val : ℤ) + 1)) ≠ 0 := by omega
    rw [ite_eq_right hne]
    have hc : (-((2 : ℤ) * ((k.val : ℤ) + 1))).natAbs ≤ 60 ∧
        2 * ((-((2 : ℤ) * ((k.val : ℤ) + 1))).natAbs / 2) = (-((2 : ℤ) * ((k.val : ℤ) + 1))).natAbs := by omega
    rw [dite_eq_left hc]
    congr 1
    exact Fin.ext (by dsimp; omega)
  · simp only [ite_true]
    have hne : (2 : ℤ) * ((k.val : ℤ) + 1) ≠ 0 := by omega
    rw [ite_eq_right hne]
    have hc : ((2 : ℤ) * ((k.val : ℤ) + 1)).natAbs ≤ 60 ∧
        2 * (((2 : ℤ) * ((k.val : ℤ) + 1)).natAbs / 2) = ((2 : ℤ) * ((k.val : ℤ) + 1)).natAbs := by omega
    rw [dite_eq_left hc]
    congr 1
    exact Fin.ext (by dsimp; omega)

private theorem lookupJump29_sum (p : ℤ) :
    (∑ j : Jump29, if signedPlace29 j = p then jumpNum29 j else 0) = lookupJump29 p := by
  by_cases h0 : p = 0
  · subst h0
    have hnone : ∀ j : Jump29, signedPlace29 j ≠ 0 := by
      rintro ⟨k, b⟩
      cases b <;> simp [signedPlace29, placeNum29] <;> omega
    simp [lookupJump29, hnone]
  · by_cases hc : p.natAbs ≤ 60 ∧ 2 * (p.natAbs / 2) = p.natAbs
    · have ha_pos : 0 < p.natAbs := Int.natAbs_pos.mpr h0
      have hk_lt : p.natAbs / 2 - 1 < 30 := by omega
      let j0 : Jump29 := (⟨p.natAbs / 2 - 1, hk_lt⟩, decide (0 < p))
      have hj0 : signedPlace29 j0 = p := by
        dsimp [j0, signedPlace29, placeNum29]
        by_cases hp : 0 < p
        · have hnat : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp.le
          simp only [hp, decide_true, ite_true]
          omega
        · have hnat : -(p.natAbs : ℤ) = p := by
            have := Int.ofNat_natAbs_of_nonpos (le_of_not_gt hp)
            omega
          simp only [hp, decide_false, Bool.false_eq_true, ite_false]
          omega
      have huniq : ∀ j : Jump29, signedPlace29 j = p ↔ j = j0 := fun j ↦
        ⟨fun h ↦ signedPlace29_inj (h.trans hj0.symm), fun h ↦ h ▸ hj0⟩
      simp_rw [huniq]
      rw [Finset.sum_ite_eq' Finset.univ j0]
      simp only [Finset.mem_univ, ite_true]
      rw [← hj0, lookupJump29_signedPlace]
    · have hnone : ∀ j : Jump29, signedPlace29 j ≠ p := by
        rintro ⟨k, b⟩ h
        have hk : k.val < 30 := k.isLt
        cases b <;> simp [signedPlace29, placeNum29] at h <;> omega
      have hl : lookupJump29 p = 0 := by
        unfold lookupJump29
        rw [ite_eq_right h0, dite_eq_right hc]
      simp [hnone, hl]

private theorem knotWeight29_eq_fast (d : ℤ) : knotWeight29 d = fastWeight29 d := by
  unfold knotWeight29 fastWeight29 knotSpan29
  apply Finset.sum_congr rfl
  intro i _
  have heq : (∑ j : Jump29, if signedPlace29 j - signedPlace29 i = d then jumpNum29 i * jumpNum29 j else 0) =
      jumpNum29 i * ∑ j : Jump29, if signedPlace29 j = signedPlace29 i + d then jumpNum29 j else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : signedPlace29 j - signedPlace29 i = d
    · have h' : signedPlace29 j = signedPlace29 i + d := by omega
      simp only [ite_eq_left h, ite_eq_left h']
    · have h' : signedPlace29 j ≠ signedPlace29 i + d := by omega
      simp only [ite_eq_right h, ite_eq_right h', mul_zero]
  rw [heq, lookupJump29_sum]

set_option maxRecDepth 16384 in
private theorem pair_spans29_nodup : (spanPairs29.map Prod.fst).Nodup := by decide +kernel

private theorem pair_spans29_keys :
    spanPairs29.map Prod.fst = (List.range 121).map (fun n : ℕ ↦ 2 * (n : ℤ) - 120) := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem pair_spans29_valid :
    spanPairs29.all (fun z ↦ z.2 == fastWeight29 z.1) = true := by decide +kernel

private theorem span29_contains (i j : Jump29) : knotSpan29 i j ∈ activeSpan29 := by
  unfold activeSpan29
  rw [List.mem_toFinset, pair_spans29_keys, List.mem_map]
  rcases i with ⟨ki, bi⟩
  rcases j with ⟨kj, bj⟩
  have hki : ki.val < 30 := ki.isLt
  have hkj : kj.val < 30 := kj.isLt
  have hbound : -120 ≤ knotSpan29 (ki, bi) (kj, bj) ∧ knotSpan29 (ki, bi) (kj, bj) ≤ 120 ∧
      ∃ m : ℤ, knotSpan29 (ki, bi) (kj, bj) = 2 * m := by
    unfold knotSpan29 signedPlace29 placeNum29
    cases bi <;> cases bj <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact ⟨by omega, by omega, ⟨(ki.val : ℤ) - (kj.val : ℤ), by ring⟩⟩
    · exact ⟨by omega, by omega, ⟨(kj.val : ℤ) + (ki.val : ℤ) + 2, by ring⟩⟩
    · exact ⟨by omega, by omega, ⟨-((kj.val : ℤ) + (ki.val : ℤ) + 2), by ring⟩⟩
    · exact ⟨by omega, by omega, ⟨(kj.val : ℤ) - (ki.val : ℤ), by ring⟩⟩
  rcases hbound with ⟨hlo, hhi, m, hm⟩
  exact ⟨(m + 60).toNat, List.mem_range.mpr (by omega : (m + 60).toNat < 121), by omega⟩

private theorem span_pair29_weight {z : ℤ × ℤ} (hz : z ∈ spanPairs29) :
    z.2 = knotWeight29 z.1 := by
  rw [knotWeight29_eq_fast]
  exact beq_iff_eq.mp (List.all_eq_true.mp pair_spans29_valid z hz)

private theorem sum_over_spans29 (f : ℤ → ℤ) (L : List (ℤ × ℤ)) (hN : (L.map Prod.fst).Nodup)
    (hW : ∀ z ∈ L, z.2 = knotWeight29 z.1) :
    (L.map (fun z ↦ z.2 * f z.1)).sum = ∑ k ∈ (L.map Prod.fst).toFinset, knotWeight29 k * f k := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hN
    have hin : a.1 ∉ (l.map Prod.fst).toFinset := by simpa using ha
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hin, hW a (by simp)]
    rw [ih hl (fun z hz ↦ hW z (List.mem_cons_of_mem _ hz))]

theorem spanSum29_pairs (f : ℤ → ℤ) :
    spanSum29 f = ∑ i : Jump29, ∑ j : Jump29, (jumpNum29 i * jumpNum29 j) * f (knotSpan29 i j) := by
  rw [spanSum29, sum_over_spans29 f spanPairs29 pair_spans29_nodup (fun _ h ↦ span_pair29_weight h)]
  symm
  exact group_pairs Finset.univ activeSpan29 knotSpan29 (fun i j ↦ jumpNum29 i * jumpNum29 j) f
    (fun i _ j _ ↦ span29_contains i j)

private def momentRow29 : ℕ → ℕ → ℤ
  | 0, 0 => -22803632
  | 0, 1 => -370365128
  | 0, 2 => 0
  | 0, 3 => 118616086624
  | 0, 4 => 0
  | 0, 5 => -330880451796608
  | 1, 0 => -28252524
  | 1, 1 => -381262912
  | 1, 2 => -21795568
  | 1, 3 => 118572495488
  | 1, 4 => -87182272
  | 1, 5 => -330880626161152
  | 2, 0 => -54729292
  | 2, 1 => -487169984
  | 2, 2 => -445423856
  | 2, 3 => 116877982336
  | 2, 4 => -6865234880
  | 2, 5 => -330907738371584
  | 3, 0 => -53260452
  | 3, 1 => -478356944
  | 3, 2 => -392545616
  | 3, 3 => 117195251776
  | 3, 4 => -4961618240
  | 3, 5 => -330896316671744
  | 4, 0 => -49936786
  | 4, 1 => -451767616
  | 4, 2 => -179830992
  | 4, 3 => 118896968768
  | 4, 4 => 8652117696
  | 4, 5 => -330787406784256
  | 5, 0 => -37850180
  | 5, 1 => -330901556
  | 5, 2 => 1028829608
  | 5, 3 => 130983574768
  | 5, 4 => 129518177696
  | 5, 5 => -329578746184256
  | 6, 0 => -22246214
  | 6, 1 => -143653964
  | 6, 2 => 3275800712
  | 6, 3 => 157947228016
  | 6, 4 => 453082016672
  | 6, 5 => -325695980116544
  | 7, 0 => -6994848
  | 7, 1 => 69865160
  | 7, 2 => 6265068448
  | 7, 3 => 199796976320
  | 7, 4 => 1038978492928
  | 7, 5 => -317493429448960
  | 8, 0 => 5367725
  | 8, 1 => 267666328
  | 8, 2 => 9429887136
  | 8, 3 => 250434075328
  | 8, 4 => 1849172077056
  | 8, 5 => -304530332102912
  | 9, 0 => 13557009
  | 9, 1 => 415073440
  | 9, 2 => 12083215152
  | 9, 3 => 298193979616
  | 9, 4 => 2708850354240
  | 9, 5 => -289056123113600
  | 10, 0 => 17457379
  | 10, 1 => 493080840
  | 10, 2 => 13643363152
  | 10, 3 => 329396939616
  | 10, 4 => 3332909554240
  | 10, 5 => -276574939113600
  | 11, 0 => 17788387
  | 11, 1 => 500363016
  | 11, 2 => 13803571024
  | 11, 3 => 332921512800
  | 11, 4 => 3410450164288
  | 11, 5 => -274869045692544
  | 12, 0 => 15650783
  | 12, 1 => 449060520
  | 12, 2 => 12572311120
  | 12, 3 => 303371275104
  | 12, 4 => 2701244459584
  | 12, 5 => -291889982605440
  | 13, 0 => 12184611
  | 13, 1 => 358940048
  | 13, 2 => 10229178848
  | 13, 3 => 242449836032
  | 13, 4 => 1117287043712
  | 13, 5 => -333072875418112
  | 14, 0 => 8277072
  | 14, 1 => 249528956
  | 14, 2 => 7165668272
  | 14, 3 => 156671539904
  | 14, 4 => -1284505247872
  | 14, 5 => -400323059582464
  | 15, 0 => 4564068
  | 15, 1 => 138138836
  | 15, 2 => 3823964672
  | 15, 3 => 56420431904
  | 15, 4 => -4292038487872
  | 15, 5 => -490549056782464
  | 16, 0 => 1350110
  | 16, 1 => 35292180
  | 16, 2 => 532871680
  | 16, 3 => -48894543840
  | 16, 4 => -7662117711680
  | 16, 5 => -598391591944320
  | 17, 0 => -1181154
  | 17, 1 => -50770796
  | 17, 2 => -2393269504
  | 17, 3 => -148383344096
  | 17, 4 => -11044736920384
  | 17, 5 => -713400645040256
  | 18, 0 => -2990031
  | 18, 1 => -115890368
  | 18, 2 => -4737574096
  | 18, 3 => -232778309408
  | 18, 4 => -14082955671616
  | 18, 5 => -822776520084608
  | 19, 0 => -4024113
  | 19, 1 => -155185484
  | 19, 2 => -6230788504
  | 19, 3 => -289520456912
  | 19, 4 => -16239157276768
  | 19, 5 => -904712181080384
  | 20, 0 => -4225768
  | 20, 1 => -163251684
  | 20, 2 => -6553436504
  | 20, 3 => -302426376912
  | 20, 4 => -16755394076768
  | 20, 5 => -925361653080384
  | 21, 0 => -3572538
  | 21, 1 => -135816024
  | 21, 2 => -5401138784
  | 21, 3 => -254029872672
  | 21, 4 => -14722740898688
  | 21, 5 => -839990219601024
  | 22, 0 => -2076334
  | 22, 1 => -69983048
  | 22, 2 => -2504487840
  | 22, 3 => -126577231136
  | 22, 4 => -9114824671104
  | 22, 5 => -593241905587328
  | 23, 0 => 63382
  | 23, 1 => 28443888
  | 23, 2 => 2023151216
  | 23, 3 => 81694165440
  | 23, 4 => 465659571392
  | 23, 5 => -152539630432512
  | 24, 0 => 2543571
  | 24, 1 => 147492960
  | 24, 2 => 7737506672
  | 24, 3 => 355983227328
  | 24, 4 => 13631534542016
  | 24, 5 => 479422368157440
  | 25, 0 => 4859795
  | 25, 1 => 263304160
  | 25, 2 => 13528066672
  | 25, 3 => 645511227328
  | 25, 4 => 28107934542016
  | 25, 5 => 1203242368157440
  | 26, 0 => 6441279
  | 26, 1 => 345541328
  | 26, 2 => 17804399408
  | 26, 3 => 867880529600
  | 26, 4 => 39671138260160
  | 26, 5 => 1804528961500928
  | 27, 0 => 5977969
  | 27, 1 => 320522588
  | 27, 2 => 16453387448
  | 27, 3 => 794925883760
  | 27, 4 => 35731587384800
  | 27, 5 => 1591793214231488
  | 28, 0 => 7253655
  | 28, 1 => 391961004
  | 28, 2 => 20453938744
  | 28, 3 => 1018956756336
  | 28, 4 => 48277316249056
  | 28, 5 => 2294354030629824
  | 29, 0 => 1808673
  | 29, 1 => 76152048
  | 29, 2 => 2137019296
  | 29, 3 => -43424571648
  | 29, 4 => -13340800774016
  | 29, 5 => -1279496756708352
  | 30, 0 => 2506353
  | 30, 1 => 118012848
  | 30, 2 => 4648667296
  | 30, 3 => 107274308352
  | 30, 4 => -4298867974016
  | 30, 5 => -736980788708352
  | 31, 0 => -2579277
  | 31, 1 => -197296212
  | 31, 2 => -14900494424
  | 31, 3 => -1104773718288
  | 31, 4 => -79445845625696
  | 31, 5 => -5396093403112512
  | 32, 0 => -2855379
  | 32, 1 => -214966740
  | 32, 2 => -16031408216
  | 32, 3 => -1177152200976
  | 32, 4 => -84078068517728
  | 32, 5 => -5692555668202560
  | 33, 0 => -3594239
  | 33, 1 => -263731500
  | 33, 2 => -19249882376
  | 33, 3 => -1389571495536
  | 33, 4 => -98097741958688
  | 33, 5 => -6617854115305920
  | 34, 0 => -3535437
  | 34, 1 => -259732964
  | 34, 2 => -18977981928
  | 34, 3 => -1371082265072
  | 34, 4 => -96840474287136
  | 34, 5 => -6532359913640384
  | 35, 0 => -2912945
  | 35, 1 => -216158524
  | 35, 2 => -15927771128
  | 35, 3 => -1157567509072
  | 35, 4 => -81894441367136
  | 35, 5 => -5486137609240384
  | 36, 0 => -2087839
  | 36, 1 => -156750892
  | 36, 2 => -11650421624
  | 36, 3 => -849598344784
  | 36, 4 => -59720661538400
  | 36, 5 => -3889625461571392
  | 37, 0 => -1307469
  | 37, 1 => -99003512
  | 37, 2 => -7377115504
  | 37, 3 => -533373691904
  | 37, 4 => -36320037225280
  | 37, 5 => -2157979262400512
  | 38, 0 => -693475
  | 38, 1 => -52339968
  | 38, 2 => -3830686160
  | 38, 3 => -263845061760
  | 38, 4 => -15835861334336
  | 38, 5 => -601181894688768
  | 39, 0 => -272691
  | 39, 1 => -19518816
  | 39, 2 => -1270636304
  | 39, 3 => -64161172992
  | 39, 4 => -260518010432
  | 39, 5 => 613694884575744
  | 40, 0 => -19666
  | 40, 1 => 723184
  | 40, 2 => 348723696
  | 40, 3 => 65387627008
  | 40, 4 => 10103385989568
  | 40, 5 => 1442807204575744
  | 41, 0 => 110158
  | 41, 1 => 11368752
  | 41, 2 => 1221660272
  | 41, 3 => 136968426240
  | 41, 4 => 15973011526592
  | 41, 5 => 1924116498611712
  | 42, 0 => 161082
  | 42, 1 => 15646368
  | 42, 2 => 1580980016
  | 42, 3 => 167151284736
  | 42, 4 => 18508371640256
  | 42, 5 => 2137086748159488
  | 43, 0 => 164286
  | 43, 1 => 15921912
  | 43, 2 => 1604676800
  | 43, 3 => 169189208160
  | 43, 4 => 18683633054720
  | 43, 5 => 2152159229803392
  | 44, 0 => 141783
  | 44, 1 => 13941648
  | 44, 2 => 1430413568
  | 44, 3 => 153854043744
  | 44, 4 => 17334138586112
  | 44, 5 => 2033403716565888
  | 45, 0 => 102357
  | 45, 1 => 10393308
  | 45, 2 => 1111062968
  | 45, 3 => 125112489744
  | 45, 4 => 14747398726112
  | 45, 5 => 1800597129165888
  | 46, 0 => 56129
  | 46, 1 => 6140332
  | 46, 2 => 719789176
  | 46, 3 => 89115300880
  | 46, 4 => 11435657350624
  | 46, 5 => 1495916922620992
  | 47, 0 => 5373
  | 47, 1 => 1369268
  | 47, 2 => 271309160
  | 47, 3 => 46958179376
  | 47, 4 => 7472887929248
  | 47, 5 => 1123416597011648
  | 48, 0 => -43290
  | 48, 1 => -3302380
  | 48, 2 => -177169048
  | 48, 3 => 3904271408
  | 48, 4 => 3339712764320
  | 48, 5 => 726631781178560
  | 49, 0 => -83758
  | 49, 1 => -7268244
  | 49, 2 => -565823720
  | 49, 3 => -34183886448
  | 49, 4 => -392926705568
  | 49, 5 => 360833113129536
  | 50, 0 => -109527
  | 50, 1 => -9845144
  | 50, 2 => -823513720
  | 50, 3 => -59952886448
  | 50, 4 => -2969826705568
  | 50, 5 => 103143113129536
  | 51, 0 => -111567
  | 51, 1 => -10053224
  | 51, 2 => -844737880
  | 51, 3 => -62117750768
  | 51, 4 => -3190642866208
  | 51, 5 => 80619864744256
  | 52, 0 => -86936
  | 52, 1 => -7491600
  | 52, 2 => -578328984
  | 52, 3 => -34411225584
  | 52, 4 => -309164247072
  | 52, 5 => 380293641134400
  | 53, 0 => -34198
  | 53, 1 => -1901372
  | 53, 2 => 14235184
  | 53, 3 => 28400576224
  | 53, 4 => 6348886744576
  | 53, 5 => 1086047046249088
  | 54, 0 => 35743
  | 54, 1 => 5652256
  | 54, 2 => 830027008
  | 54, 3 => 116506093216
  | 54, 4 => 15864282579712
  | 54, 5 => 2113709796443776
  | 55, 0 => 111341
  | 55, 1 => 13968036
  | 55, 2 => 1744762808
  | 55, 3 => 217127031216
  | 55, 4 => 26932585759712
  | 55, 5 => 3331223146243776
  | 56, 0 => 173455
  | 56, 1 => 20924804
  | 56, 2 => 2523920824
  | 56, 3 => 304392729008
  | 56, 4 => 36706343912416
  | 56, 5 => 4425884059346624
  | 57, 0 => 209413
  | 57, 1 => 25024016
  | 57, 2 => 2991230992
  | 57, 3 => 357666088160
  | 57, 4 => 42779506855744
  | 57, 5 => 5118224634886016
  | 58, 0 => 109005
  | 58, 1 => 13376688
  | 58, 2 => 1640140944
  | 58, 3 => 200939642592
  | 58, 4 => 24599239169856
  | 58, 5 => 3009313583323008
  | 59, 0 => 257049
  | 59, 1 => 30845880
  | 59, 2 => 3701505600
  | 59, 3 => 444180672000
  | 59, 4 => 53301680640000
  | 59, 5 => 6396201676800000
  | _, _ => 0

def moment29 (k p : ℕ) : ℤ := momentRow29 (k / 2) p

private def tailRow29 (k : ℤ) (n : ℕ) : ℤ :=
  ∑ i : Jump29, ∑ j : Jump29,
    if k < knotSpan29 i j then jumpNum29 i * jumpNum29 j * knotSpan29 i j ^ n else 0

private theorem tailRow29_eq_spanSum (k : ℤ) (n : ℕ) :
    tailRow29 k n = spanSum29 (fun d ↦ if k < d then d ^ n else 0) := by
  rw [spanSum29_pairs]
  unfold tailRow29
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : k < knotSpan29 i j <;> simp [h]

private theorem tailRow29_even_shift (m : ℕ) (n : ℕ) :
    tailRow29 (2 * (m : ℤ) + 1) n = tailRow29 (2 * (m : ℤ)) n := by
  unfold tailRow29
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hev : ∃ q : ℤ, knotSpan29 i j = 2 * q := by
    rcases i with ⟨ki, bi⟩
    rcases j with ⟨kj, bj⟩
    unfold knotSpan29 signedPlace29 placeNum29
    cases bi <;> cases bj <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact ⟨(ki.val : ℤ) - (kj.val : ℤ), by ring⟩
    · exact ⟨(kj.val : ℤ) + (ki.val : ℤ) + 2, by ring⟩
    · exact ⟨-((kj.val : ℤ) + (ki.val : ℤ) + 2), by ring⟩
    · exact ⟨(kj.val : ℤ) - (ki.val : ℤ), by ring⟩
  rcases hev with ⟨q, hq⟩
  rw [hq]
  have hiff : (2 * (m : ℤ) + 1 < 2 * q) ↔ (2 * (m : ℤ) < 2 * q) := by omega
  simp [hiff]

private theorem tailRow29_zero {k : ℤ} (hk : 120 ≤ k) (n : ℕ) : tailRow29 k n = 0 := by
  unfold tailRow29
  have hle : ∀ i j : Jump29, ¬ k < knotSpan29 i j := by
    rintro ⟨ki, bi⟩ ⟨kj, bj⟩
    have hki : ki.val < 30 := ki.isLt
    have hkj : kj.val < 30 := kj.isLt
    unfold knotSpan29 signedPlace29 placeNum29
    cases bi <;> cases bj <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  simp only [ite_eq_right (hle _ _), Finset.sum_const_zero]

private theorem gram29_five_row {k D t : ℤ} (hD : 0 < D) (hl : k * D ≤ 4 * t) (hr : 4 * t < (k + 1) * D) :
    gramNumerator29 5 D t = Fit.evalFive D (4 * t) (tailRow29 k) := by
  unfold gramNumerator29 Fit.evalFive tailRow29
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change jumpNum29 i * jumpNum29 j * max (knotSpan29 i j * D - 4 * t) 0 ^ 5 = _
  rw [Fit.threshold_hinge hD hl hr]
  by_cases h : k < knotSpan29 i j <;> simp [h] <;> ring

private theorem gram29_one_row {k D t : ℤ} (hD : 0 < D) (hl : k * D ≤ 4 * t) (hr : 4 * t < (k + 1) * D) :
    gramNumerator29 1 D t = Fit.evalOne D (4 * t) (tailRow29 k) := by
  unfold gramNumerator29 Fit.evalOne tailRow29
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change jumpNum29 i * jumpNum29 j * max (knotSpan29 i j * D - 4 * t) 0 ^ 1 = _
  rw [Fit.threshold_hinge hD hl hr]
  by_cases h : k < knotSpan29 i j <;> simp [h] <;> ring

private def momentRowCheck29 (m : ℕ) : Bool :=
  (List.range 6).all (fun p ↦ momentRow29 m p == spanSum29 (fun d ↦ if (2 * (m : ℤ)) < d then d ^ p else 0))

set_option maxRecDepth 32768 in
private theorem momentRow29_valid0 : (List.range 30).all (fun m ↦ momentRowCheck29 m) = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem momentRow29_valid1 : (List.range 30).all (fun m ↦ momentRowCheck29 (30 + m)) = true := by decide +kernel

private theorem moment29_correct {k p : ℕ} (hk : k < 120) (hp : p < 6) :
    moment29 k p = tailRow29 (k : ℤ) p := by
  have hm : k / 2 < 60 := by omega
  have hchk : momentRowCheck29 (k / 2) = true := by
    by_cases h30 : k / 2 < 30
    · exact List.all_eq_true.mp momentRow29_valid0 _ (List.mem_range.mpr h30)
    · have hsub : k / 2 - 30 < 30 := by omega
      have h := List.all_eq_true.mp momentRow29_valid1 _ (List.mem_range.mpr hsub)
      rwa [show 30 + (k / 2 - 30) = k / 2 by omega] at h
  have hp' := beq_iff_eq.mp (List.all_eq_true.mp hchk p (List.mem_range.mpr hp))
  unfold moment29
  rw [hp', ← tailRow29_eq_spanSum]
  by_cases he : 2 * (k / 2) = k
  · have hk' : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) := by exact_mod_cast he.symm
    rw [hk']
  · have hk' : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + 1 := by
      have : k = 2 * (k / 2) + 1 := by omega
      exact_mod_cast this
    rw [hk', tailRow29_even_shift]

def fastBare29 (q : ℕ) (t : ℤ) : ℤ :=
  if t < 0 then -spanSum29 (fun d ↦ max (d * 4194304 - 4 * t) 0 ^ q)
  else
    let k := (4 * t / 4194304).toNat
    if 120 ≤ k then 0
    else if q = 1 then -Fit.evalOne 4194304 (4 * t) (moment29 k)
    else -Fit.evalFive 4194304 (4 * t) (moment29 k)

def fastSpec29 (q : ℕ) (l t : ℤ) : ℤ :=
  -spanSum29 (fun d ↦ fastTerm q (d * 4194304 - 4 * t) (4 * (l / 16)))

theorem fastBare29_correct {q : ℕ} (hq : q = 1 ∨ q = 5) (t : ℤ) :
    fastBare29 q t = -gramNumerator29 q 4194304 t := by
  unfold fastBare29
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    unfold gramNumerator29
    rw [spanSum29_pairs]
    rfl
  · rw [ite_eq_right ht]
    let k := (4 * t / 4194304).toNat
    have hk0 : (k : ℤ) = 4 * t / 4194304 := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by decide))
    have hl : (k : ℤ) * 4194304 ≤ 4 * t := (Int.le_ediv_iff_mul_le (by decide)).mp hk0.le
    have hr : 4 * t < ((k : ℤ) + 1) * 4194304 := by
      by_contra hh
      have hg := (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 4194304)).mpr (le_of_not_gt hh)
      omega
    change (if 120 ≤ k then 0 else if q = 1 then _ else _) = _
    by_cases hk : 120 ≤ k
    · rw [ite_eq_left hk]
      have hK : (120 : ℤ) ≤ k := by exact_mod_cast hk
      rcases hq with rfl | rfl
      · rw [gram29_one_row (by decide) hl hr]
        simp [Fit.evalOne, tailRow29_zero hK]
      · rw [gram29_five_row (by decide) hl hr]
        simp [Fit.evalFive, tailRow29_zero hK]
    · rw [ite_eq_right hk]
      have hrow (j : ℕ) (hj : j < 6) := moment29_correct (by omega : k < 120) hj
      rcases hq with rfl | rfl
      · rw [gram29_one_row (by decide) hl hr]
        change -Fit.evalOne 4194304 (4 * t) (moment29 k) = _
        simp only [Fit.evalOne, hrow _ (by decide : 1 < 6), hrow _ (by decide : 0 < 6)]
      · rw [gram29_five_row (by decide) hl hr]
        change -Fit.evalFive 4194304 (4 * t) (moment29 k) = _
        simp only [Fit.evalFive, hrow _ (by decide : 0 < 6), hrow _ (by decide : 1 < 6),
          hrow _ (by decide : 2 < 6), hrow _ (by decide : 3 < 6), hrow _ (by decide : 4 < 6),
          hrow _ (by decide : 5 < 6)]

theorem fastSpec29_correct {q : ℕ} (hq : q = 1 ∨ q = 5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) (t : ℤ) :
    fastSpec29 q l t = ∑ k ∈ offsets, diagonal k * (-gramNumerator29 q 4194304 (t + k * (l / 16))) := by
  have hdiv := Int.ediv_mul_cancel h16
  have hy : 0 < 4 * (l / 16) := by omega
  unfold fastSpec29
  rw [spanSum29_pairs]
  simp_rw [fastTerm_correct (fun _ h ↦ corrTable_eq h) hq _ hy, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  rw [three_sum]
  unfold gramNumerator29
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show knotSpan29 i j * 4194304 - 4 * t - 4 * (l / 16) * k =
    (signedPlace29 j - signedPlace29 i) * 4194304 - 4 * (t + k * (l / 16)) by unfold knotSpan29; ring]
  ring

def gramDen29 (q : ℕ) : ℤ := (if q = 5 then 120 else 1) * 10000 ^ 2 * (4 * latticeP) ^ q

def rawNormDen29 (q : ℕ) (spec : Bool) : ℤ :=
  gramDen29 q * (if spec then 34359738368 ^ 2 else 1)

theorem rawNormDen29_pos (q : ℕ) (spec : Bool) : 0 < rawNormDen29 q spec := by
  have hden : 0 < gramDen29 q := by
    unfold gramDen29 latticeP
    have h : 0 < (if q = 5 then 120 else (1 : ℤ)) := by split <;> decide
    positivity
  cases spec <;> simp only [rawNormDen29, Bool.false_eq_true, ite_false, ite_true, mul_one]
  · exact hden
  · exact mul_pos hden (by decide)

def rawNormNum29 (q : ℕ) (l s v : ℤ) (mode : ℕ) (spec : Bool) : ℤ :=
  differenceNumerator (if spec then fastSpec29 q l else fastBare29 q) s v mode

def curvatureBoundTick29 : ℕ := ceilDiv (962244 * NodeCert.normUnit) 1000000

def curvatureTick29 (l : ℤ) (proj : ℕ) : ℕ :=
  proj + ceilDiv (26834 * curvatureBoundTick29) 1000000 +
    ceilDiv (21856 * sqrtUp l.toNat (32 * posUnit)) 10000

def sizeTick29With (l s v : ℤ) (mode raw curv proj cap dh : ℕ) : ℕ :=
  if (mode = 1 ∨ mode = 2) ∧ v = 0 then 0
  else
    let t := smoothTick29 l raw curv proj
    let u := if mode = 2 then min t (doubleCap s v cap) else t
    let e := if mode = 2 then min raw (doubleCap s v curvatureBoundTick29) else raw
    gaugeTick u e dh

def sizeTick29 (l h s v : ℤ) (mode raw curv proj cap : ℕ) : ℕ :=
  sizeTick29With l s v mode raw curv proj cap (deltaTick h)

def shortTickCalc29 (l h : ℤ) (proj : ℕ) : ℕ :=
  displayTick (gaugeTick (curvatureTick29 l proj) curvatureBoundTick29 (deltaTick h))

def sampleTick29 (q : ℕ) (l s v : ℤ) (m : ℕ) (b : Bool) : ℕ :=
  rootTick (rawNormNum29 q l s v m b) (rawNormDen29 q b)

def capTick29 (l : ℤ) : ℕ := curvatureTick29 l (sampleTick29 1 l 0 0 3 true)

def fieldTick29 (l h s v : ℤ) (m : ℕ) : ℕ :=
  sizeTick29 l h s v m (sampleTick29 5 l s v m false) (sampleTick29 1 l s v m false)
    (sampleTick29 5 l s v m true) (capTick29 l)

def wide29 : ℤ := 14680064

def calcNone29 : ℕ := displayTick (fieldTick29 wide29 wide29 wide29 0 0)

def calcOne29 : ℕ := hatTick (fun j ↦ fieldTick29 wide29 wide29 wide29 (sampleV wide29 j) 1)

def calcShort29 (k : ℕ) : ℕ :=
  shortTickCalc29 (gridInt k) (gridInt (k + 1)) (sampleTick29 1 (gridInt k) 0 0 3 true)

def sideTick29 (l h s : ℤ) : ℕ :=
  hatTick (fun j ↦ fieldTick29 l h s (sampleV s j) 2)

def calcLeft29 (k : ℕ) : ℕ := sideTick29 (gridInt k) (gridInt (k + 1)) (gridInt k)

def calcRight29 (k : ℕ) : ℕ := sideTick29 (gridInt k) (gridInt (k + 1)) (gridInt (k + 1))

def coeffAt29 (p a : ℕ) (v y : ℤ) : ℤ :=
  spanSum29 (fun d ↦ d ^ a * cumMoment (cutCount (d * 4194304 - v) y) p)

def laneColumn29 (W : ℕ → ℤ → ℕ → ℤ) (n p a : ℕ) (v y e : ℤ) : ℤ :=
  spanSum29 (fun d ↦ d ^ a * stepWindowWith W p (d * 4194304 - v) y e n)

theorem span29_pack_swap (a n : ℕ) (F : ℤ → ℕ → ℤ) :
    spanSum29 (fun d ↦ d ^ a * Packed.pack laneBase n (F d)) =
      Packed.pack laneBase n (fun r ↦ spanSum29 (fun d ↦ d ^ a * F d r)) := by
  rw [pack_span29]
  congr 1
  funext d
  rw [Packed.pack_mul]

theorem laneColumn29_digit (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    {n p a r : ℕ} (hn : n ≤ 33) (hp : p < 6) (ha : a ≤ 5) (hr : r < n)
    (v : ℤ) {y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32 * e ≤ y) :
    Packed.centeredDigit laneBase (laneColumn29 W n p a v y e) r = coeffAt29 p a (v + (y + e) * r) y := by
  unfold laneColumn29
  simp_rw [stepWindow_correct W hW hp hn _ hy he hE]
  rw [span29_pack_swap, Packed.centeredDigit_pack (by decide : 1 < laneBase) hr]
  · unfold coeffAt29
    congr 1
    funext d
    rw [show d * 4194304 - v - (y + e) * r = d * 4194304 - (v + (y + e) * r) by ring]
  · intro i _
    exact span29_column_bound ha (fun _ ↦ cumMoment_bound _ hp)

theorem fiveField29_column (l t : ℤ) (hy : 0 < 4 * (l / 16)) :
    fiveField (4 * t) (4 * (l / 16)) (fun p a ↦ coeffAt29 p a (4 * t) (4 * (l / 16))) =
      fastSpec29 5 l t := by
  unfold fastSpec29 fiveField Fit.evalFive coeffAt29
  simp_rw [spanSum29_pairs, fastTerm_five _ hy]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [momentPoly, OfNat.ofNat_ne_one, ite_false, Fit.evalFive]
  norm_num
  ring

def rowOfCols29 (W : ℕ → ℤ → ℕ → ℤ) (n p : ℕ) (v y e : ℤ) : SixCols :=
  foldColumns (fun d ↦ stepWindowWith W p (d * 4194304 - v) y e n) spanPairs29 sixZero

theorem rowOfCols29_component (W : ℕ → ℤ → ℕ → ℤ) (n p : ℕ) (v y e : ℤ) {a : ℕ} (ha : a < 6) :
    (rowOfCols29 W n p v y e).component a = laneColumn29 W n p a v y e := by
  rw [rowOfCols29, foldColumns_component _ _ _ ha, sixZero_component ha, zero_add]
  rfl

def withColumns29 {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ)
    (F : (ℕ → ℕ → ℤ) → α) : α :=
  let R := fun p ↦ rowOfCols29 W n p v y e
  forceSix (R 0) (fun a ↦ forceSix (R 1) (fun b ↦ forceSix (R 2) (fun c ↦
  forceSix (R 3) (fun d ↦ forceSix (R 4) (fun e' ↦ forceSix (R 5) (fun f ↦
  F (fun p ↦ (selectCols a b c d e' f p).component)))))))

def actualCols29 (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ) (p a : ℕ) : ℤ :=
  (rowOfCols29 W n (min p 5) v y e).component a

theorem withColumns29_eq {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ)
    (F : (ℕ → ℕ → ℤ) → α) : withColumns29 W n v y e F = F (actualCols29 W n v y e) := by
  simp only [withColumns29, forceSix_eq]
  apply congrArg F
  funext p a
  by_cases hp : p < 5
  · interval_cases p <;> rfl
  · have hy : min p 5 = 5 := min_eq_right (by omega)
    unfold actualCols29
    rw [hy]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 5 := ⟨p - 5, by omega⟩
    subst p
    rfl

theorem actualCols29_digit (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    {n p a r : ℕ} (hn : n ≤ 33) (hp : p < 6) (ha : a ≤ 5) (hr : r < n)
    (v : ℤ) {y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32 * e ≤ y) :
    Packed.centeredDigit laneBase (actualCols29 W n v y e p a) r =
      coeffAt29 p a (v + (y + e) * r) y := by
  rw [actualCols29, min_eq_left (by omega), rowOfCols29_component _ _ _ _ _ _ (by omega)]
  exact laneColumn29_digit W hW hn hp ha hr v hy he hE

def ofColumns29 (s y : ℤ) (E O : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  let A := if 2 * (j / 2) = j then E else O
  fiveField (4 * (s * j)) y (fun p a ↦ Packed.centeredDigit laneBase (A p a) (j / 2))

def withGramSide29 {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (l S : ℤ) (F : (ℕ → ℤ) → α) : α :=
  let s := S / 32
  let y := 4 * (l / 16)
  let e := 8 * s - y
  withColumns29 W 33 0 y e (fun E ↦ withColumns29 W 32 (4 * s) y e (fun O ↦
    listValues (ofColumns29 s y E O) (fun L ↦ F (fun j ↦ L[j]?.getD 0)) 65 []))

theorem ofColumns29_eval (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) (l s : ℤ)
    {y e : ℤ} (hy' : y = 4 * (l / 16)) (he' : e = 8 * s - y) (hy : 0 < y) (he : 0 ≤ e)
    (hE : 32 * e ≤ y) {j : ℕ} (hj : j < 65) :
    ofColumns29 s y (actualCols29 W 33 0 y e) (actualCols29 W 32 (4 * s) y e) j =
      fastSpec29 5 l (s * j) := by
  unfold ofColumns29
  rw [← fiveField29_column _ _ (hy' ▸ hy)]
  rw [← hy']
  apply fiveField_congr
  intro p a hpa
  have hp : p < 6 := by omega
  have ha : a ≤ 5 := by omega
  by_cases hb : 2 * (j / 2) = j
  · rw [ite_eq_left hb, actualCols29_digit W hW (by decide : 33 ≤ 33) hp ha (by omega) _ hy he hE]
    have hd : (j : ℤ) = 2 * (j / 2 : ℕ) := by exact_mod_cast (show j = 2 * (j / 2) by omega)
    rw [show 0 + (y + e) * (j / 2 : ℕ) = 4 * (s * (j : ℤ)) by rw [he', hd]; ring]
  · rw [ite_eq_right hb, actualCols29_digit W hW (by decide : 32 ≤ 33) hp ha (by omega) _ hy he hE]
    have hd : (j : ℤ) = 2 * (j / 2 : ℕ) + 1 := by exact_mod_cast (show j = 2 * (j / 2) + 1 by omega)
    rw [show 4 * s + (y + e) * (j / 2 : ℕ) = 4 * (s * (j : ℤ)) by rw [he', hd]; ring]

theorem withGramSide29_eq {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    (l S : ℤ) (hf : sideFits l S) (F : (ℕ → ℤ) → α) :
    withGramSide29 W l S F = F (fun j ↦ if j < 65 then fastSpec29 5 l ((S / 32) * j) else 0) := by
  obtain ⟨hy, he, hE⟩ := hf
  simp only [withGramSide29, withColumns29_eq, listValues_eq, List.append_nil]
  apply congrArg F
  funext j
  by_cases h : j < 65
  · rw [ite_eq_left h, List.getElem?_eq_getElem (by simpa using h), Option.getD_some,
      List.getElem_map, List.getElem_range]
    exact ofColumns29_eval W hW _ _ rfl rfl hy he hE h
  · rw [ite_eq_right h, List.getElem?_eq_none (by simpa using (le_of_not_gt h)), Option.getD_none]

def batchField29 (K : ℕ → ℤ) (l S : ℤ) (cap dh j : ℕ) : ℕ :=
  let v := sampleV S j
  sizeTick29With l S v 2 (sampleTick29 5 l S v 2 false) (sampleTick29 1 l S v 2 false)
    (rootTick (combGram K j) (rawNormDen29 5 true)) cap dh

def batchSide29 (W : ℕ → ℤ → ℕ → ℤ) (l h S : ℤ) : ℕ :=
  withGramSide29 W l S (fun K ↦ forceNat (capTick29 l) (fun cap ↦
    forceNat (deltaTick h) (fun dh ↦
      hatTick (fun j ↦ batchField29 K l S cap dh j))))

theorem batch29_comb {l S : ℤ} (hd : 32 ∣ S) {j : ℕ} (hj : j < 33) :
    combGram (fun i ↦ if i < 65 then fastSpec29 5 l (S / 32 * i) else 0) j =
      rawNormNum29 5 l S (sampleV S j) 2 true := by
  have h := Int.ediv_mul_cancel hd
  have hj0 : j ≤ 32 := by omega
  let K := fun i : ℕ ↦ if i < 65 then fastSpec29 5 l (S / 32 * i) else 0
  have hK (i : ℕ) (hi : i < 65) : K i = fastSpec29 5 l (S / 32 * i) := ite_eq_left hi
  change combGram K j = 4 * (fastSpec29 5 l 0 - fastSpec29 5 l (sampleV S j) - fastSpec29 5 l S) +
    2 * (fastSpec29 5 l (S - sampleV S j) + fastSpec29 5 l (S + sampleV S j))
  have hm : S / 32 * ((32 - j : ℕ) : ℤ) = S - sampleV S j := by
    rw [Nat.cast_sub hj0, sampleV_distribute hd, mul_sub]
    norm_num
    rw [h]
  have hp : S / 32 * ((32 + j : ℕ) : ℤ) = S + sampleV S j := by
    rw [Nat.cast_add, sampleV_distribute hd, mul_add]
    norm_num
    rw [h]
  rw [combGram, hK 0 (by decide), hK j (by omega), hK 32 (by decide), hK (32 - j) (by omega),
    hK (32 + j) (by omega), hm, hp, sampleV_distribute hd]
  simp only [Nat.cast_zero, mul_zero, Nat.cast_ofNat, h]

theorem batchSide29_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {l h S : ℤ}
    (hf : sideFits l S) (hd : 32 ∣ S) : batchSide29 W l h S = sideTick29 l h S := by
  rw [batchSide29, withGramSide29_eq W hW _ _ hf, forceNat_eq, forceNat_eq, sideTick29, hatTick, hatTick]
  apply congrArg (fun a ↦ ceilDiv a NodeCert.normUnit)
  apply Finset.sum_congr rfl
  intro j hj
  unfold batchField29 fieldTick29 sizeTick29
  have hg := batch29_comb (l := l) hd (Finset.mem_range.mp hj)
  rw [hg]
  rfl

theorem batchLeft29_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {k : ℕ} (hk : k < 440) :
    batchSide29 W (gridInt k) (gridInt (k + 1)) (gridInt k) = calcLeft29 k :=
  batchSide29_eq W hW (rowFits_all ⟨k, by omega⟩).1 (gridInt_dvd k)

theorem batchRight29_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {k : ℕ} (hk : k < 440) :
    batchSide29 W (gridInt k) (gridInt (k + 1)) (gridInt (k + 1)) = calcRight29 k :=
  batchSide29_eq W hW (rowFits_all ⟨k, by omega⟩).2 (gridInt_dvd (k + 1))

def sidePairTest29 (k : ℕ) : Bool :=
  decide (batchSide29 packedMomentWindow (gridInt k) (gridInt (k + 1)) (gridInt k) ≤ leftTick29 k) &&
    decide (batchSide29 packedMomentWindow (gridInt k) (gridInt (k + 1)) (gridInt (k + 1)) ≤ rightTick29 k)

theorem sidePair29_true {k : ℕ} (hk : k < 440) (hi : sidePairTest29 k = true) :
    calcLeft29 k ≤ leftTick29 k ∧ calcRight29 k ≤ rightTick29 k := by
  have ht := Bool.and_eq_true_iff.mp hi
  exact ⟨(batchLeft29_eq _ window_verified hk).symm.le.trans (of_decide_eq_true ht.1),
    (batchRight29_eq _ window_verified hk).symm.le.trans (of_decide_eq_true ht.2)⟩

end WideSpline29

end
