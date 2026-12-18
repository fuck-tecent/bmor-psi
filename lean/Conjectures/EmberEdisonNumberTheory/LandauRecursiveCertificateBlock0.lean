import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell4
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell5
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell6
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell7
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells8Through11
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells20Through27
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells28Through35
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells36Through43
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells44Through51
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells52Through59
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells60Through67
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells68Through75
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells76Through83
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells84Through91
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells92Through99
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells100Through107
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells108Through115
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells116Through123
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells124Through131
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells132Through139
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells140Through147
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells148Through155
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells156Through163
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells164Through171
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells172Through179
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock0 :
    Landau.recursiveCertificateDataRange 1200 300 160 0 192 = ⟨154113574025565, 33521124690535, 17837077097522, 192⟩ := by
  have split := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.1 1200 300 160 0
  have h1 := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell0
  have h2 : Landau.recursiveCertificateDataRange 1200 300 160 0 2 =
      ⟨1418439502041, 2315919230, 97473399467, 2⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 1)
            (Landau.recursiveCertificateDataRange 1200 300 160 1 1) := split 1 1
      _ = _ := by rw [h1, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1] <;> rfl
  have h3 : Landau.recursiveCertificateDataRange 1200 300 160 0 3 =
      ⟨2129924101026, 6939354817, 146713824622, 3⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 2)
            (Landau.recursiveCertificateDataRange 1200 300 160 2 1) := split 2 1
      _ = _ := by rw [h2, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell2] <;> rfl
  have h4 : Landau.recursiveCertificateDataRange 1200 300 160 0 4 =
      ⟨2842913116588, 13867970213, 196292640422, 4⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 3)
            (Landau.recursiveCertificateDataRange 1200 300 160 3 1) := split 3 1
      _ = _ := by rw [h3, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell3] <;> rfl
  have h5 : Landau.recursiveCertificateDataRange 1200 300 160 0 5 =
      ⟨3557399115858, 23096252327, 246210127195, 5⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 4)
            (Landau.recursiveCertificateDataRange 1200 300 160 4 1) := split 4 1
      _ = _ := by rw [h4, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell4] <;> rfl
  have h6 : Landau.recursiveCertificateDataRange 1200 300 160 0 6 =
      ⟨4273378512677, 34619652220, 296469456605, 6⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 5)
            (Landau.recursiveCertificateDataRange 1200 300 160 5 1) := split 5 1
      _ = _ := by rw [h5, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell5] <;> rfl
  have h7 : Landau.recursiveCertificateDataRange 1200 300 160 0 7 =
      ⟨4990840942013, 48428925150, 347071726424, 7⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 6)
            (Landau.recursiveCertificateDataRange 1200 300 160 6 1) := split 6 1
      _ = _ := by rw [h6, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell6] <;> rfl
  have h8 : Landau.recursiveCertificateDataRange 1200 300 160 0 8 =
      ⟨5709777296760, 64515659511, 398018468110, 8⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 7)
            (Landau.recursiveCertificateDataRange 1200 300 160 7 1) := split 7 1
      _ = _ := by rw [h7, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell7] <;> rfl
  have h12 : Landau.recursiveCertificateDataRange 1200 300 160 0 12 =
      ⟨8600111113457, 151499039364, 605282332026, 12⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 8)
            (Landau.recursiveCertificateDataRange 1200 300 160 8 4) := split 8 4
      _ = _ := by rw [h8, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells8Through11] <;> rfl
  have h20 : Landau.recursiveCertificateDataRange 1200 300 160 0 20 =
      ⟨14449041051163, 432488910089, 1036842304990, 20⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 12)
            (Landau.recursiveCertificateDataRange 1200 300 160 12 8) := split 12 8
      _ = _ := by rw [h12, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19] <;> rfl
  have h28 : Landau.recursiveCertificateDataRange 1200 300 160 0 28 =
      ⟨20385422762441, 852876110282, 1491839702538, 28⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 20)
            (Landau.recursiveCertificateDataRange 1200 300 160 20 8) := split 20 8
      _ = _ := by rw [h20, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells20Through27] <;> rfl
  have h36 : Landau.recursiveCertificateDataRange 1200 300 160 0 36 =
      ⟨26404976517608, 1408700505167, 1971180752711, 36⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 28)
            (Landau.recursiveCertificateDataRange 1200 300 160 28 8) := split 28 8
      _ = _ := by rw [h28, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells28Through35] <;> rfl
  have h44 : Landau.recursiveCertificateDataRange 1200 300 160 0 44 =
      ⟨32503378082145, 2095968098441, 2475802717992, 44⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 36)
            (Landau.recursiveCertificateDataRange 1200 300 160 36 8) := split 36 8
      _ = _ := by rw [h36, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells36Through43] <;> rfl
  have h52 : Landau.recursiveCertificateDataRange 1200 300 160 0 52 =
      ⟨38676303174068, 2910685663134, 3006685496782, 52⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 44)
            (Landau.recursiveCertificateDataRange 1200 300 160 44 8) := split 44 8
      _ = _ := by rw [h44, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells44Through51] <;> rfl
  have h60 : Landau.recursiveCertificateDataRange 1200 300 160 0 60 =
      ⟨44919433873062, 3848867124121, 3564853509334, 60⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 52)
            (Landau.recursiveCertificateDataRange 1200 300 160 52 8) := split 52 8
      _ = _ := by rw [h52, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells52Through59] <;> rfl
  have h68 : Landau.recursiveCertificateDataRange 1200 300 160 0 68 =
      ⟨51228391595793, 4906477546474, 4151366633840, 68⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 60)
            (Landau.recursiveCertificateDataRange 1200 300 160 60 8) := split 60 8
      _ = _ := by rw [h60, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells60Through67] <;> rfl
  have h76 : Landau.recursiveCertificateDataRange 1200 300 160 0 76 =
      ⟨57598774766633, 6079454310445, 4767338746919, 76⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 68)
            (Landau.recursiveCertificateDataRange 1200 300 160 68 8) := split 68 8
      _ = _ := by rw [h68, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells68Through75] <;> rfl
  have h84 : Landau.recursiveCertificateDataRange 1200 300 160 0 84 =
      ⟨64026191744693, 7363759052023, 5413920854201, 84⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 76)
            (Landau.recursiveCertificateDataRange 1200 300 160 76 8) := split 76 8
      _ = _ := by rw [h76, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells76Through83] <;> rfl
  have h92 : Landau.recursiveCertificateDataRange 1200 300 160 0 92 =
      ⟨70506300725152, 8755402408834, 6092318494857, 92⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 84)
            (Landau.recursiveCertificateDataRange 1200 300 160 84 8) := split 84 8
      _ = _ := by rw [h84, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells84Through91] <;> rfl
  have h100 : Landau.recursiveCertificateDataRange 1200 300 160 0 100 =
      ⟨77034550786593, 10250195277763, 6803783892292, 100⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 92)
            (Landau.recursiveCertificateDataRange 1200 300 160 92 8) := split 92 8
      _ = _ := by rw [h92, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells92Through99] <;> rfl
  have h108 : Landau.recursiveCertificateDataRange 1200 300 160 0 108 =
      ⟨83606580402617, 11844145235282, 7549620523670, 108⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 100)
            (Landau.recursiveCertificateDataRange 1200 300 160 100 8) := split 100 8
      _ = _ := by rw [h100, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells100Through107] <;> rfl
  have h116 : Landau.recursiveCertificateDataRange 1200 300 160 0 116 =
      ⟨90217821860711, 13533048628503, 8331198048780, 116⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 108)
            (Landau.recursiveCertificateDataRange 1200 300 160 108 8) := split 108 8
      _ = _ := by rw [h108, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells108Through115] <;> rfl
  have h124 : Landau.recursiveCertificateDataRange 1200 300 160 0 124 =
      ⟨96863855992329, 15312862467347, 9149937882098, 124⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 116)
            (Landau.recursiveCertificateDataRange 1200 300 160 116 8) := split 116 8
      _ = _ := by rw [h116, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells116Through123] <;> rfl
  have h132 : Landau.recursiveCertificateDataRange 1200 300 160 0 132 =
      ⟨103540136470318, 17179422707357, 10007322077098, 132⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 124)
            (Landau.recursiveCertificateDataRange 1200 300 160 124 8) := split 124 8
      _ = _ := by rw [h124, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells124Through131] <;> rfl
  have h140 : Landau.recursiveCertificateDataRange 1200 300 160 0 140 =
      ⟨110242182411864, 19128636639891, 10904896557121, 140⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 132)
            (Landau.recursiveCertificateDataRange 1200 300 160 132 8) := split 132 8
      _ = _ := by rw [h132, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells132Through139] <;> rfl
  have h148 : Landau.recursiveCertificateDataRange 1200 300 160 0 148 =
      ⟨116965237318112, 21156141716818, 11844274401788, 148⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 140)
            (Landau.recursiveCertificateDataRange 1200 300 160 140 8) := split 140 8
      _ = _ := by rw [h140, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells140Through147] <;> rfl
  have h156 : Landau.recursiveCertificateDataRange 1200 300 160 0 156 =
      ⟨123704878586594, 23257914210059, 12827140034964, 156⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 148)
            (Landau.recursiveCertificateDataRange 1200 300 160 148 8) := split 148 8
      _ = _ := by rw [h148, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells148Through155] <;> rfl
  have h164 : Landau.recursiveCertificateDataRange 1200 300 160 0 164 =
      ⟨130456170423940, 25429429321533, 13855245535349, 164⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 156)
            (Landau.recursiveCertificateDataRange 1200 300 160 156 8) := split 156 8
      _ = _ := by rw [h156, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells156Through163] <;> rfl
  have h172 : Landau.recursiveCertificateDataRange 1200 300 160 0 172 =
      ⟨137215063129338, 27667045781538, 14930429013337, 172⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 164)
            (Landau.recursiveCertificateDataRange 1200 300 160 164 8) := split 164 8
      _ = _ := by rw [h164, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells164Through171] <;> rfl
  have h180 : Landau.recursiveCertificateDataRange 1200 300 160 0 180 =
      ⟨143976646023184, 29966287317560, 16054589954851, 180⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 172)
            (Landau.recursiveCertificateDataRange 1200 300 160 172 8) := split 172 8
      _ = _ := by rw [h172, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells172Through179] <;> rfl
  have h192 : Landau.recursiveCertificateDataRange 1200 300 160 0 192 =
      ⟨154113574025565, 33521124690535, 17837077097522, 192⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 0 180)
            (Landau.recursiveCertificateDataRange 1200 300 160 180 12) := split 180 12
      _ = _ := by rw [h180, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191] <;> rfl
  exact h192
