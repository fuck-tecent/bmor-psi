import Conjectures.FiveFlow.EightCycleFarkasCertificate.Verify1
import Conjectures.FiveFlow.EightCycleFarkasCertificate.Verify2
import Conjectures.FiveFlow.EightCycleFarkasCertificate.Verify3
import Conjectures.FiveFlow.EightCycleFarkasCertificate.Verify4

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

lemma verify_all_partReps : ∀ bl ∈ partRepLists, blockSum bl = 0 := by
  intro bl hbl
  dsimp only [partRepLists] at hbl
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_0
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_1
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_2
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_3
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_4
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_5
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_6
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_7
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_8
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_9
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_10
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_11
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_12
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_13
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_14
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_15
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_16
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_17
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_18
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_19
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_20
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_21
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_22
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_23
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_24
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_25
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_26
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_27
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_28
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_29
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_30
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_31
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_32
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_33
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_34
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_35
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_36
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_37
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_38
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_39
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_40
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_41
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_42
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_43
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_44
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_45
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_46
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_47
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_48
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_49
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_50
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_51
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_52
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_53
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_54
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_55
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_56
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_57
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_58
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_59
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_60
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_61
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_62
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_63
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_64
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_65
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_66
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_67
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_68
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_69
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_70
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_71
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_72
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_73
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_74
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_75
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_76
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_77
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_78
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_79
  rcases List.mem_cons.mp hbl with rfl | hbl; · exact rep_80
  exact absurd hbl List.not_mem_nil

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux
