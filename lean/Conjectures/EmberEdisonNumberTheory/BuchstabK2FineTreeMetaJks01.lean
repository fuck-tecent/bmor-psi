import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks01.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaJks01

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks01 :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d2 := BuchstabSwitchingK2.FiniteSlabs.d2
let d3 := BuchstabSwitchingK2.FiniteSlabs.d3
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let d175 := BuchstabSwitchingK2.FiniteSlabs.d175
let d212 := BuchstabSwitchingK2.FiniteSlabs.d212
let d224 := BuchstabSwitchingK2.FiniteSlabs.d224
let d238 := BuchstabSwitchingK2.FiniteSlabs.d238
let d260 := BuchstabSwitchingK2.FiniteSlabs.d260
let d261 := BuchstabSwitchingK2.FiniteSlabs.d261
let d303 := BuchstabSwitchingK2.FiniteSlabs.d303
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.JksSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(1,0,d0),(2,0,d0),(2,1,d1),(3,0,d0),(3,1,d1),(3,2,d1),(3,2,d5),(4,0,d0),(4,1,d1),(4,2,d1),(4,2,d5),(4,3,d1),
      (4,3,d4),(4,3,d5),(5,0,d0),(5,1,d1),(5,2,d1),(5,2,d5),(5,3,d1),(5,3,d4),(5,3,d5),(5,4,d1),(5,4,d3),(5,4,d4),
      (5,4,d5),(5,4,d175),(6,0,d0),(6,1,d1),(6,2,d1),(6,2,d5),(6,3,d1),(6,3,d4),(6,3,d5),(6,4,d1),(6,4,d3),(6,4,d4),
      (6,4,d5),(6,4,d175),(6,5,d1),(6,5,d2),(6,5,d3),(6,5,d4),(6,5,d5),(6,5,d212),(6,5,d238),(7,0,d0),(7,1,d1),(7,2,d5),
      (7,3,d1),(7,3,d4),(7,3,d5),(7,4,d1),(7,4,d3),(7,4,d4),(7,4,d5),(7,4,d175),(7,5,d1),(7,5,d2),(7,5,d3),(7,5,d4),
      (7,5,d5),(7,6,d1),(7,6,d2),(7,6,d3),(7,6,d4),(7,6,d5),(7,6,d224),(8,0,d0),(8,1,d1),(8,2,d5),(8,3,d1),(8,3,d4),
      (8,3,d5),(8,4,d1),(8,4,d3),(8,4,d4),(8,4,d5),(8,4,d175),(8,5,d1),(8,5,d2),(8,5,d3),(8,5,d4),(8,5,d5),(8,6,d1),
      (8,6,d2),(8,6,d3),(8,6,d4),(8,6,d5),(8,6,d224),(8,7,d1),(8,7,d2),(8,7,d3),(8,7,d4),(8,7,d5),(8,7,d224),(9,0,d0),
      (9,1,d1),(9,2,d5),(9,3,d4),(9,3,d5),(9,4,d1),(9,4,d3),(9,4,d4),(9,4,d5),(9,5,d1),(9,5,d2),(9,5,d3),(9,5,d4),
      (9,5,d5),(9,6,d1),(9,6,d2),(9,6,d3),(9,6,d4),(9,6,d5),(9,6,d224),(9,7,d1),(9,7,d2),(9,7,d3),(9,7,d4),(9,7,d5),
      (9,7,d303),(9,8,d1),(9,8,d2),(9,8,d3),(9,8,d4),(9,8,d5),(10,0,d0),(10,1,d1),(10,2,d5),(10,3,d4),(10,3,d5),(10,4,d3),
      (10,4,d4),(10,4,d5),(10,5,d1),(10,5,d2),(10,5,d3),(10,5,d4),(10,5,d5),(10,6,d1),(10,6,d2),(10,6,d3),(10,6,d4),(10,6,d5),
      (10,6,d303),(10,7,d1),(10,7,d2),(10,7,d3),(10,7,d4),(10,7,d5),(10,8,d1),(10,8,d3),(10,8,d4),(10,8,d5),(10,8,d260),(10,9,d1),
      (10,9,d3),(10,9,d4),(10,9,d5),(10,9,d260),(11,0,d0),(11,1,d1),(11,2,d5),(11,3,d4),(11,3,d5),(11,4,d3),(11,4,d4),(11,4,d5),
      (11,5,d1),(11,5,d2),(11,5,d3),(11,5,d4),(11,5,d5),(11,6,d1),(11,6,d2),(11,6,d3),(11,6,d4),(11,6,d5),(11,6,d303),(11,7,d1),
      (11,7,d2),(11,7,d3),(11,7,d4),(11,7,d5),(11,8,d1),(11,8,d3),(11,8,d4),(11,8,d5),(11,8,d260),(11,9,d1),(11,9,d3),(11,9,d4),
      (11,9,d5),(11,9,d260),(11,10,d1),(11,10,d3),(11,10,d4),(11,10,d5),(11,10,d260),(12,0,d0),(12,1,d1),(12,2,d5),(12,3,d4),(12,3,d5),
      (12,4,d3),(12,4,d4),(12,4,d5),(12,5,d2),(12,5,d3),(12,5,d4),(12,5,d5),(12,6,d1),(12,6,d2),(12,6,d3),(12,6,d4),(12,6,d5),
      (12,7,d1),(12,7,d2),(12,7,d3),(12,7,d4),(12,7,d5),(12,8,d1),(12,8,d3),(12,8,d4),(12,8,d5),(12,8,d260),(12,9,d1),(12,9,d3),
      (12,9,d4),(12,9,d5),(12,9,d260),(12,10,d1),(12,10,d3),(12,10,d4),(12,10,d5),(12,10,d260),(12,11,d1),(12,11,d3),(12,11,d4),(12,11,d5),
      (13,0,d0),(13,1,d1),(13,2,d5),(13,3,d4),(13,3,d5),(13,4,d3),(13,4,d4),(13,4,d5),(13,5,d2),(13,5,d3),(13,5,d4),(13,5,d5),
      (13,6,d2),(13,6,d3),(13,6,d4),(13,6,d5),(13,7,d1),(13,7,d3),(13,7,d4),(13,7,d5),(13,7,d260),(13,8,d1),(13,8,d3),(13,8,d4),
      (13,8,d5),(13,8,d260),(13,9,d1),(13,9,d3),(13,9,d4),(13,9,d5),(13,9,d260),(13,10,d1),(13,10,d3),(13,10,d4),(13,10,d5),(13,11,d1),
      (13,11,d4),(13,11,d5),(13,11,d261),(13,12,d1),(13,12,d4),(13,12,d5),(13,12,d261),(14,0,d0),(14,1,d1),(14,2,d5),(14,3,d4),(14,3,d5),
      (14,4,d3),(14,4,d4),(14,4,d5),(14,5,d2),(14,5,d3),(14,5,d4),(14,5,d5),(14,6,d2),(14,6,d3),(14,6,d4),(14,6,d5),(14,7,d3),
      (14,7,d4),(14,7,d5),(14,7,d260),(14,8,d1),(14,8,d3),(14,8,d4),(14,8,d5),(14,8,d260),(14,9,d1),(14,9,d3),(14,9,d4),(14,9,d5),
      (14,10,d1),(14,10,d4),(14,10,d5),(14,10,d261),(14,11,d1),(14,11,d4),(14,11,d5),(14,11,d261),(14,12,d1),(14,12,d4),(14,12,d5),(14,12,d261),
      (14,13,d1),(14,13,d4),(14,13,d5),(14,13,d261),(15,0,d0),(15,1,d1),(15,2,d5),(15,3,d4),(15,3,d5),(15,4,d3),(15,4,d4),(15,4,d5),
      (15,5,d2),(15,5,d3),(15,5,d4),(15,5,d5),(15,6,d3),(15,6,d4),(15,6,d5),(15,6,d260),(15,7,d3),(15,7,d4),(15,7,d5),(15,7,d260),
      (15,8,d1),(15,8,d3),(15,8,d4),(15,8,d5),(15,9,d1),(15,9,d3),(15,9,d4),(15,9,d5),(15,10,d1),(15,10,d4),(15,10,d5),(15,10,d261),
      (15,11,d1),(15,11,d4),(15,11,d5),(15,11,d261),(15,12,d1),(15,12,d4),(15,12,d5),(15,12,d261),(15,13,d1),(15,13,d4),(15,13,d5),(15,14,d1),
      (15,14,d4),(15,14,d5),(16,0,d0),(16,1,d1),(16,2,d5),(16,3,d4),(16,3,d5),(16,4,d3),(16,4,d4),(16,4,d5),(16,5,d3),(16,5,d4),
      (16,5,d5),(16,5,d260),(16,6,d3),(16,6,d4),(16,6,d5),(16,6,d260),(16,7,d3),(16,7,d4),(16,7,d5),(16,7,d260),(16,8,d3),(16,8,d4),
      (16,8,d5),(16,9,d3),(16,9,d4),(16,9,d5),(16,10,d1),(16,10,d4),(16,10,d5)] : List (Nat × Nat × BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2.1 x.2.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_0⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_2⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_3⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_4⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_5⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_6⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_7⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_8⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_9⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_10⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_11⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_12⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_13⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_14⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_15⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_16⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_17⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_18⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_19⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_20⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_21⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_22⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_23⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_24⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_25⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_26⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_27⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_28⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_29⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_30⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_31⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_32⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_33⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_34⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_35⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_36⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_37⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_38⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_39⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_40⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_41⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_42⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_43⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_44⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_45⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_46⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_47⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_48⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_49⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_50⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_51⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_52⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_53⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_54⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_55⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_56⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_57⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_58⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_59⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_60⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_61⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_62⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_63⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_64⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_65⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_66⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_67⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_68⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_69⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_70⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_71⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_72⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_73⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_74⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_75⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_76⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_77⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_78⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_79⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_80⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_81⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_82⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_83⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_84⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_85⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_86⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_87⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_88⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_89⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_90⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_91⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_92⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_93⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_94⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_95⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_96⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_97⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_98⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_99⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_100⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_101⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_102⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_103⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_104⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_105⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_106⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_107⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_108⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_109⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_110⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_111⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_112⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_113⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_114⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_115⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_116⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_117⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_118⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_119⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_120⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_121⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_122⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_123⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_124⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_125⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_126⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_127⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_128⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_129⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_130⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_131⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_132⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_133⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_134⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_135⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_136⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_137⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_138⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_139⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_140⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_141⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_142⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_143⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_144⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_145⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_146⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_147⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_148⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_149⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_150⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_151⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_152⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_153⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_154⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_155⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_156⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_157⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_158⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_159⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_160⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_161⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_162⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_163⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_164⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_165⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_166⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_167⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_168⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_169⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_170⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_171⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_172⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_173⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_174⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_175⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_176⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_177⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_178⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_179⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_180⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_181⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_182⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_183⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_184⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_185⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_186⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_187⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_188⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_189⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_190⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_191⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_192⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_193⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_194⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_195⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_196⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_197⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_198⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_199⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_200⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_201⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_202⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_203⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_204⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_205⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_206⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_207⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_208⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_209⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_210⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_211⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_212⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_213⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_214⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_215⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_216⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_217⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_218⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_219⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_220⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_221⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_222⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_223⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_224⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_225⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_226⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_227⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_228⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_229⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_230⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_231⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_232⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_233⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_234⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_235⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_236⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_237⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_238⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_239⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_240⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_241⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_242⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_243⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_244⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_245⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_246⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_247⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_248⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_249⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_250⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_251⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_252⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_253⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_254⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_255⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_256⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_257⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_258⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_259⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_260⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_261⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_262⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_263⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_264⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_265⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_266⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_267⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_268⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_269⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_270⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_271⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_272⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_273⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_274⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_275⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_276⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_277⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_278⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_279⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_280⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_281⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_282⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_283⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_284⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_285⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_286⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_287⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_288⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_289⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_290⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_291⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_292⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_293⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_294⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_295⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_296⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_297⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_298⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_299⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_300⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_301⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_302⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_303⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_304⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_305⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_306⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_307⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_308⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_309⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_310⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_311⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_312⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_313⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_314⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_315⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_316⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_317⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_318⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_319⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_320⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_321⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_322⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_323⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_324⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_325⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_326⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_327⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_328⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_329⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_330⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_331⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_332⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_333⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_334⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_335⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_336⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_337⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_338⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_339⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_340⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_341⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_342⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_343⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_344⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_345⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_346⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_347⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_348⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_349⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_350⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_351⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_352⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_353⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_354⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_355⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_356⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_357⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_358⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_359⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_360⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_361⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_362⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_363⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_364⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_365⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_366⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_367⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_368⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_369⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_370⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_371⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_372⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_373⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_374⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_375⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_376⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_377⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_378⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_379⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_380⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_381⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_382⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_383⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_384⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_385⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_386⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_387⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_388⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_389⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_390⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_391⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_392⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_393⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_394⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_395⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_396⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_397⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_398⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_399⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_400⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_401⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_402⟩, ?_⟩
  exact fun _ h => nomatch h
