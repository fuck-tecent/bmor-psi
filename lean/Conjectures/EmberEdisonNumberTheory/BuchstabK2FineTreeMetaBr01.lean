import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr01.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr01

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr01 :
  (let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(0,[]),(1,BuchstabSwitchingK2.FiniteSlabs.dl0),(2,BuchstabSwitchingK2.FiniteSlabs.dl2),(3,BuchstabSwitchingK2.FiniteSlabs.dl4),(3,BuchstabSwitchingK2.FiniteSlabs.dl8),
    (4,BuchstabSwitchingK2.FiniteSlabs.dl12),(4,BuchstabSwitchingK2.FiniteSlabs.dl20),(4,BuchstabSwitchingK2.FiniteSlabs.dl51),(4,BuchstabSwitchingK2.FiniteSlabs.dl6),(5,BuchstabSwitchingK2.FiniteSlabs.dl10),
    (5,BuchstabSwitchingK2.FiniteSlabs.dl16),(5,BuchstabSwitchingK2.FiniteSlabs.dl194),(5,BuchstabSwitchingK2.FiniteSlabs.dl24),(5,BuchstabSwitchingK2.FiniteSlabs.dl28),(5,BuchstabSwitchingK2.FiniteSlabs.dl599),
    (5,BuchstabSwitchingK2.FiniteSlabs.dl63),(5,BuchstabSwitchingK2.FiniteSlabs.dl73),(6,BuchstabSwitchingK2.FiniteSlabs.dl111),(6,BuchstabSwitchingK2.FiniteSlabs.dl14),(6,BuchstabSwitchingK2.FiniteSlabs.dl18),
    (6,BuchstabSwitchingK2.FiniteSlabs.dl216),(6,BuchstabSwitchingK2.FiniteSlabs.dl255),(6,BuchstabSwitchingK2.FiniteSlabs.dl26),(6,BuchstabSwitchingK2.FiniteSlabs.dl30),(6,BuchstabSwitchingK2.FiniteSlabs.dl39),
    (6,BuchstabSwitchingK2.FiniteSlabs.dl422),(6,BuchstabSwitchingK2.FiniteSlabs.dl654),(6,BuchstabSwitchingK2.FiniteSlabs.dl75),(6,BuchstabSwitchingK2.FiniteSlabs.dl755),(6,BuchstabSwitchingK2.FiniteSlabs.dl84),
    (6,BuchstabSwitchingK2.FiniteSlabs.dl841),(7,(BuchstabSwitchingK2.FiniteSlabs.d0 :: BuchstabSwitchingK2.FiniteSlabs.d1 :: BuchstabSwitchingK2.FiniteSlabs.dl31)),(7,BuchstabSwitchingK2.FiniteSlabs.dl103),(7,BuchstabSwitchingK2.FiniteSlabs.dl123),(7,BuchstabSwitchingK2.FiniteSlabs.dl138),
    (7,BuchstabSwitchingK2.FiniteSlabs.dl22),(7,BuchstabSwitchingK2.FiniteSlabs.dl243),(7,BuchstabSwitchingK2.FiniteSlabs.dl308),(7,BuchstabSwitchingK2.FiniteSlabs.dl341),(7,BuchstabSwitchingK2.FiniteSlabs.dl35),
    (7,BuchstabSwitchingK2.FiniteSlabs.dl45),(7,BuchstabSwitchingK2.FiniteSlabs.dl49),(7,BuchstabSwitchingK2.FiniteSlabs.dl496),(7,BuchstabSwitchingK2.FiniteSlabs.dl533),(7,BuchstabSwitchingK2.FiniteSlabs.dl721),
    (7,BuchstabSwitchingK2.FiniteSlabs.dl773),(7,BuchstabSwitchingK2.FiniteSlabs.dl86),(8,BuchstabSwitchingK2.FiniteSlabs.dl1046),(8,BuchstabSwitchingK2.FiniteSlabs.dl105),(8,BuchstabSwitchingK2.FiniteSlabs.dl125),
    (8,BuchstabSwitchingK2.FiniteSlabs.dl153),(8,BuchstabSwitchingK2.FiniteSlabs.dl166),(8,BuchstabSwitchingK2.FiniteSlabs.dl196),(8,BuchstabSwitchingK2.FiniteSlabs.dl292),(8,BuchstabSwitchingK2.FiniteSlabs.dl33),
    (8,BuchstabSwitchingK2.FiniteSlabs.dl37),(8,BuchstabSwitchingK2.FiniteSlabs.dl371),(8,BuchstabSwitchingK2.FiniteSlabs.dl402),(8,BuchstabSwitchingK2.FiniteSlabs.dl41),(8,BuchstabSwitchingK2.FiniteSlabs.dl459),
    (8,BuchstabSwitchingK2.FiniteSlabs.dl53),(8,BuchstabSwitchingK2.FiniteSlabs.dl580),(8,BuchstabSwitchingK2.FiniteSlabs.dl59),(8,BuchstabSwitchingK2.FiniteSlabs.dl634),(8,BuchstabSwitchingK2.FiniteSlabs.dl65),
    (8,BuchstabSwitchingK2.FiniteSlabs.dl696),(8,BuchstabSwitchingK2.FiniteSlabs.dl806),(8,BuchstabSwitchingK2.FiniteSlabs.dl900),(9,BuchstabSwitchingK2.FiniteSlabs.dl113),(9,BuchstabSwitchingK2.FiniteSlabs.dl1184),
    (9,BuchstabSwitchingK2.FiniteSlabs.dl130),(9,BuchstabSwitchingK2.FiniteSlabs.dl168),(9,BuchstabSwitchingK2.FiniteSlabs.dl179),(9,BuchstabSwitchingK2.FiniteSlabs.dl206),(9,BuchstabSwitchingK2.FiniteSlabs.dl245),
    (9,BuchstabSwitchingK2.FiniteSlabs.dl310),(9,BuchstabSwitchingK2.FiniteSlabs.dl388),(9,BuchstabSwitchingK2.FiniteSlabs.dl424),(9,BuchstabSwitchingK2.FiniteSlabs.dl43),(9,BuchstabSwitchingK2.FiniteSlabs.dl47),
    (9,BuchstabSwitchingK2.FiniteSlabs.dl476),(9,BuchstabSwitchingK2.FiniteSlabs.dl55),(9,BuchstabSwitchingK2.FiniteSlabs.dl555),(9,BuchstabSwitchingK2.FiniteSlabs.dl601),(9,BuchstabSwitchingK2.FiniteSlabs.dl61),
    (9,BuchstabSwitchingK2.FiniteSlabs.dl656),(9,BuchstabSwitchingK2.FiniteSlabs.dl67),(9,BuchstabSwitchingK2.FiniteSlabs.dl722),(9,BuchstabSwitchingK2.FiniteSlabs.dl807),(9,BuchstabSwitchingK2.FiniteSlabs.dl88),
    (9,BuchstabSwitchingK2.FiniteSlabs.dl927),(10,BuchstabSwitchingK2.FiniteSlabs.dl1008),(10,BuchstabSwitchingK2.FiniteSlabs.dl107),(10,BuchstabSwitchingK2.FiniteSlabs.dl1128),(10,BuchstabSwitchingK2.FiniteSlabs.dl132),
    (10,BuchstabSwitchingK2.FiniteSlabs.dl155),(10,BuchstabSwitchingK2.FiniteSlabs.dl186),(10,BuchstabSwitchingK2.FiniteSlabs.dl188),(10,BuchstabSwitchingK2.FiniteSlabs.dl208)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_0⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_1⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_2⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_3⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_4⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_5⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_6⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_7⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_8⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_9⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_10⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_11⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_12⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_13⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_14⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_15⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_16⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_17⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_18⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_19⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_20⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_21⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_22⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_23⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_24⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_25⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_26⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_27⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_28⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_29⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_30⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_31⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_32⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_33⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_34⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_35⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_36⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_37⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_38⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_39⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_40⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_41⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_42⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_43⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_44⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_45⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_46⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_47⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_48⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_49⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_50⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_51⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_52⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_53⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_54⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_55⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_56⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_57⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_58⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_59⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_60⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_61⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_62⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_63⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_64⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_65⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_66⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_67⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_68⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_69⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_70⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_71⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_72⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_73⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_74⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_75⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_76⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_77⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_78⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_79⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_80⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_81⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_82⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_83⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_84⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_85⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_86⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_87⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_88⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_89⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_90⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_91⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_92⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_93⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_94⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_95⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_96⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_97⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_98⟩, ?_⟩
  exact fun _ h => nomatch h
