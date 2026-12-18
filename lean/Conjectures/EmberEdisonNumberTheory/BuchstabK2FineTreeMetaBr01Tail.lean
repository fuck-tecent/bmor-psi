import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr01.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr01

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr01Tail :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d2 := BuchstabSwitchingK2.FiniteSlabs.d2
let d3 := BuchstabSwitchingK2.FiniteSlabs.d3
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(10,BuchstabSwitchingK2.FiniteSlabs.dl235),(10,BuchstabSwitchingK2.FiniteSlabs.dl281),(10,BuchstabSwitchingK2.FiniteSlabs.dl294),(10,BuchstabSwitchingK2.FiniteSlabs.dl359),(10,BuchstabSwitchingK2.FiniteSlabs.dl440),
    (10,BuchstabSwitchingK2.FiniteSlabs.dl478),(10,BuchstabSwitchingK2.FiniteSlabs.dl535),(10,BuchstabSwitchingK2.FiniteSlabs.dl57),(10,BuchstabSwitchingK2.FiniteSlabs.dl636),(10,BuchstabSwitchingK2.FiniteSlabs.dl657),
    (10,BuchstabSwitchingK2.FiniteSlabs.dl678),(10,BuchstabSwitchingK2.FiniteSlabs.dl69),(10,BuchstabSwitchingK2.FiniteSlabs.dl724),(10,BuchstabSwitchingK2.FiniteSlabs.dl774),(10,BuchstabSwitchingK2.FiniteSlabs.dl82),
    (10,BuchstabSwitchingK2.FiniteSlabs.dl964),(10,BuchstabSwitchingK2.FiniteSlabs.dl99),(11,BuchstabSwitchingK2.FiniteSlabs.dl1010),(11,BuchstabSwitchingK2.FiniteSlabs.dl1048),(11,BuchstabSwitchingK2.FiniteSlabs.dl109),
    (11,BuchstabSwitchingK2.FiniteSlabs.dl115),(11,BuchstabSwitchingK2.FiniteSlabs.dl1220),(11,BuchstabSwitchingK2.FiniteSlabs.dl134),(11,BuchstabSwitchingK2.FiniteSlabs.dl1401),(11,BuchstabSwitchingK2.FiniteSlabs.dl147),
    (11,BuchstabSwitchingK2.FiniteSlabs.dl170),(11,BuchstabSwitchingK2.FiniteSlabs.dl198),(11,BuchstabSwitchingK2.FiniteSlabs.dl218),(11,BuchstabSwitchingK2.FiniteSlabs.dl257),(11,BuchstabSwitchingK2.FiniteSlabs.dl312),
    (11,BuchstabSwitchingK2.FiniteSlabs.dl324),(11,BuchstabSwitchingK2.FiniteSlabs.dl373),(11,BuchstabSwitchingK2.FiniteSlabs.dl390),(11,BuchstabSwitchingK2.FiniteSlabs.dl480),(11,BuchstabSwitchingK2.FiniteSlabs.dl514),
    (11,BuchstabSwitchingK2.FiniteSlabs.dl553),(11,BuchstabSwitchingK2.FiniteSlabs.dl582),(11,BuchstabSwitchingK2.FiniteSlabs.dl680),(11,BuchstabSwitchingK2.FiniteSlabs.dl697),(11,BuchstabSwitchingK2.FiniteSlabs.dl71),
    (11,BuchstabSwitchingK2.FiniteSlabs.dl726),(11,BuchstabSwitchingK2.FiniteSlabs.dl757),(11,BuchstabSwitchingK2.FiniteSlabs.dl78),(11,BuchstabSwitchingK2.FiniteSlabs.dl842),(11,BuchstabSwitchingK2.FiniteSlabs.dl897),
    (11,BuchstabSwitchingK2.FiniteSlabs.dl90),(12,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl98)),(12,(d0 :: d1 :: BuchstabSwitchingK2.FiniteSlabs.dl95)),(12,BuchstabSwitchingK2.FiniteSlabs.dl1049),(12,BuchstabSwitchingK2.FiniteSlabs.dl1096),
    (12,BuchstabSwitchingK2.FiniteSlabs.dl117),(12,BuchstabSwitchingK2.FiniteSlabs.dl1221),(12,BuchstabSwitchingK2.FiniteSlabs.dl140),(12,BuchstabSwitchingK2.FiniteSlabs.dl145),(12,BuchstabSwitchingK2.FiniteSlabs.dl157),
    (12,BuchstabSwitchingK2.FiniteSlabs.dl172),(12,BuchstabSwitchingK2.FiniteSlabs.dl210),(12,BuchstabSwitchingK2.FiniteSlabs.dl225),(12,BuchstabSwitchingK2.FiniteSlabs.dl270),(12,BuchstabSwitchingK2.FiniteSlabs.dl326),
    (12,BuchstabSwitchingK2.FiniteSlabs.dl343),(12,BuchstabSwitchingK2.FiniteSlabs.dl392),(12,BuchstabSwitchingK2.FiniteSlabs.dl403),(12,BuchstabSwitchingK2.FiniteSlabs.dl426),(12,BuchstabSwitchingK2.FiniteSlabs.dl498),
    (12,BuchstabSwitchingK2.FiniteSlabs.dl516),(12,BuchstabSwitchingK2.FiniteSlabs.dl603),(12,BuchstabSwitchingK2.FiniteSlabs.dl699),(12,BuchstabSwitchingK2.FiniteSlabs.dl727),(12,BuchstabSwitchingK2.FiniteSlabs.dl745),
    (12,BuchstabSwitchingK2.FiniteSlabs.dl758),(12,BuchstabSwitchingK2.FiniteSlabs.dl775),(12,BuchstabSwitchingK2.FiniteSlabs.dl80),(12,BuchstabSwitchingK2.FiniteSlabs.dl843),(12,BuchstabSwitchingK2.FiniteSlabs.dl873),
    (12,BuchstabSwitchingK2.FiniteSlabs.dl92),(13,(d0 :: d1 :: d5 :: d4 :: d3 :: d2 :: d2 :: d3 :: BuchstabSwitchingK2.FiniteSlabs.dl1178)),(13,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl108)),(13,BuchstabSwitchingK2.FiniteSlabs.dl101),(13,BuchstabSwitchingK2.FiniteSlabs.dl1129),
    (13,BuchstabSwitchingK2.FiniteSlabs.dl1179),(13,BuchstabSwitchingK2.FiniteSlabs.dl1185),(13,BuchstabSwitchingK2.FiniteSlabs.dl119),(13,BuchstabSwitchingK2.FiniteSlabs.dl1217),(13,BuchstabSwitchingK2.FiniteSlabs.dl128),
    (13,BuchstabSwitchingK2.FiniteSlabs.dl149),(13,BuchstabSwitchingK2.FiniteSlabs.dl160),(13,BuchstabSwitchingK2.FiniteSlabs.dl174),(13,BuchstabSwitchingK2.FiniteSlabs.dl181),(13,BuchstabSwitchingK2.FiniteSlabs.dl227),
    (13,BuchstabSwitchingK2.FiniteSlabs.dl247),(13,BuchstabSwitchingK2.FiniteSlabs.dl283),(13,BuchstabSwitchingK2.FiniteSlabs.dl345),(13,BuchstabSwitchingK2.FiniteSlabs.dl361),(13,BuchstabSwitchingK2.FiniteSlabs.dl405),
    (13,BuchstabSwitchingK2.FiniteSlabs.dl427),(13,BuchstabSwitchingK2.FiniteSlabs.dl441),(13,BuchstabSwitchingK2.FiniteSlabs.dl461)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_99⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_100⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_101⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_102⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_103⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_104⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_105⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_106⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_107⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_108⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_109⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_110⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_111⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_112⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_113⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_114⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_115⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_116⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_117⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_118⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_119⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_120⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_121⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_122⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_123⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_124⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_125⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_126⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_127⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_128⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_129⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_130⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_131⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_132⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_133⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_134⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_135⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_136⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_137⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_138⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_139⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_140⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_141⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_142⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_143⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_144⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_145⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_146⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_147⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_148⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_149⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_150⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_151⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_152⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_153⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_154⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_155⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_156⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_157⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_158⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_159⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_160⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_161⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_162⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_163⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_164⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_165⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_166⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_167⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_168⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_169⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_170⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_171⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_172⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_173⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_174⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_175⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_176⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_177⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_178⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_179⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_180⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_181⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_182⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_183⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_184⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_185⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_186⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_187⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_188⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_189⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_190⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_191⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_192⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_193⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_194⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_195⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_196⟩, ?_⟩
  exact fun _ h => nomatch h
