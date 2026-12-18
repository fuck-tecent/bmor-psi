import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr02.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr02

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr02 :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d2 := BuchstabSwitchingK2.FiniteSlabs.d2
let d3 := BuchstabSwitchingK2.FiniteSlabs.d3
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let d260 := BuchstabSwitchingK2.FiniteSlabs.d260
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(13,BuchstabSwitchingK2.FiniteSlabs.dl518),(13,BuchstabSwitchingK2.FiniteSlabs.dl557),(13,BuchstabSwitchingK2.FiniteSlabs.dl638),(13,BuchstabSwitchingK2.FiniteSlabs.dl729),(13,BuchstabSwitchingK2.FiniteSlabs.dl759),
    (13,BuchstabSwitchingK2.FiniteSlabs.dl808),(13,BuchstabSwitchingK2.FiniteSlabs.dl844),(13,BuchstabSwitchingK2.FiniteSlabs.dl968),(13,BuchstabSwitchingK2.FiniteSlabs.dl97),(14,(d0 :: d1 :: d5 :: d4 :: d3 :: d2 :: d2 :: d3 :: BuchstabSwitchingK2.FiniteSlabs.dl1258)),
    (14,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl126)),(14,BuchstabSwitchingK2.FiniteSlabs.dl1051),(14,BuchstabSwitchingK2.FiniteSlabs.dl1131),(14,BuchstabSwitchingK2.FiniteSlabs.dl121),(14,BuchstabSwitchingK2.FiniteSlabs.dl1222),
    (14,BuchstabSwitchingK2.FiniteSlabs.dl1259),(14,BuchstabSwitchingK2.FiniteSlabs.dl1295),(14,BuchstabSwitchingK2.FiniteSlabs.dl136),(14,BuchstabSwitchingK2.FiniteSlabs.dl142),(14,BuchstabSwitchingK2.FiniteSlabs.dl162),
    (14,BuchstabSwitchingK2.FiniteSlabs.dl175),(14,BuchstabSwitchingK2.FiniteSlabs.dl183),(14,BuchstabSwitchingK2.FiniteSlabs.dl200),(14,BuchstabSwitchingK2.FiniteSlabs.dl249),(14,BuchstabSwitchingK2.FiniteSlabs.dl272),
    (14,BuchstabSwitchingK2.FiniteSlabs.dl314),(14,BuchstabSwitchingK2.FiniteSlabs.dl357),(14,BuchstabSwitchingK2.FiniteSlabs.dl375),(14,BuchstabSwitchingK2.FiniteSlabs.dl394),(14,BuchstabSwitchingK2.FiniteSlabs.dl443),
    (14,BuchstabSwitchingK2.FiniteSlabs.dl462),(14,BuchstabSwitchingK2.FiniteSlabs.dl481),(14,BuchstabSwitchingK2.FiniteSlabs.dl500),(14,BuchstabSwitchingK2.FiniteSlabs.dl521),(14,BuchstabSwitchingK2.FiniteSlabs.dl559),
    (14,BuchstabSwitchingK2.FiniteSlabs.dl605),(14,BuchstabSwitchingK2.FiniteSlabs.dl701),(14,BuchstabSwitchingK2.FiniteSlabs.dl777),(14,BuchstabSwitchingK2.FiniteSlabs.dl809),(14,BuchstabSwitchingK2.FiniteSlabs.dl874),
    (14,BuchstabSwitchingK2.FiniteSlabs.dl970),(15,(d0 :: d1 :: d5 :: d4 :: d3 :: d2 :: d260 :: d3 :: BuchstabSwitchingK2.FiniteSlabs.dl1325)),(15,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl118)),(15,BuchstabSwitchingK2.FiniteSlabs.dl1053),(15,BuchstabSwitchingK2.FiniteSlabs.dl1133),
    (15,BuchstabSwitchingK2.FiniteSlabs.dl1326),(15,BuchstabSwitchingK2.FiniteSlabs.dl144),(15,BuchstabSwitchingK2.FiniteSlabs.dl151),(15,BuchstabSwitchingK2.FiniteSlabs.dl159),(15,BuchstabSwitchingK2.FiniteSlabs.dl177),
    (15,BuchstabSwitchingK2.FiniteSlabs.dl189),(15,BuchstabSwitchingK2.FiniteSlabs.dl202),(15,BuchstabSwitchingK2.FiniteSlabs.dl213),(15,BuchstabSwitchingK2.FiniteSlabs.dl219),(15,BuchstabSwitchingK2.FiniteSlabs.dl231),
    (15,BuchstabSwitchingK2.FiniteSlabs.dl274),(15,BuchstabSwitchingK2.FiniteSlabs.dl296),(15,BuchstabSwitchingK2.FiniteSlabs.dl347),(15,BuchstabSwitchingK2.FiniteSlabs.dl407),(15,BuchstabSwitchingK2.FiniteSlabs.dl429),
    (15,BuchstabSwitchingK2.FiniteSlabs.dl483),(15,BuchstabSwitchingK2.FiniteSlabs.dl501),(15,BuchstabSwitchingK2.FiniteSlabs.dl522),(15,BuchstabSwitchingK2.FiniteSlabs.dl537),(15,BuchstabSwitchingK2.FiniteSlabs.dl561),
    (15,BuchstabSwitchingK2.FiniteSlabs.dl607),(15,BuchstabSwitchingK2.FiniteSlabs.dl659),(15,BuchstabSwitchingK2.FiniteSlabs.dl715),(15,BuchstabSwitchingK2.FiniteSlabs.dl731),(15,BuchstabSwitchingK2.FiniteSlabs.dl811),
    (15,BuchstabSwitchingK2.FiniteSlabs.dl845),(15,BuchstabSwitchingK2.FiniteSlabs.dl875),(15,BuchstabSwitchingK2.FiniteSlabs.dl971),(16,(d0 :: d1 :: d5 :: d4 :: d3 :: d260 :: d260 :: d3 :: BuchstabSwitchingK2.FiniteSlabs.dl1134)),(16,BuchstabSwitchingK2.FiniteSlabs.dl1011),
    (16,BuchstabSwitchingK2.FiniteSlabs.dl1054),(16,BuchstabSwitchingK2.FiniteSlabs.dl1135),(16,BuchstabSwitchingK2.FiniteSlabs.dl1187),(16,BuchstabSwitchingK2.FiniteSlabs.dl164),(16,BuchstabSwitchingK2.FiniteSlabs.dl185),
    (16,BuchstabSwitchingK2.FiniteSlabs.dl190),(16,BuchstabSwitchingK2.FiniteSlabs.dl204),(16,BuchstabSwitchingK2.FiniteSlabs.dl220),(16,BuchstabSwitchingK2.FiniteSlabs.dl236),(16,BuchstabSwitchingK2.FiniteSlabs.dl241),
    (16,BuchstabSwitchingK2.FiniteSlabs.dl260),(16,BuchstabSwitchingK2.FiniteSlabs.dl268),(16,BuchstabSwitchingK2.FiniteSlabs.dl276),(16,BuchstabSwitchingK2.FiniteSlabs.dl298),(16,BuchstabSwitchingK2.FiniteSlabs.dl363),
    (16,BuchstabSwitchingK2.FiniteSlabs.dl431),(16,BuchstabSwitchingK2.FiniteSlabs.dl445),(16,BuchstabSwitchingK2.FiniteSlabs.dl503),(16,BuchstabSwitchingK2.FiniteSlabs.dl523),(16,BuchstabSwitchingK2.FiniteSlabs.dl539),
    (16,BuchstabSwitchingK2.FiniteSlabs.dl584),(16,BuchstabSwitchingK2.FiniteSlabs.dl598),(16,BuchstabSwitchingK2.FiniteSlabs.dl609),(16,BuchstabSwitchingK2.FiniteSlabs.dl640)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_197⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_198⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_199⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_200⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_201⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_202⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_203⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_204⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_205⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_206⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_207⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_208⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_209⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_210⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_211⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_212⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_213⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_214⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_215⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_216⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_217⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_218⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_219⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_220⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_221⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_222⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_223⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_224⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_225⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_226⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_227⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_228⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_229⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_230⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_231⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_232⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_233⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_234⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_235⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_236⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_237⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_238⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_239⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_240⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_241⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_242⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_243⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_244⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_245⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_246⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_247⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_248⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_249⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_250⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_251⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_252⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_253⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_254⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_255⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_256⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_257⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_258⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_259⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_260⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_261⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_262⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_263⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_264⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_265⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_266⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_267⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_268⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_269⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_270⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_271⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_272⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_273⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_274⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_275⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_276⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_277⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_278⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_279⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_280⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_281⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_282⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_283⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_284⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_285⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_286⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_287⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_288⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_289⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_290⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_291⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_292⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_293⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_294⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_295⟩, ?_⟩
  exact fun _ h => nomatch h
