import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr02.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr02

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr02Tail :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(16,BuchstabSwitchingK2.FiniteSlabs.dl661),(16,BuchstabSwitchingK2.FiniteSlabs.dl682),(16,BuchstabSwitchingK2.FiniteSlabs.dl746),(16,BuchstabSwitchingK2.FiniteSlabs.dl846),(16,BuchstabSwitchingK2.FiniteSlabs.dl876),
    (16,BuchstabSwitchingK2.FiniteSlabs.dl928),(17,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl150)),(17,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl754)),(17,(d0 :: d1 :: d5 :: d5 :: BuchstabSwitchingK2.FiniteSlabs.dl143)),(17,(d0 :: d1 :: d5 :: BuchstabSwitchingK2.FiniteSlabs.dl278)),
    (17,BuchstabSwitchingK2.FiniteSlabs.dl1013),(17,BuchstabSwitchingK2.FiniteSlabs.dl1055),(17,BuchstabSwitchingK2.FiniteSlabs.dl1137),(17,BuchstabSwitchingK2.FiniteSlabs.dl1180),(17,BuchstabSwitchingK2.FiniteSlabs.dl1223),
    (17,BuchstabSwitchingK2.FiniteSlabs.dl192),(17,BuchstabSwitchingK2.FiniteSlabs.dl214),(17,BuchstabSwitchingK2.FiniteSlabs.dl222),(17,BuchstabSwitchingK2.FiniteSlabs.dl237),(17,BuchstabSwitchingK2.FiniteSlabs.dl263),
    (17,BuchstabSwitchingK2.FiniteSlabs.dl286),(17,BuchstabSwitchingK2.FiniteSlabs.dl300),(17,BuchstabSwitchingK2.FiniteSlabs.dl328),(17,BuchstabSwitchingK2.FiniteSlabs.dl377),(17,BuchstabSwitchingK2.FiniteSlabs.dl420),
    (17,BuchstabSwitchingK2.FiniteSlabs.dl447),(17,BuchstabSwitchingK2.FiniteSlabs.dl464),(17,BuchstabSwitchingK2.FiniteSlabs.dl525),(17,BuchstabSwitchingK2.FiniteSlabs.dl540),(17,BuchstabSwitchingK2.FiniteSlabs.dl562),
    (17,BuchstabSwitchingK2.FiniteSlabs.dl586),(17,BuchstabSwitchingK2.FiniteSlabs.dl611),(17,BuchstabSwitchingK2.FiniteSlabs.dl663),(17,BuchstabSwitchingK2.FiniteSlabs.dl702),(17,BuchstabSwitchingK2.FiniteSlabs.dl732),
    (17,BuchstabSwitchingK2.FiniteSlabs.dl760),(17,BuchstabSwitchingK2.FiniteSlabs.dl804),(17,BuchstabSwitchingK2.FiniteSlabs.dl973),(18,BuchstabSwitchingK2.FiniteSlabs.dl1015),(18,BuchstabSwitchingK2.FiniteSlabs.dl1057),
    (18,BuchstabSwitchingK2.FiniteSlabs.dl1097),(18,BuchstabSwitchingK2.FiniteSlabs.dl1126),(18,BuchstabSwitchingK2.FiniteSlabs.dl1188),(18,BuchstabSwitchingK2.FiniteSlabs.dl223),(18,BuchstabSwitchingK2.FiniteSlabs.dl233),
    (18,BuchstabSwitchingK2.FiniteSlabs.dl240),(18,BuchstabSwitchingK2.FiniteSlabs.dl250),(18,BuchstabSwitchingK2.FiniteSlabs.dl266),(18,BuchstabSwitchingK2.FiniteSlabs.dl289),(18,BuchstabSwitchingK2.FiniteSlabs.dl303),
    (18,BuchstabSwitchingK2.FiniteSlabs.dl316),(18,BuchstabSwitchingK2.FiniteSlabs.dl349),(18,BuchstabSwitchingK2.FiniteSlabs.dl386),(18,BuchstabSwitchingK2.FiniteSlabs.dl396),(18,BuchstabSwitchingK2.FiniteSlabs.dl466),
    (18,BuchstabSwitchingK2.FiniteSlabs.dl485),(18,BuchstabSwitchingK2.FiniteSlabs.dl542),(18,BuchstabSwitchingK2.FiniteSlabs.dl563),(18,BuchstabSwitchingK2.FiniteSlabs.dl587),(18,BuchstabSwitchingK2.FiniteSlabs.dl613),
    (18,BuchstabSwitchingK2.FiniteSlabs.dl665),(18,BuchstabSwitchingK2.FiniteSlabs.dl684),(18,BuchstabSwitchingK2.FiniteSlabs.dl703),(18,BuchstabSwitchingK2.FiniteSlabs.dl733),(18,BuchstabSwitchingK2.FiniteSlabs.dl780),
    (18,BuchstabSwitchingK2.FiniteSlabs.dl816),(18,BuchstabSwitchingK2.FiniteSlabs.dl839),(18,BuchstabSwitchingK2.FiniteSlabs.dl922),(19,BuchstabSwitchingK2.FiniteSlabs.dl1002),(19,BuchstabSwitchingK2.FiniteSlabs.dl1017),
    (19,BuchstabSwitchingK2.FiniteSlabs.dl1059),(19,BuchstabSwitchingK2.FiniteSlabs.dl1138),(19,BuchstabSwitchingK2.FiniteSlabs.dl1260),(19,BuchstabSwitchingK2.FiniteSlabs.dl1264),(19,BuchstabSwitchingK2.FiniteSlabs.dl253),
    (19,BuchstabSwitchingK2.FiniteSlabs.dl267),(19,BuchstabSwitchingK2.FiniteSlabs.dl279),(19,BuchstabSwitchingK2.FiniteSlabs.dl306),(19,BuchstabSwitchingK2.FiniteSlabs.dl317),(19,BuchstabSwitchingK2.FiniteSlabs.dl330),
    (19,BuchstabSwitchingK2.FiniteSlabs.dl339),(19,BuchstabSwitchingK2.FiniteSlabs.dl351),(19,BuchstabSwitchingK2.FiniteSlabs.dl409),(19,BuchstabSwitchingK2.FiniteSlabs.dl417),(19,BuchstabSwitchingK2.FiniteSlabs.dl438),
    (19,BuchstabSwitchingK2.FiniteSlabs.dl487),(19,BuchstabSwitchingK2.FiniteSlabs.dl505),(19,BuchstabSwitchingK2.FiniteSlabs.dl565),(19,BuchstabSwitchingK2.FiniteSlabs.dl588),(19,BuchstabSwitchingK2.FiniteSlabs.dl615),
    (19,BuchstabSwitchingK2.FiniteSlabs.dl667),(19,BuchstabSwitchingK2.FiniteSlabs.dl704),(19,BuchstabSwitchingK2.FiniteSlabs.dl716),(19,BuchstabSwitchingK2.FiniteSlabs.dl747),(19,BuchstabSwitchingK2.FiniteSlabs.dl762),
    (19,BuchstabSwitchingK2.FiniteSlabs.dl783),(19,BuchstabSwitchingK2.FiniteSlabs.dl817),(19,BuchstabSwitchingK2.FiniteSlabs.dl850)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_296⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_297⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_298⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_299⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_300⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_301⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_302⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_303⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_304⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_305⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_306⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_307⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_308⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_309⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_310⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_311⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_312⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_313⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_314⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_315⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_316⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_317⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_318⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_319⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_320⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_321⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_322⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_323⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_324⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_325⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_326⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_327⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_328⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_329⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_330⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_331⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_332⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_333⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_334⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_335⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_336⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_337⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_338⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_339⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_340⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_341⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_342⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_343⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_344⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_345⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_346⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_347⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_348⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_349⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_350⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_351⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_352⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_353⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_354⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_355⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_356⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_357⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_358⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_359⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_360⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_361⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_362⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_363⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_364⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_365⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_366⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_367⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_368⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_369⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_370⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_371⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_372⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_373⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_374⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_375⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_376⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_377⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_378⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_379⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_380⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_381⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_382⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_383⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_384⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_385⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_386⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_387⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_388⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_389⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_390⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_391⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_392⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_393⟩, ?_⟩
  exact fun _ h => nomatch h
