import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData038.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData038 :
  ((∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 93418035845069994990189032387 ∧
  row.1.getD 1962 0 = 0 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 0) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 2140622067171374133966420464888 ∧
  row.1.getD 1962 0 = 2396386668 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 2396374822) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 5882875030099493394618892898200 ∧
  row.1.getD 1962 0 = 3311779755643486233104023 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 3307052449409819396813530)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_7_24, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_128_2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_348, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
