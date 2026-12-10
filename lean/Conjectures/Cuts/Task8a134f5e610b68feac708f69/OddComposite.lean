import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.BaseProofs
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod27C1
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.Mod27C2

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

open scoped BigOperators
noncomputable section
namespace EvenEightA524
namespace EvenEightA524Rows
open HistSieve RowSieve PackedWord Comp CompSlice

private theorem eqListNat_eq : ∀ {a b : List ℕ}, eqListNat a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqListNat, Bool.and_eq_true, Nat.beq_eq] at h
    exact congrArg₂ List.cons h.1 (eqListNat_eq h.2)
private theorem eqRow_eq : ∀ {a b : List (List ℕ)}, eqRow a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqRow, Bool.and_eq_true] at h
    exact congrArg₂ List.cons (eqListNat_eq h.1) (eqRow_eq h.2)
private theorem eqOptRow_eq : ∀ {a b : Option (List (List ℕ))}, eqOptRow a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => congrArg some (eqRow_eq h)
private theorem isSome_decRowOpt (b B : ℕ) (o : Option (List (List ZCell))) :
    (decRowOpt b B o).isSome = o.isSome := by cases o <;> rfl

private noncomputable def RowOk (r : ℕ) (row : List (List ℕ)) : Prop :=
  (∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤
    MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
  ∀ qi (hqi : qi < 11),
    RowModValid (allSpecs11[qi]'(by simpa [allSpecs11] using hqi)) r (rowBits r) (row.getD qi [])

private noncomputable def RowsFromOk : ℕ → List (List (List ℕ)) → Prop
  | _, [] => True
  | r, row :: rest => RowOk r row ∧ RowsFromOk (r + 1) rest

private theorem rowsFromOk_get :
    ∀ {start : ℕ} {rs : List (List (List ℕ))}, RowsFromOk start rs →
      ∀ i (hi : i < rs.length), RowOk (start + i) (rs.getD i [])
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | start, row :: rest, ⟨h0, _⟩, 0, _ => by simpa using h0
  | start, row :: rest, ⟨_, hr⟩, i + 1, hi => by
    have h := rowsFromOk_get hr i (Nat.lt_of_succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem kRowsAllSome : [
  rg0_v.isSome, rg1_v.isSome, rg2_v.isSome, rg3_v.isSome, rg4_v.isSome, rg5_v.isSome, rg6_v.isSome, rg7_v.isSome,
  rg8_v.isSome, rg9_v.isSome, rg10_v.isSome, rg11_v.isSome, rg12_v.isSome, rg13_v.isSome, rg14_v.isSome, rg15_v.isSome,
  rg16_v.isSome, rg17_v.isSome, rg18_v.isSome, rg19_v.isSome, rg20_v.isSome, rg21_v.isSome, rg22_v.isSome, rg23_v.isSome,
  rg24_v.isSome, rg25_v.isSome, rg26_v.isSome, rg27_v.isSome, rg28_v.isSome, rg29_v.isSome, rg30_v.isSome, rg31_v.isSome,
  rg32_v.isSome, rg33_v.isSome, rg34_v.isSome, rg35_v.isSome, rg36_v.isSome, rg37_v.isSome, rg38_v.isSome, rg39_v.isSome,
  rg40_v.isSome, rg41_v.isSome, rg42_v.isSome, rg43_v.isSome, rg44_v.isSome, rg45_v.isSome, rg46_v.isSome, rg47_v.isSome,
  rg48_v.isSome, rg49_v.isSome, rg50_v.isSome, rg51_v.isSome, rg52_v.isSome, rg53_v.isSome, rg54_v.isSome, rg55_v.isSome,
  rg56_v.isSome, rg57_v.isSome, rg58_v.isSome, rg59_v.isSome, rg60_v.isSome, rg61_v.isSome, rg62_v.isSome, rg63_v.isSome,
  rg64_v.isSome, rg65_v.isSome, rg66_v.isSome, rg67_v.isSome, rg68_v.isSome, rg69_v.isSome, rg70_v.isSome, rg71_v.isSome,
  rg72_v.isSome, rg73_v.isSome, rg74_v.isSome, rg75_v.isSome, rg76_v.isSome, rg77_v.isSome, rg78_v.isSome, rg79_v.isSome,
  rg80_v.isSome, rg81_v.isSome, rg82_v.isSome, rg83_v.isSome, rg84_v.isSome, rg85_v.isSome, rg86_v.isSome, rg87_v.isSome,
  rg88_v.isSome, rg89_v.isSome, rg90_v.isSome, rg91_v.isSome, rg92_v.isSome, rg93_v.isSome, rg94_v.isSome, rg95_v.isSome,
  rg96_v.isSome, rg97_v.isSome, rg98_v.isSome, rg99_v.isSome, rg100_v.isSome, rg101_v.isSome, rg102_v.isSome, rg103_v.isSome,
  rg104_v.isSome, rg105_v.isSome, rg106_v.isSome, rg107_v.isSome, rg108_v.isSome, rg109_v.isSome, rg110_v.isSome, rg111_v.isSome,
  rg112_v.isSome, rg113_v.isSome, rg114_v.isSome, rg115_v.isSome, rg116_v.isSome, rg117_v.isSome, rg118_v.isSome, rg119_v.isSome,
  rg120_v.isSome, rg121_v.isSome, rg122_v.isSome, rg123_v.isSome, rg124_v.isSome, rg125_v.isSome, rg126_v.isSome, rg127_v.isSome,
  rg128_v.isSome, rg129_v.isSome, rg130_v.isSome, rg131_v.isSome, rg132_v.isSome, rg133_v.isSome, rg134_v.isSome, rg135_v.isSome,
  rg136_v.isSome, rg137_v.isSome, rg138_v.isSome, rg139_v.isSome, rg140_v.isSome, rg141_v.isSome, rg142_v.isSome, rg143_v.isSome,
  rg144_v.isSome, rg145_v.isSome, rg146_v.isSome, rg147_v.isSome, rg148_v.isSome, rg149_v.isSome, rg150_v.isSome, rg151_v.isSome,
  rg152_v.isSome, rg153_v.isSome, rg154_v.isSome, rg155_v.isSome, rg156_v.isSome, rg157_v.isSome, rg158_v.isSome, rg159_v.isSome,
  rg160_v.isSome, rg161_v.isSome, rg162_v.isSome, rg163_v.isSome, rg164_v.isSome, rg165_v.isSome, rg166_v.isSome, rg167_v.isSome,
  rg168_v.isSome, rg169_v.isSome, rg170_v.isSome, rg171_v.isSome, rg172_v.isSome, rg173_v.isSome, rg174_v.isSome, rg175_v.isSome,
  rg176_v.isSome, rg177_v.isSome, rg178_v.isSome, rg179_v.isSome, rg180_v.isSome, rg181_v.isSome, rg182_v.isSome, rg183_v.isSome,
  rg184_v.isSome, rg185_v.isSome, rg186_v.isSome, rg187_v.isSome, rg188_v.isSome, rg189_v.isSome, rg190_v.isSome, rg191_v.isSome,
  rg192_v.isSome, rg193_v.isSome, rg194_v.isSome, rg195_v.isSome, rg196_v.isSome, rg197_v.isSome, rg198_v.isSome, rg199_v.isSome,
  rg200_v.isSome, rg201_v.isSome, rg202_v.isSome, rg203_v.isSome, rg204_v.isSome, rg205_v.isSome, rg206_v.isSome, rg207_v.isSome,
  rg208_v.isSome, rg209_v.isSome, rg210_v.isSome, rg211_v.isSome, rg212_v.isSome, rg213_v.isSome, rg214_v.isSome, rg215_v.isSome,
  rg216_v.isSome, rg217_v.isSome, rg218_v.isSome, rg219_0_v.isSome, rg219_1_v.isSome, rg220_0_v.isSome, rg220_1_v.isSome, rg221_0_v.isSome,
  rg221_1_v.isSome, rg222_0_v.isSome, rg222_1_v.isSome, rg223_0_v.isSome, rg223_1_v.isSome, rg224_0_v.isSome, rg224_1_v.isSome, rg225_0_v.isSome,
  rg225_1_v.isSome, rg226_0_v.isSome, rg226_1_v.isSome, rg227_0_v.isSome, rg227_1_v.isSome, rg228_0_v.isSome, rg228_1_v.isSome, rg229_0_v.isSome,
  rg229_1_v.isSome, rg230_0_v.isSome, rg230_1_v.isSome, rg231_0_v.isSome, rg231_1_v.isSome, rg232_0_v.isSome, rg232_1_v.isSome, rg233_0_v.isSome,
  rg233_1_v.isSome
].all id = true := by decide +kernel

private theorem bool_cons_all {b : Bool} {bs : List Bool}
    (h : (b :: bs).all id = true) : b = true ∧ bs.all id = true := by
  simp only [List.all_cons, id_eq, Bool.and_eq_true] at h; exact h

private theorem r1Step {r : ℕ} {o : Option (List (List ℕ))} {rest : List (List (List ℕ))} {bs : List Bool}
    (hb : rowBits r = 1) (heq : o = extractOneRowF (mkRowMasks 1) allSpecs11 r) (hs : (o.isSome :: bs).all id = true)
    (hrest : bs.all id = true → RowsFromOk (r + 1) rest) :
    RowsFromOk r (o.getD [] :: rest) := by
  obtain ⟨hc, hs'⟩ := bool_cons_all hs
  exact ⟨by simpa only [RowOk, hb] using extractOneRowF_single_sound rfl (Or.inl rfl) (by unfold rowBits at hb; split_ifs at hb <;> omega) heq hc, hrest hs'⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allRows_ok : RowsFromOk 0 allRows234 := by
  have hs := kRowsAllSome
  unfold allRows234
  refine r1Step (by decide) rgB0.1.1.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.1.2.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.2.2.1.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.1.2.2.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.1.2.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.2.2.1.2 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB0.2.2.2.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.1.2.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.2.2.1.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.1.2.2.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.1.2.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.1.2.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.1.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.1.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.1.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.1.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.1.2.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.2.1.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.2.1.2.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.2.2.1.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.2.2.1.2 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.2.2.2.1 hs fun hs => ?_
  refine r1Step (by decide) rgB1.2.2.2.2.2.2.2 hs fun hs => ?_
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 196 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg196_eq.down ((isSome_decRowOpt 2 0 rg196_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 197 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg197_eq.down ((isSome_decRowOpt 2 0 rg197_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 198 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg198_eq.down ((isSome_decRowOpt 2 0 rg198_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 199 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg199_eq.down ((isSome_decRowOpt 2 0 rg199_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 200 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg200_eq.down ((isSome_decRowOpt 2 0 rg200_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 201 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg201_eq.down ((isSome_decRowOpt 2 0 rg201_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 202 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg202_eq.down ((isSome_decRowOpt 2 0 rg202_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 203 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg203_eq.down ((isSome_decRowOpt 2 0 rg203_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 204 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg204_eq.down ((isSome_decRowOpt 2 0 rg204_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 205 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg205_eq.down ((isSome_decRowOpt 2 0 rg205_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 206 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg206_eq.down ((isSome_decRowOpt 2 0 rg206_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 207 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg207_eq.down ((isSome_decRowOpt 2 0 rg207_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 208 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg208_eq.down ((isSome_decRowOpt 2 0 rg208_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 209 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg209_eq.down ((isSome_decRowOpt 2 0 rg209_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 210 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg210_eq.down ((isSome_decRowOpt 2 0 rg210_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 211 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg211_eq.down ((isSome_decRowOpt 2 0 rg211_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 212 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg212_eq.down ((isSome_decRowOpt 2 0 rg212_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 213 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg213_eq.down ((isSome_decRowOpt 2 0 rg213_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 214 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg214_eq.down ((isSome_decRowOpt 2 0 rg214_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 215 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg215_eq.down ((isSome_decRowOpt 2 0 rg215_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 216 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg216_eq.down ((isSome_decRowOpt 2 0 rg216_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 217 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg217_eq.down ((isSome_decRowOpt 2 0 rg217_v).trans hcur)
  clear hcur
  obtain ⟨hcur, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 218 = 2 by decide] using extractOneRowF_single_sound rfl (Or.inr (Or.inl rfl)) (by decide) rg218_eq.down ((isSome_decRowOpt 2 0 rg218_v).trans hcur)
  clear hcur
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 219 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg219_0_eq.down rg219_1_eq.down ((isSome_decRowOpt 4 0 rg219_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg219_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 220 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg220_0_eq.down rg220_1_eq.down ((isSome_decRowOpt 4 0 rg220_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg220_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 221 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg221_0_eq.down rg221_1_eq.down ((isSome_decRowOpt 4 0 rg221_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg221_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 222 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg222_0_eq.down rg222_1_eq.down ((isSome_decRowOpt 4 0 rg222_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg222_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 223 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg223_0_eq.down rg223_1_eq.down ((isSome_decRowOpt 4 0 rg223_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg223_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 224 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg224_0_eq.down rg224_1_eq.down ((isSome_decRowOpt 4 0 rg224_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg224_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 225 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg225_0_eq.down rg225_1_eq.down ((isSome_decRowOpt 4 0 rg225_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg225_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 226 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg226_0_eq.down rg226_1_eq.down ((isSome_decRowOpt 4 0 rg226_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg226_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 227 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg227_0_eq.down rg227_1_eq.down ((isSome_decRowOpt 4 0 rg227_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg227_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 228 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg228_0_eq.down rg228_1_eq.down ((isSome_decRowOpt 4 0 rg228_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg228_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 229 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg229_0_eq.down rg229_1_eq.down ((isSome_decRowOpt 4 0 rg229_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg229_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 230 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg230_0_eq.down rg230_1_eq.down ((isSome_decRowOpt 4 0 rg230_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg230_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 231 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg231_0_eq.down rg231_1_eq.down ((isSome_decRowOpt 4 0 rg231_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg231_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 232 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg232_0_eq.down rg232_1_eq.down ((isSome_decRowOpt 4 0 rg232_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg232_1_v).trans hc1)
  clear hc0 hc1
  obtain ⟨hc0, hs⟩ := bool_cons_all hs
  obtain ⟨hc1, hs⟩ := bool_cons_all hs
  refine ⟨?_, ?_⟩
  · simpa only [RowOk, show rowBits 233 = 4 by decide] using extractOneRowF_half_sound rfl (Or.inr (Or.inr rfl)) (by decide) rg233_0_eq.down rg233_1_eq.down ((isSome_decRowOpt 4 0 rg233_0_v).trans hc0) ((isSome_decRowOpt 4 0 rg233_1_v).trans hc1)
  clear hc0 hc1
  exact trivial

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem rowsForMod_eq_map (qi : ℕ) :
    rowsForMod qi = allRows234.map (fun row => row.getD qi []) := by
  simp only [rowsForMod, allRows234, List.map_cons, List.map_nil,
             decRowOptAt_eq, decRowOpt2At_eq]

theorem allRows234_sound :
    allRows234.length = 234 ∧
    (∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1)) ∧
    ∀ qi (hqi : qi < 11),
      (rowsForMod qi).length = 234 ∧
      ∀ r < 234, RowModValid (allSpecs11[qi]'(by simpa [allSpecs11] using hqi)) r (rowBits r)
        ((rowsForMod qi).getD r []) := by
  have hlen : allRows234.length = 234 := rfl
  have hrow : ∀ r < 234, RowOk r (allRows234.getD r []) := fun r hr => by
    simpa using rowsFromOk_get allRows_ok r (hlen.symm ▸ hr)
  have hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1) :=
    mono_of_rows fun r hr => (hrow r hr).1
  refine ⟨hlen, hmono, fun qi hqi => ⟨by simp [rowsForMod_eq_map, hlen], fun r hr => ?_⟩⟩
  rw [List.getD_eq_getElem _ _ (by simp [rowsForMod_eq_map, hlen]; exact hr)]
  simp only [rowsForMod_eq_map, List.getElem_map]
  have hv := (hrow r hr).2 qi hqi
  rwa [List.getD_eq_getElem allRows234 [] (hlen.symm ▸ hr)] at hv

end EvenEightA524Rows
end EvenEightA524

namespace EvenEightA524
end EvenEightA524

namespace EvenEightA524
namespace Certs
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream EvenEightA524Rows WheelCert Comp CompSlice

theorem hub_all : ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
    ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen9, hrows9⟩ := hmods 10 (by decide)
  exact checkU5_sound hmono hlen9 hrows9 kU12.down kU3.down kU2.down kU1.down kU0.down

end Certs
end EvenEightA524

namespace EvenEightA524
namespace Certs
open HistSieve RowSieve UBound FastUnpack PowerEngine Stream EvenEightA524Rows WheelCert Comp CompSlice

set_option maxRecDepth 50000 in

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_49 : ∀ a x : ℕ, a < 49 → a.Coprime 49 → XLO ≤ x → x ≤ XHI →
    |psiMod x 49 a - (x : ℝ) / ((49 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 0 (by decide)
  have hsv : SpecValid spec49 := specValid_of_idx 0 (by decide)
  have he1 : LvlBatchOk spec49 1 20 l49_1 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) s49_67_eq.down (all_get_ok kSome_49.down 0 (by decide))
  have he2 : LvlBatchOk spec49 2 20 l49_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s49_23_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [2, 3] false false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [2, 3] false false))) (s49_23_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [2, 3] true false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [2, 3] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_49.down 1 (by decide)) (all_get_ok kSome_49.down 2 (by decide))
  have he3 : LvlBatchOk spec49 3 20 l49_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s49_23_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [2, 3] false false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [2, 3] false false))) (s49_23_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [2, 3] true false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [2, 3] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_49.down 3 (by decide)) (all_get_ok kSome_49.down 4 (by decide))
  have he4 : LvlBatchOk spec49 4 20 l49_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s49_45_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [4, 5] false false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [4, 5] false false))) (s49_45_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [4, 5] true false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_49.down 5 (by decide)) (all_get_ok kSome_49.down 6 (by decide))
  have he5 : LvlBatchOk spec49 5 20 l49_5 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s49_45_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [4, 5] false false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [4, 5] false false))) (s49_45_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec49 h 3 21 [4, 5] true false) h1_49_3_21_eq.down).trans (runC2TailHalfH1_eq spec49 (rowsForMod 0) 3 21 [4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_49.down 7 (by decide)) (all_get_ok kSome_49.down 8 (by decide))
  have he6 : LvlBatchOk spec49 6 20 l49_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) s49_67_eq.down (all_get_ok kSome_49.down 9 (by decide))
  have he7 : LvlBatchOk spec49 7 20 l49_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) s49_67_eq.down (all_get_ok kSome_49.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec49) hsv (by decide) (by decide) wheel_W9_49
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 42 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g4.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g5.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g6.down))⟩
  by_cases h21 : c < 24
  · exact ⟨21, 3, by omega, h21, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g0.down))⟩
  by_cases h24 : c < 27
  · exact ⟨24, 3, by omega, h24, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g1.down))⟩
  by_cases h27 : c < 30
  · exact ⟨27, 3, by omega, h27, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g2.down))⟩
  by_cases h30 : c < 33
  · exact ⟨30, 3, by omega, h30, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g3.down))⟩
  by_cases h33 : c < 36
  · exact ⟨33, 3, by omega, h33, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g4.down))⟩
  by_cases h36 : c < 39
  · exact ⟨36, 3, by omega, h36, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g5.down))⟩
  exact ⟨39, 3, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_49_g6.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_51 : ∀ a x : ℕ, a < 51 → a.Coprime 51 → XLO ≤ x → x ≤ XHI →
    |psiMod x 51 a - (x : ℝ) / ((51 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 1 (by decide)
  have hsv : SpecValid spec51 := specValid_of_idx 1 (by decide)
  have he1 : LvlBatchOk spec51 1 19 l51_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) (s51_2_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 2 19 [2] false true) h1_51_2_19_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 2 19 [2] false true))) (all_get_ok kSome_51.down 0 (by decide))
  have he2 : LvlBatchOk spec51 2 19 l51_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s51_2_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 2 19 [2] false true) h1_51_2_19_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 2 19 [2] false true))) (s51_2_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 2 19 [2] true false) h1_51_2_19_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 2 19 [2] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_51.down 1 (by decide)) (all_get_ok kSome_51.down 2 (by decide))
  have he3 : LvlBatchOk spec51 3 20 l51_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s51_345_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 3 21 [3, 4, 5] false false) h1_51_3_21_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 3 21 [3, 4, 5] false false))) (s51_345_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 3 21 [3, 4, 5] true false) h1_51_3_21_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 3 21 [3, 4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_51.down 3 (by decide)) (all_get_ok kSome_51.down 4 (by decide))
  have he4 : LvlBatchOk spec51 4 20 l51_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s51_345_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 3 21 [3, 4, 5] false false) h1_51_3_21_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 3 21 [3, 4, 5] false false))) (s51_345_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 3 21 [3, 4, 5] true false) h1_51_3_21_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 3 21 [3, 4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_51.down 5 (by decide)) (all_get_ok kSome_51.down 6 (by decide))
  have he5 : LvlBatchOk spec51 5 20 l51_5 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s51_345_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 3 21 [3, 4, 5] false false) h1_51_3_21_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 3 21 [3, 4, 5] false false))) (s51_345_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec51 h 3 21 [3, 4, 5] true false) h1_51_3_21_eq.down).trans (runC2TailHalfH1_eq spec51 (rowsForMod 1) 3 21 [3, 4, 5] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_51.down 7 (by decide)) (all_get_ok kSome_51.down 8 (by decide))
  have he6 : LvlBatchOk spec51 6 20 l51_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s51_67_eq.down (all_get_ok kSome_51.down 9 (by decide))
  have he7 : LvlBatchOk spec51 7 20 l51_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun h => by cases h) s51_67_eq.down (all_get_ok kSome_51.down 10 (by decide))
  refine verifyModAuto_sound (sp := spec51) hsv (by decide) (by decide) wheel_W9_51
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 32 at hc
  by_cases h0 : c < 2
  · exact ⟨0, 2, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g0.down))⟩
  by_cases h2 : c < 4
  · exact ⟨2, 2, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g1.down))⟩
  by_cases h4 : c < 6
  · exact ⟨4, 2, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g2.down))⟩
  by_cases h6 : c < 8
  · exact ⟨6, 2, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g3.down))⟩
  by_cases h8 : c < 10
  · exact ⟨8, 2, by omega, h8, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g4.down))⟩
  by_cases h10 : c < 12
  · exact ⟨10, 2, by omega, h10, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g5.down))⟩
  by_cases h12 : c < 14
  · exact ⟨12, 2, by omega, h12, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g6.down))⟩
  by_cases h14 : c < 16
  · exact ⟨14, 2, by omega, h14, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g7.down))⟩
  by_cases h16 : c < 18
  · exact ⟨16, 2, by omega, h16, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g0.down))⟩
  by_cases h18 : c < 20
  · exact ⟨18, 2, by omega, h18, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g1.down))⟩
  by_cases h20 : c < 22
  · exact ⟨20, 2, by omega, h20, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g2.down))⟩
  by_cases h22 : c < 24
  · exact ⟨22, 2, by omega, h22, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g3.down))⟩
  by_cases h24 : c < 26
  · exact ⟨24, 2, by omega, h24, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g4.down))⟩
  by_cases h26 : c < 28
  · exact ⟨26, 2, by omega, h26, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g5.down))⟩
  by_cases h28 : c < 30
  · exact ⟨28, 2, by omega, h28, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g6.down))⟩
  exact ⟨30, 2, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_51_g7.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_27 : ∀ a x : ℕ, a < 27 → a.Coprime 27 → XLO ≤ x → x ≤ XHI →
    |psiMod x 27 a - (x : ℝ) / ((27 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 2 (by decide)
  have hsv : SpecValid spec27 := specValid_of_idx 2 (by decide)
  have he1 : LvlBatchOk spec27 1 19 l27_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) (s27_2_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec27 h 1 19 [2] false true) h1_27_1_19_eq.down).trans (runC2TailHalfH1_eq spec27 (rowsForMod 2) 1 19 [2] false true))) (all_get_ok kSome_27.down 0 (by decide))
  have he2 : LvlBatchOk spec27 2 19 l27_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s27_2_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec27 h 1 19 [2] false true) h1_27_1_19_eq.down).trans (runC2TailHalfH1_eq spec27 (rowsForMod 2) 1 19 [2] false true))) (s27_2_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec27 h 1 19 [2] true false) h1_27_1_19_eq.down).trans (runC2TailHalfH1_eq spec27 (rowsForMod 2) 1 19 [2] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_27.down 1 (by decide)) (all_get_ok kSome_27.down 2 (by decide))
  have he3 : LvlBatchOk spec27 3 19 l27_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s27_3_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec27 h 1 19 [3] false false) h1_27_1_19_eq.down).trans (runC2TailHalfH1_eq spec27 (rowsForMod 2) 1 19 [3] false false))) (s27_3_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec27 h 1 19 [3] true false) h1_27_1_19_eq.down).trans (runC2TailHalfH1_eq spec27 (rowsForMod 2) 1 19 [3] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_27.down 3 (by decide)) (all_get_ok kSome_27.down 4 (by decide))
  have he4 : LvlBatchOk spec27 4 20 l27_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) (fun h => by cases h) (s27_4_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec27 h 2 20 [4] false false) h1_27_2_20_eq.down).trans (runC2TailHalfH1_eq spec27 (rowsForMod 2) 2 20 [4] false false))) (s27_4_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec27 h 2 20 [4] true false) h1_27_2_20_eq.down).trans (runC2TailHalfH1_eq spec27 (rowsForMod 2) 2 20 [4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_27.down 5 (by decide)) (all_get_ok kSome_27.down 6 (by decide))
  have he5 : LvlBatchOk spec27 5 18 l27_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s27_567_eq.down (all_get_ok kSome_27.down 7 (by decide))
  have he6 : LvlBatchOk spec27 6 18 l27_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s27_567_eq.down (all_get_ok kSome_27.down 8 (by decide))
  have he7 : LvlBatchOk spec27 7 18 l27_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s27_567_eq.down (all_get_ok kSome_27.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec27) hsv (by decide) (by decide) wheel_W9_27
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 18 at hc
  by_cases h0 : c < 2
  · exact ⟨0, 2, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g0.down))⟩
  by_cases h2 : c < 4
  · exact ⟨2, 2, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g1.down))⟩
  by_cases h4 : c < 6
  · exact ⟨4, 2, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g2.down))⟩
  by_cases h6 : c < 8
  · exact ⟨6, 2, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g3.down))⟩
  by_cases h8 : c < 9
  · exact ⟨8, 1, by omega, h8, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g4.down))⟩
  by_cases h9 : c < 11
  · exact ⟨9, 2, by omega, h9, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g0.down))⟩
  by_cases h11 : c < 13
  · exact ⟨11, 2, by omega, h11, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g1.down))⟩
  by_cases h13 : c < 15
  · exact ⟨13, 2, by omega, h13, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g2.down))⟩
  by_cases h15 : c < 17
  · exact ⟨15, 2, by omega, h15, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g3.down))⟩
  exact ⟨17, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_27_g4.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_25 : ∀ a x : ℕ, a < 25 → a.Coprime 25 → XLO ≤ x → x ≤ XHI →
    |psiMod x 25 a - (x : ℝ) / ((25 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 3 (by decide)
  have hsv : SpecValid spec25 := specValid_of_idx 3 (by decide)
  have he1 : LvlBatchOk spec25 1 19 l25_1 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) s25_2_eq.down (all_get_ok kSome_25.down 0 (by decide))
  have he2 : LvlBatchOk spec25 2 19 l25_2 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun _ => by decide) s25_2_eq.down (all_get_ok kSome_25.down 1 (by decide))
  have he3 : LvlBatchOk spec25 3 19 l25_3 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) s25_3_eq.down (all_get_ok kSome_25.down 2 (by decide))
  have he4 : LvlBatchOk spec25 4 19 l25_4 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) s25_4_eq.down (all_get_ok kSome_25.down 3 (by decide))
  have he5 : LvlBatchOk spec25 5 18 l25_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s25_567_eq.down (all_get_ok kSome_25.down 4 (by decide))
  have he6 : LvlBatchOk spec25 6 18 l25_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s25_567_eq.down (all_get_ok kSome_25.down 5 (by decide))
  have he7 : LvlBatchOk spec25 7 18 l25_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s25_567_eq.down (all_get_ok kSome_25.down 6 (by decide))
  refine verifyModAuto_sound (sp := spec25) hsv (by decide) (by decide) wheel_W9_25
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 20 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_25_g0.down)⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_25_g1.down)⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_25_g2.down)⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_25_g3.down)⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_25_g4.down)⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_25_g5.down)⟩
  exact ⟨18, 2, by omega, by omega, (checkClassRangeAuto_of_opt kcs16_eq.down k_chk_25_g6.down)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_33 : ∀ a x : ℕ, a < 33 → a.Coprime 33 → XLO ≤ x → x ≤ XHI →
    |psiMod x 33 a - (x : ℝ) / ((33 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 4 (by decide)
  have hsv : SpecValid spec33 := specValid_of_idx 4 (by decide)
  have he1 : LvlBatchOk spec33 1 20 l33_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (s33_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec33 h 2 20 [2, 3, 4] false true) h1_33_2_20_eq.down).trans (runC2TailHalfH1_eq spec33 (rowsForMod 4) 2 20 [2, 3, 4] false true))) (all_get_ok kSome_33.down 0 (by decide))
  have he2 : LvlBatchOk spec33 2 20 l33_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s33_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec33 h 2 20 [2, 3, 4] false true) h1_33_2_20_eq.down).trans (runC2TailHalfH1_eq spec33 (rowsForMod 4) 2 20 [2, 3, 4] false true))) (s33_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec33 h 2 20 [2, 3, 4] true false) h1_33_2_20_eq.down).trans (runC2TailHalfH1_eq spec33 (rowsForMod 4) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_33.down 1 (by decide)) (all_get_ok kSome_33.down 2 (by decide))
  have he3 : LvlBatchOk spec33 3 20 l33_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s33_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec33 h 2 20 [2, 3, 4] false true) h1_33_2_20_eq.down).trans (runC2TailHalfH1_eq spec33 (rowsForMod 4) 2 20 [2, 3, 4] false true))) (s33_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec33 h 2 20 [2, 3, 4] true false) h1_33_2_20_eq.down).trans (runC2TailHalfH1_eq spec33 (rowsForMod 4) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_33.down 3 (by decide)) (all_get_ok kSome_33.down 4 (by decide))
  have he4 : LvlBatchOk spec33 4 20 l33_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s33_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec33 h 2 20 [2, 3, 4] false true) h1_33_2_20_eq.down).trans (runC2TailHalfH1_eq spec33 (rowsForMod 4) 2 20 [2, 3, 4] false true))) (s33_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec33 h 2 20 [2, 3, 4] true false) h1_33_2_20_eq.down).trans (runC2TailHalfH1_eq spec33 (rowsForMod 4) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_33.down 5 (by decide)) (all_get_ok kSome_33.down 6 (by decide))
  have he5 : LvlBatchOk spec33 5 18 l33_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s33_567_eq.down (all_get_ok kSome_33.down 7 (by decide))
  have he6 : LvlBatchOk spec33 6 18 l33_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s33_567_eq.down (all_get_ok kSome_33.down 8 (by decide))
  have he7 : LvlBatchOk spec33 7 18 l33_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s33_567_eq.down (all_get_ok kSome_33.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec33) hsv (by decide) (by decide) wheel_W9_33
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 20 at hc
  by_cases h0 : c < 2
  · exact ⟨0, 2, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g0.down))⟩
  by_cases h2 : c < 4
  · exact ⟨2, 2, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g1.down))⟩
  by_cases h4 : c < 6
  · exact ⟨4, 2, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g2.down))⟩
  by_cases h6 : c < 8
  · exact ⟨6, 2, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g3.down))⟩
  by_cases h8 : c < 10
  · exact ⟨8, 2, by omega, h8, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g4.down))⟩
  by_cases h10 : c < 12
  · exact ⟨10, 2, by omega, h10, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g0.down))⟩
  by_cases h12 : c < 14
  · exact ⟨12, 2, by omega, h12, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g1.down))⟩
  by_cases h14 : c < 16
  · exact ⟨14, 2, by omega, h14, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g2.down))⟩
  by_cases h16 : c < 18
  · exact ⟨16, 2, by omega, h16, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g3.down))⟩
  exact ⟨18, 2, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_33_g4.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_35 : ∀ a x : ℕ, a < 35 → a.Coprime 35 → XLO ≤ x → x ≤ XHI →
    |psiMod x 35 a - (x : ℝ) / ((35 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 5 (by decide)
  have hsv : SpecValid spec35 := specValid_of_idx 5 (by decide)
  have he1 : LvlBatchOk spec35 1 20 l35_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (s35_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec35 h 2 20 [2, 3, 4] false true) h1_35_2_20_eq.down).trans (runC2TailHalfH1_eq spec35 (rowsForMod 5) 2 20 [2, 3, 4] false true))) (all_get_ok kSome_35.down 0 (by decide))
  have he2 : LvlBatchOk spec35 2 20 l35_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s35_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec35 h 2 20 [2, 3, 4] false true) h1_35_2_20_eq.down).trans (runC2TailHalfH1_eq spec35 (rowsForMod 5) 2 20 [2, 3, 4] false true))) (s35_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec35 h 2 20 [2, 3, 4] true false) h1_35_2_20_eq.down).trans (runC2TailHalfH1_eq spec35 (rowsForMod 5) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_35.down 1 (by decide)) (all_get_ok kSome_35.down 2 (by decide))
  have he3 : LvlBatchOk spec35 3 20 l35_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s35_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec35 h 2 20 [2, 3, 4] false true) h1_35_2_20_eq.down).trans (runC2TailHalfH1_eq spec35 (rowsForMod 5) 2 20 [2, 3, 4] false true))) (s35_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec35 h 2 20 [2, 3, 4] true false) h1_35_2_20_eq.down).trans (runC2TailHalfH1_eq spec35 (rowsForMod 5) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_35.down 3 (by decide)) (all_get_ok kSome_35.down 4 (by decide))
  have he4 : LvlBatchOk spec35 4 20 l35_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s35_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec35 h 2 20 [2, 3, 4] false true) h1_35_2_20_eq.down).trans (runC2TailHalfH1_eq spec35 (rowsForMod 5) 2 20 [2, 3, 4] false true))) (s35_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec35 h 2 20 [2, 3, 4] true false) h1_35_2_20_eq.down).trans (runC2TailHalfH1_eq spec35 (rowsForMod 5) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_35.down 5 (by decide)) (all_get_ok kSome_35.down 6 (by decide))
  have he5 : LvlBatchOk spec35 5 18 l35_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s35_567_eq.down (all_get_ok kSome_35.down 7 (by decide))
  have he6 : LvlBatchOk spec35 6 18 l35_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s35_567_eq.down (all_get_ok kSome_35.down 8 (by decide))
  have he7 : LvlBatchOk spec35 7 18 l35_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s35_567_eq.down (all_get_ok kSome_35.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec35) hsv (by decide) (by decide) wheel_W9_35
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 24 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g0.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g1.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g2.down))⟩
  exact ⟨21, 3, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_35_g3.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_39 : ∀ a x : ℕ, a < 39 → a.Coprime 39 → XLO ≤ x → x ≤ XHI →
    |psiMod x 39 a - (x : ℝ) / ((39 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 6 (by decide)
  have hsv : SpecValid spec39 := specValid_of_idx 6 (by decide)
  have he1 : LvlBatchOk spec39 1 20 l39_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (s39_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec39 h 2 20 [2, 3, 4] false true) h1_39_2_20_eq.down).trans (runC2TailHalfH1_eq spec39 (rowsForMod 6) 2 20 [2, 3, 4] false true))) (all_get_ok kSome_39.down 0 (by decide))
  have he2 : LvlBatchOk spec39 2 20 l39_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s39_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec39 h 2 20 [2, 3, 4] false true) h1_39_2_20_eq.down).trans (runC2TailHalfH1_eq spec39 (rowsForMod 6) 2 20 [2, 3, 4] false true))) (s39_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec39 h 2 20 [2, 3, 4] true false) h1_39_2_20_eq.down).trans (runC2TailHalfH1_eq spec39 (rowsForMod 6) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_39.down 1 (by decide)) (all_get_ok kSome_39.down 2 (by decide))
  have he3 : LvlBatchOk spec39 3 20 l39_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s39_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec39 h 2 20 [2, 3, 4] false true) h1_39_2_20_eq.down).trans (runC2TailHalfH1_eq spec39 (rowsForMod 6) 2 20 [2, 3, 4] false true))) (s39_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec39 h 2 20 [2, 3, 4] true false) h1_39_2_20_eq.down).trans (runC2TailHalfH1_eq spec39 (rowsForMod 6) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_39.down 3 (by decide)) (all_get_ok kSome_39.down 4 (by decide))
  have he4 : LvlBatchOk spec39 4 20 l39_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s39_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec39 h 2 20 [2, 3, 4] false true) h1_39_2_20_eq.down).trans (runC2TailHalfH1_eq spec39 (rowsForMod 6) 2 20 [2, 3, 4] false true))) (s39_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec39 h 2 20 [2, 3, 4] true false) h1_39_2_20_eq.down).trans (runC2TailHalfH1_eq spec39 (rowsForMod 6) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_39.down 5 (by decide)) (all_get_ok kSome_39.down 6 (by decide))
  have he5 : LvlBatchOk spec39 5 18 l39_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s39_567_eq.down (all_get_ok kSome_39.down 7 (by decide))
  have he6 : LvlBatchOk spec39 6 18 l39_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s39_567_eq.down (all_get_ok kSome_39.down 8 (by decide))
  have he7 : LvlBatchOk spec39 7 18 l39_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s39_567_eq.down (all_get_ok kSome_39.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec39) hsv (by decide) (by decide) wheel_W9_39
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 24 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g0.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g1.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g2.down))⟩
  exact ⟨21, 3, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_39_g3.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_45 : ∀ a x : ℕ, a < 45 → a.Coprime 45 → XLO ≤ x → x ≤ XHI →
    |psiMod x 45 a - (x : ℝ) / ((45 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 7 (by decide)
  have hsv : SpecValid spec45 := specValid_of_idx 7 (by decide)
  have he1 : LvlBatchOk spec45 1 20 l45_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (s45_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec45 h 2 20 [2, 3, 4] false true) h1_45_2_20_eq.down).trans (runC2TailHalfH1_eq spec45 (rowsForMod 7) 2 20 [2, 3, 4] false true))) (all_get_ok kSome_45.down 0 (by decide))
  have he2 : LvlBatchOk spec45 2 20 l45_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s45_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec45 h 2 20 [2, 3, 4] false true) h1_45_2_20_eq.down).trans (runC2TailHalfH1_eq spec45 (rowsForMod 7) 2 20 [2, 3, 4] false true))) (s45_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec45 h 2 20 [2, 3, 4] true false) h1_45_2_20_eq.down).trans (runC2TailHalfH1_eq spec45 (rowsForMod 7) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_45.down 1 (by decide)) (all_get_ok kSome_45.down 2 (by decide))
  have he3 : LvlBatchOk spec45 3 20 l45_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s45_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec45 h 2 20 [2, 3, 4] false true) h1_45_2_20_eq.down).trans (runC2TailHalfH1_eq spec45 (rowsForMod 7) 2 20 [2, 3, 4] false true))) (s45_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec45 h 2 20 [2, 3, 4] true false) h1_45_2_20_eq.down).trans (runC2TailHalfH1_eq spec45 (rowsForMod 7) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_45.down 3 (by decide)) (all_get_ok kSome_45.down 4 (by decide))
  have he4 : LvlBatchOk spec45 4 20 l45_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s45_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec45 h 2 20 [2, 3, 4] false true) h1_45_2_20_eq.down).trans (runC2TailHalfH1_eq spec45 (rowsForMod 7) 2 20 [2, 3, 4] false true))) (s45_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec45 h 2 20 [2, 3, 4] true false) h1_45_2_20_eq.down).trans (runC2TailHalfH1_eq spec45 (rowsForMod 7) 2 20 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_45.down 5 (by decide)) (all_get_ok kSome_45.down 6 (by decide))
  have he5 : LvlBatchOk spec45 5 18 l45_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s45_567_eq.down (all_get_ok kSome_45.down 7 (by decide))
  have he6 : LvlBatchOk spec45 6 18 l45_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s45_567_eq.down (all_get_ok kSome_45.down 8 (by decide))
  have he7 : LvlBatchOk spec45 7 18 l45_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s45_567_eq.down (all_get_ok kSome_45.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec45) hsv (by decide) (by decide) wheel_W9_45
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 24 at hc
  by_cases h0 : c < 3
  · exact ⟨0, 3, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g0.down))⟩
  by_cases h3 : c < 6
  · exact ⟨3, 3, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g1.down))⟩
  by_cases h6 : c < 9
  · exact ⟨6, 3, by omega, h6, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g2.down))⟩
  by_cases h9 : c < 12
  · exact ⟨9, 3, by omega, h9, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g3.down))⟩
  by_cases h12 : c < 15
  · exact ⟨12, 3, by omega, h12, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g0.down))⟩
  by_cases h15 : c < 18
  · exact ⟨15, 3, by omega, h15, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g1.down))⟩
  by_cases h18 : c < 21
  · exact ⟨18, 3, by omega, h18, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g2.down))⟩
  exact ⟨21, 3, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs32_eq.down k_chk_45_g3.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_21 : ∀ a x : ℕ, a < 21 → a.Coprime 21 → XLO ≤ x → x ≤ XHI →
    |psiMod x 21 a - (x : ℝ) / ((21 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 8 (by decide)
  have hsv : SpecValid spec21 := specValid_of_idx 8 (by decide)
  have he1 : LvlBatchOk spec21 1 19 l21_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (s21_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec21 h 1 19 [2, 3, 4] false true) h1_21_1_19_eq.down).trans (runC2TailHalfH1_eq spec21 (rowsForMod 8) 1 19 [2, 3, 4] false true))) (all_get_ok kSome_21.down 0 (by decide))
  have he2 : LvlBatchOk spec21 2 19 l21_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s21_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec21 h 1 19 [2, 3, 4] false true) h1_21_1_19_eq.down).trans (runC2TailHalfH1_eq spec21 (rowsForMod 8) 1 19 [2, 3, 4] false true))) (s21_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec21 h 1 19 [2, 3, 4] true false) h1_21_1_19_eq.down).trans (runC2TailHalfH1_eq spec21 (rowsForMod 8) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_21.down 1 (by decide)) (all_get_ok kSome_21.down 2 (by decide))
  have he3 : LvlBatchOk spec21 3 19 l21_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s21_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec21 h 1 19 [2, 3, 4] false true) h1_21_1_19_eq.down).trans (runC2TailHalfH1_eq spec21 (rowsForMod 8) 1 19 [2, 3, 4] false true))) (s21_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec21 h 1 19 [2, 3, 4] true false) h1_21_1_19_eq.down).trans (runC2TailHalfH1_eq spec21 (rowsForMod 8) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_21.down 3 (by decide)) (all_get_ok kSome_21.down 4 (by decide))
  have he4 : LvlBatchOk spec21 4 19 l21_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s21_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec21 h 1 19 [2, 3, 4] false true) h1_21_1_19_eq.down).trans (runC2TailHalfH1_eq spec21 (rowsForMod 8) 1 19 [2, 3, 4] false true))) (s21_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec21 h 1 19 [2, 3, 4] true false) h1_21_1_19_eq.down).trans (runC2TailHalfH1_eq spec21 (rowsForMod 8) 1 19 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_21.down 5 (by decide)) (all_get_ok kSome_21.down 6 (by decide))
  have he5 : LvlBatchOk spec21 5 18 l21_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s21_567_eq.down (all_get_ok kSome_21.down 7 (by decide))
  have he6 : LvlBatchOk spec21 6 18 l21_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s21_567_eq.down (all_get_ok kSome_21.down 8 (by decide))
  have he7 : LvlBatchOk spec21 7 18 l21_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s21_567_eq.down (all_get_ok kSome_21.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec21) hsv (by decide) (by decide) wheel_W9_21
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 12 at hc
  by_cases h0 : c < 2
  · exact ⟨0, 2, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_21_g0.down))⟩
  by_cases h2 : c < 4
  · exact ⟨2, 2, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_21_g1.down))⟩
  by_cases h4 : c < 6
  · exact ⟨4, 2, by omega, h4, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs16_eq.down k_chk_21_g2.down))⟩
  by_cases h6 : c < 8
  · exact ⟨6, 2, by omega, h6, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_21_g0.down))⟩
  by_cases h8 : c < 10
  · exact ⟨8, 2, by omega, h8, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_21_g1.down))⟩
  exact ⟨10, 2, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs16_eq.down k_chk_21_g2.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_15 : ∀ a x : ℕ, a < 15 → a.Coprime 15 → XLO ≤ x → x ≤ XHI →
    |psiMod x 15 a - (x : ℝ) / ((15 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 9 (by decide)
  have hsv : SpecValid spec15 := specValid_of_idx 9 (by decide)
  have he1 : LvlBatchOk spec15 1 18 l15_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (s15_23_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec15 h 0 18 [2, 3] false true) h1_15_0_18_eq.down).trans (runC2TailHalfH1_eq spec15 (rowsForMod 9) 0 18 [2, 3] false true))) (all_get_ok kSome_15.down 0 (by decide))
  have he2 : LvlBatchOk spec15 2 18 l15_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s15_23_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec15 h 0 18 [2, 3] false true) h1_15_0_18_eq.down).trans (runC2TailHalfH1_eq spec15 (rowsForMod 9) 0 18 [2, 3] false true))) (s15_23_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec15 h 0 18 [2, 3] true false) h1_15_0_18_eq.down).trans (runC2TailHalfH1_eq spec15 (rowsForMod 9) 0 18 [2, 3] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_15.down 1 (by decide)) (all_get_ok kSome_15.down 2 (by decide))
  have he3 : LvlBatchOk spec15 3 18 l15_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s15_23_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec15 h 0 18 [2, 3] false true) h1_15_0_18_eq.down).trans (runC2TailHalfH1_eq spec15 (rowsForMod 9) 0 18 [2, 3] false true))) (s15_23_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec15 h 0 18 [2, 3] true false) h1_15_0_18_eq.down).trans (runC2TailHalfH1_eq spec15 (rowsForMod 9) 0 18 [2, 3] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_15.down 3 (by decide)) (all_get_ok kSome_15.down 4 (by decide))
  have he4 : LvlBatchOk spec15 4 18 l15_4 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl <;> decide) (fun h => by cases h) s15_4_eq.down (all_get_ok kSome_15.down 5 (by decide))
  have he5 : LvlBatchOk spec15 5 17 l15_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s15_567_eq.down (all_get_ok kSome_15.down 6 (by decide))
  have he6 : LvlBatchOk spec15 6 17 l15_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s15_567_eq.down (all_get_ok kSome_15.down 7 (by decide))
  have he7 : LvlBatchOk spec15 7 17 l15_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s15_567_eq.down (all_get_ok kSome_15.down 8 (by decide))
  refine verifyModAuto_sound (sp := spec15) hsv (by decide) (by decide) wheel_W9_15
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 8 at hc
  by_cases h0 : c < 1
  · exact ⟨0, 1, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g0.down))⟩
  by_cases h1 : c < 2
  · exact ⟨1, 1, by omega, h1, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g1.down))⟩
  by_cases h2 : c < 3
  · exact ⟨2, 1, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g2.down))⟩
  by_cases h3 : c < 4
  · exact ⟨3, 1, by omega, h3, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g3.down))⟩
  by_cases h4 : c < 5
  · exact ⟨4, 1, by omega, h4, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g0.down))⟩
  by_cases h5 : c < 6
  · exact ⟨5, 1, by omega, h5, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g1.down))⟩
  by_cases h6 : c < 7
  · exact ⟨6, 1, by omega, h6, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g2.down))⟩
  exact ⟨7, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_15_g3.down))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bound_9 : ∀ a x : ℕ, a < 9 → a.Coprime 9 → XLO ≤ x → x ≤ XHI →
    |psiMod x 9 a - (x : ℝ) / ((9 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨_, hmono, hmods⟩ := allRows234_sound
  obtain ⟨hlen, hrows⟩ := hmods 10 (by decide)
  have hsv : SpecValid spec9 := specValid_of_idx 10 (by decide)
  have he1 : LvlBatchOk spec9 1 18 l9_1 := lvlBatchOk_of_c2tailHalf_k1 hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (s9_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec9 h 0 18 [2, 3, 4] false true) h1_9_0_18_eq.down).trans (runC2TailHalfH1_eq spec9 (rowsForMod 10) 0 18 [2, 3, 4] false true))) (all_get_ok kSome_9.down 0 (by decide))
  have he2 : LvlBatchOk spec9 2 18 l9_2 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s9_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec9 h 0 18 [2, 3, 4] false true) h1_9_0_18_eq.down).trans (runC2TailHalfH1_eq spec9 (rowsForMod 10) 0 18 [2, 3, 4] false true))) (s9_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec9 h 0 18 [2, 3, 4] true false) h1_9_0_18_eq.down).trans (runC2TailHalfH1_eq spec9 (rowsForMod 10) 0 18 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_9.down 1 (by decide)) (all_get_ok kSome_9.down 2 (by decide))
  have he3 : LvlBatchOk spec9 3 18 l9_3 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s9_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec9 h 0 18 [2, 3, 4] false true) h1_9_0_18_eq.down).trans (runC2TailHalfH1_eq spec9 (rowsForMod 10) 0 18 [2, 3, 4] false true))) (s9_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec9 h 0 18 [2, 3, 4] true false) h1_9_0_18_eq.down).trans (runC2TailHalfH1_eq spec9 (rowsForMod 10) 0 18 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_9.down 3 (by decide)) (all_get_ok kSome_9.down 4 (by decide))
  have he4 : LvlBatchOk spec9 4 18 l9_4 := lvlBatchOk_of_c2tailHalf hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun _ => by decide) (fun h => by cases h) (s9_234_ev_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec9 h 0 18 [2, 3, 4] false true) h1_9_0_18_eq.down).trans (runC2TailHalfH1_eq spec9 (rowsForMod 10) 0 18 [2, 3, 4] false true))) (s9_234_od_eq.down.trans ((congrArg (fun h => runC2TailHalfH1 spec9 h 0 18 [2, 3, 4] true false) h1_9_0_18_eq.down).trans (runC2TailHalfH1_eq spec9 (rowsForMod 10) 0 18 [2, 3, 4] true false))) (by decide) (by decide) (by decide) (by decide) (all_get_ok kSome_9.down 5 (by decide)) (all_get_ok kSome_9.down 6 (by decide))
  have he5 : LvlBatchOk spec9 5 17 l9_5 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s9_567_eq.down (all_get_ok kSome_9.down 7 (by decide))
  have he6 : LvlBatchOk spec9 6 17 l9_6 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s9_567_eq.down (all_get_ok kSome_9.down 8 (by decide))
  have he7 : LvlBatchOk spec9 7 17 l9_7 := lvlBatchOk_of_tail hsv (by decide) hmono hlen hrows hub_all (by decide) (by decide) (by decide) (by decide) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide) (fun h => by cases h) s9_567_eq.down (all_get_ok kSome_9.down 9 (by decide))
  refine verifyModAuto_sound (sp := spec9) hsv (by decide) (by decide) wheel_W9_9
    (fun k hk1 hk2 => by interval_cases k <;> decide)
    hLogD_eq he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
  change c < 6 at hc
  by_cases h0 : c < 1
  · exact ⟨0, 1, by omega, h0, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_9_g0.down))⟩
  by_cases h1 : c < 2
  · exact ⟨1, 1, by omega, h1, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_9_g1.down))⟩
  by_cases h2 : c < 3
  · exact ⟨2, 1, by omega, h2, (checkClassPairAuto_fst (checkClassPairAuto_of_opt kcs8_eq.down k_chk_9_g2.down))⟩
  by_cases h3 : c < 4
  · exact ⟨3, 1, by omega, h3, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_9_g0.down))⟩
  by_cases h4 : c < 5
  · exact ⟨4, 1, by omega, h4, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_9_g1.down))⟩
  exact ⟨5, 1, by omega, by omega, (checkClassPairAuto_snd (checkClassPairAuto_of_opt kcs8_eq.down k_chk_9_g2.down))⟩

end Certs
end EvenEightA524

theorem Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite :
  ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 := by
  intro q a x h3 h52 hodd hnp ha hcop hxlo hxhi
  have hlo : EvenEightA524.XLO ≤ x := by simpa [EvenEightA524.XLO] using hxlo
  have hhi : x ≤ EvenEightA524.XHI := by simpa [EvenEightA524.XHI] using hxhi
  have hsum : (∑ k ∈ Finset.range (x + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) = EvenEightA524.psiMod x q a := rfl
  rw [hsum]
  rcases EvenEightA524.oddComp_cases h3 h52 hodd hnp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvenEightA524.Certs.bound_9 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_15 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_21 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_25 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_27 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_33 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_35 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_39 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_45 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_49 a x ha hcop hlo hhi
  · exact EvenEightA524.Certs.bound_51 a x ha hcop hlo hhi
