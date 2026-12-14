import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.MolsTen.MonochromeClosure : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Neighbour : Base → Grid → Grid → Prop := fun F x y => x ≠ y ∧ ∃ i, F i x = F i y
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let Walk : Base → Line → Grid → Grid → ℕ → Prop := fun F R x y n => ∃ a : ℕ → Grid, a 0 = x ∧ a n = y ∧ (∀ i ≤ n, a i ∈ R) ∧ ∀ i < n, Neighbour F (a i) (a (i+1))
  let SideThree : Base → Pool → Line → Prop := fun F E W => Pass F E W 3 ∧ Disjoint W (Box 3) ∧ (W ∩ Far F (Box 3)).card = 1 ∧ 1 ≤ (Rest E ∩ Box 3).card ∧ (Rest E ∩ Box 3).card ≤ 3
  exact (∀ F E W, SideThree F E W → ∀ x ∈ Rest E ∩ Box 3, ∀ y ∈ Rest E ∩ Box 3, ∀ n, Walk F (Rest E) x y n → Even n)) := by
  dsimp only
  intro F E W h x hx y hy n hw
  have hc := h.1.2.2.2.2.2.1
  have hnx : x ∉ W := fun h' => Finset.disjoint_left.mp h.2.1 h' (Finset.mem_inter.mp hx).2
  have hny : y ∉ W := fun h' => Finset.disjoint_left.mp h.2.1 h' (Finset.mem_inter.mp hy).2
  obtain ⟨a, rfl, rfl, hr, ha⟩ := hw
  have aux (k : ℕ) (hk : k ≤ n) : (a k ∈ W ↔ Odd k) := by
    induction k with
    | zero => simp [hnx]
    | succ k ih =>
      have hle := Nat.le_of_succ_le hk
      have e := ha k hk
      have c := hc.2 _ (hr _ hle) _ (hr _ hk) e.1 e.2
      rw [Nat.odd_add_one]
      specialize ih hle
      tauto
  exact Nat.not_odd_iff_even.mp (fun h' => hny ((aux n le_rfl).mpr h'))
