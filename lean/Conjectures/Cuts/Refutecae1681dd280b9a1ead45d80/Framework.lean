import Mathlib

/-
Binary row cylinders, contexts, labels, and the hypotheses used at each stage.
-/

section

namespace E611

abbrev Bits (H : ℕ) := Fin H → Bool

def Agree {H : ℕ} (h : ℕ) (x y : Bits H) : Prop :=
  ∀ i : Fin H, i.val < h → x i = y i

noncomputable def cyl {H : ℕ} (h : ℕ) (x : Bits H) : Finset (Bits H) := by
  classical
  exact Finset.univ.filter (Agree h x)

def Preserves {H : ℕ} (f : Equiv.Perm (Bits H)) : Prop :=
  ∀ (h : ℕ) (x y : Bits H), Agree h x y ↔ Agree h (f x) (f y)

abbrev Sheet := Fin 32

abbrev Row (H : ℕ) := Sheet × Bits H

abbrev Node (H : ℕ) := Sheet × Finset (Bits H)

def Valid {H : ℕ} (x : Node H) : Prop :=
  ∃ (h : ℕ) (_ : h ≤ H) (a : Bits H), x.2 = cyl h a

def rows {H : ℕ} (x : Node H) : Finset (Row H) := {x.1} ×ˢ x.2

def proj {H d : ℕ} (p : Fin d → Equiv.Perm (Bits H)) (i : Fin d) (x : Node H) :
    Finset (Bits H) := x.2.image (p i)

def Expands {H d : ℕ} (p : Fin d → Equiv.Perm (Bits H)) : Prop :=
  ∀ (S : Finset (Bits H)), min (2^H) (128 * S.card) ≤
    2 * (Finset.univ.biUnion fun i => S.image (p i)).card

def HasExpander : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ H : ℕ, ∃ p : Fin d → Equiv.Perm (Bits H),
    (∀ i, Preserves (p i)) ∧ Expands p

def HasPacking : Prop :=
  ∀ {H d : ℕ} (p : Fin d → Equiv.Perm (Bits H)), (∀ i, Preserves (p i)) →
    Expands p → ∀ (S : Finset (Node H)), (∀ x ∈ S, Valid x) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (rows x) (rows y)) →
    16 * (S.biUnion rows).card ≤ 2^H →
    ∃ f : Node H → Fin d, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Disjoint (proj p (f x) x) (proj p (f y) y)

end E611

end

section

open Finset
namespace E611

variable {H h k : ℕ} {x y z : Bits H} {f : Equiv.Perm (Bits H)}

@[simp] theorem mem_cyl : y ∈ cyl h x ↔ Agree h x y := by
  classical
  simp [cyl]

theorem Agree.refl (h : ℕ) (x : Bits H) : Agree h x x := fun _ _ => rfl

theorem Agree.symm (a : Agree h x y) : Agree h y x := fun i hi => (a i hi).symm

theorem Agree.trans (a : Agree h x y) (b : Agree h y z) : Agree h x z :=
  fun i hi => (a i hi).trans (b i hi)

theorem Agree.mono (a : Agree k x y) (hk : h ≤ k) : Agree h x y :=
  fun i hi => a i (lt_of_lt_of_le hi hk)

@[simp] theorem mem_cyl_self (h : ℕ) (x : Bits H) : x ∈ cyl h x :=
  mem_cyl.mpr (Agree.refl h x)

theorem cyl_eq (a : y ∈ cyl h x) : cyl h x = cyl h y := by
  have b := mem_cyl.mp a
  ext z
  rw [mem_cyl, mem_cyl]
  exact ⟨fun c => b.symm.trans c, fun c => b.trans c⟩

theorem cyl_sub (hk : h ≤ k) (a : y ∈ cyl h x) : cyl k y ⊆ cyl h x := by
  intro z hz
  exact mem_cyl.mpr ((mem_cyl.mp a).trans ((mem_cyl.mp hz).mono hk))

theorem cyl_laminar (hk : h ≤ k) (a : ¬Disjoint (cyl h x) (cyl k y)) : cyl k y ⊆ cyl h x := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp a
  rw [cyl_eq hz']
  exact cyl_sub hk hz

theorem Preserves.image_cyl (a : Preserves f) (h : ℕ) (x : Bits H) :
    (cyl h x).image f = cyl h (f x) := by
  ext y
  rw [mem_image, mem_cyl]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (a h x z).mp (mem_cyl.mp hz)
  · intro b
    exact ⟨f.symm y, mem_cyl.mpr ((a h x _).mpr (by simpa using b)), f.apply_symm_apply y⟩

theorem Preserves.symm (a : Preserves f) : Preserves f.symm := by
  intro h x y
  simpa using (a h (f.symm x) (f.symm y)).symm

theorem cyl_card (hH : h ≤ H) (x : Bits H) : (cyl h x).card = 2^(H-h) := by
  let fill : Bits (H-h) → Bits H :=
    fun v i => if a : i.val < h then x i else v ⟨i.val-h, by omega⟩
  have hfill (v : Bits (H-h)) : fill v ∈ cyl h x := by
    rw [mem_cyl]
    intro i hi
    simp [fill, hi]
  have htail (v : Bits (H-h)) (i : Fin (H-h)) :
      fill v ⟨i.val + h, by omega⟩ = v i := by
    have hn : ¬i.val + h < h := by omega
    simp [fill, hn]
  have hinj : Function.Injective fill := by
    intro v w e
    ext i
    rw [← htail v i, e, htail]
  have he : cyl h x = univ.image fill := by
    ext y
    rw [mem_image]
    constructor
    · intro hy
      let v : Bits (H-h) := fun i => y ⟨i.val+h, by omega⟩
      refine ⟨v, mem_univ _, ?_⟩
      funext i
      dsimp [fill]
      split
      · exact mem_cyl.mp hy i ‹_›
      · dsimp [v]
        congr 2
        omega
    · rintro ⟨v, _, rfl⟩
      exact hfill v
  rw [he, card_image_of_injective _ hinj, card_univ]
  simp [Bits]

@[simp] theorem card_bits (H : ℕ) : Fintype.card (Bits H) = 2^H := by
  simp [Bits]

@[simp] theorem mem_rows {n : Node H} {r : Row H} :
    r ∈ rows n ↔ r.1 = n.1 ∧ r.2 ∈ n.2 := by
  exact mem_product.trans (and_congr_left' mem_singleton)

@[simp] theorem rows_card (n : Node H) : (rows n).card = n.2.card := by
  simp [rows]

theorem Valid.nonempty {n : Node H} (a : Valid n) : n.2.Nonempty := by
  obtain ⟨h, _, x, e⟩ := a
  rw [e]
  exact ⟨x,mem_cyl_self _ _⟩

end E611

end

section

open Finset

namespace E611

noncomputable def score {A Z : Type} (o : A → Finset Z) (w : Z → ℝ) (a : A) : ℝ :=
  ∑ z ∈ o a, w z

noncomputable def offerMean {A Z : Type} [Fintype A] (o : A → Finset Z) (z : Z) : ℝ := by
  classical
  exact univ.expect fun a => if z ∈ o a then 1 else 0

def Moments {A Z : Type} [Fintype A] [Fintype Z] (o : A → Finset Z)
    (mu : Z → ℝ) (p : Finset Z → ℝ) (w : Finset Z → Z → ℝ) : Prop :=
  (∀ z, offerMean o z = mu z) ∧
  (∀ F z, 0 ≤ w F z ∧ w F z ≤ 1) ∧ (∀ F z, z ∉ F → w F z = 0) ∧
  (∀ F, univ.expect (score o (w F)) = p F / 6) ∧
  (∀ F, (univ.expect fun a => (score o (w F) a)^2) ≤ 4 * (p F / 6))

noncomputable def countOffers {A Z : Type} {M : ℕ} (o : A → Finset Z)
    (s : Fin M → A) (z : Z) : ℕ := by
  classical
  exact (univ.filter fun i => z ∈ o (s i)).card

def HasSampler : Prop :=
  ∀ (K β : ℝ), 0 < K → 0 < β → ∃ L : ℕ, 0 < L ∧
    ∀ (N : ℕ), 0 < N → ∀ (A Z : Type) [Fintype A] [Nonempty A] [Fintype Z]
      (o : A → Finset Z) (mu : Z → ℝ) (p : Finset Z → ℝ) (w : Finset Z → Z → ℝ),
      Moments o mu p w → (Fintype.card Z : ℝ) ≤ K * N →
      (∑ z, Real.sqrt (mu z)) ≤ K * Real.sqrt N →
      ∃ s : Fin (L*N) → A,
        (∑ z, |(countOffers o s z : ℝ) - (L:ℝ) * N * mu z|) ≤ β * L * N / 100 ∧
        ∀ F : Finset Z, β ≤ p F → ∀ T : Finset (Fin (L*N)), T.card ≤ N →
          (4/5 : ℝ) * L * N * (p F / 6) ≤ ∑ i ∈ univ \ T, score o (w F) (s i)

end E611

end

section

open Finset
namespace E611

abbrev Kind (d : ℕ) := Sheet × Fin d × Bool

def unitSize (J i : ℕ) : ℕ := 4^(J+i)

def height (J m : ℕ) : ℕ := 2 * unitSize J m - 1

abbrev Exit (J : ℕ) {m : ℕ} (i : Fin m) := Fin (unitSize J i.val)
abbrev Pos (J : ℕ) {m : ℕ} (i : Fin m) := Fin (6 * unitSize J i.val)
abbrev Slot (J m : ℕ) := Σ i : Fin m, Exit J i
abbrev Index (J m : ℕ) := Σ i : Fin m, Pos J i

def dep (J : ℕ) {m : ℕ} (i : Fin m) (h : Pos J i) : ℕ :=
  if h.val < 3 * unitSize J i.val then unitSize J i.val + h.val
  else height J m - (h.val - 2 * unitSize J i.val)

noncomputable def small (J i : ℕ) : ℝ := (2 * ((J:ℝ) + i) + 1) / 2^(10 * (J+i))

abbrev Ctx {m : ℕ} (L : Fin m → Type) := ∀ i, L i
abbrev Path (J : ℕ) {m : ℕ} (L : Fin m → Type) := Bits (height J m) × Ctx L
abbrev Master (J : ℕ) {m : ℕ} (L : Fin m → Type) :=
  Path J L × (Fin m → Bits (height J m))

def Key {m : ℕ} {L : Fin m → Type} (i : Fin m) (c e : Ctx L) : Prop :=
  ∀ j : Fin m, j.val ≤ i.val+1 → c j = e j

def Same {J m : ℕ} {L : Fin m → Type} (i : Fin m) (h : Pos J i)
    (x y : Path J L) : Prop :=
  Agree (dep J i h) x.1 y.1 ∧ Key i x.2 y.2

def Earlier {J m : ℕ} {L : Fin m → Type} (i : Fin m) (x y : Master J L) : Prop :=
  Agree (unitSize J (i.val+1)) x.1.1 y.1.1 ∧ Key i x.1.2 y.1.2 ∧ x.2 i = y.2 i

structure Device (J m d : ℕ) (L : Fin m → Type) where
  turn : Kind d → (i : Fin m) → Exit J i → Equiv.Perm (Master J L)
  slice : (i : Fin m) → L i → Finset (Bits (height J m))
  block : Kind d → Master J L → (i : Fin m) → Finset (L i)
  slice_card : ∀ i l, ((slice i l).card : ℝ) ≤ small J i.val * 2^height J m
  slice_whole : ∀ (i : Fin m) l x y, x ∈ slice i l →
    Agree (unitSize J i.val) x y → y ∈ slice i l
  block_card : ∀ t x i, (block t x i).card ≤ 2 * unitSize J i.val
  block_diff : ∀ t u x y i, t ≠ u → block t x i ≠ block u y i
  block_unique : ∀ t u x y i a b,
    a ∈ block t x i → a ∈ block u y i → b ∈ block t x i → b ∈ block u y i →
    a ≠ b → block t x i = block u y i
  stay_mem : ∀ t x i, x.1.2 i ∈ block t x i
  turn_mem : ∀ t x i r, (turn t i r x).1.2 i ∈ block t x i
  turn_ne : ∀ t x i r, (turn t i r x).1.2 i ≠ x.1.2 i
  turn_inj : ∀ t x i, Function.Injective fun r => (turn t i r x).1.2 i
  turn_else : ∀ t x i r j, j ≠ i → (turn t i r x).1.2 j = x.1.2 j
  avoid : ∀ t x i r j, j ≤ i → ∀ a ∈ block t x j,
    a ≠ (turn t i r x).1.2 j → (turn t i r x).1.1 ∈ slice j a
  preserve : ∀ t x i r j, j.val+2 ≤ i.val → Earlier j (turn t i r x) x
  determined : ∀ t i r x y, Earlier i x y →
    (turn t i r x).1.1 = (turn t i r y).1.1 ∧
    Key i (turn t i r x).1.2 (turn t i r y).1.2

def HasDevice : Prop :=
  ∀ d : ℕ, ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ m : ℕ,
    ∃ (L : Fin m → Type) (_ : ∀ i, Fintype (L i)) (_ : ∀ i, Nonempty (L i)),
      Nonempty (Device J m d L) ∧
      ∀ i : Fin m, (∏ j ∈ univ.filter (fun j : Fin m => j.val ≤ i.val+1),
        Nat.card (L j)) ≤ 2^(unitSize J i.val / 2)

end E611

end

section

open Finset
namespace E611

variable {J m d : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]

noncomputable def box (i : Fin m) (h : Pos J i) (q : Path J L) : Finset (Path J L) := by
  classical
  exact univ.filter (Same i h q)

def Cell (J : ℕ) {m : ℕ} (L : Fin m → Type) [∀ i, Fintype (L i)] :=
  {z : Index J m × Finset (Path J L) // ∃ q, z.2 = box z.1.1 z.1.2 q}

noncomputable instance cellFinite : Fintype (Cell J L) := by
  classical
  unfold Cell
  infer_instance

noncomputable def here (i : Fin m) (h : Pos J i) (q : Path J L) : Cell J L :=
  ⟨(⟨i,h⟩, box i h q), q, rfl⟩

def Cell.ind (z : Cell J L) : Index J m := z.val.1
def Cell.via (z : Cell J L) : Finset (Path J L) := z.val.2

@[simp] theorem here_via (i : Fin m) (h : Pos J i) (q : Path J L) :
    (here i h q).via = box i h q := rfl

@[simp] theorem here_ind (i : Fin m) (h : Pos J i) (q : Path J L) :
    (here i h q).ind = ⟨i,h⟩ := rfl

@[simp] theorem mem_box {i : Fin m} {h : Pos J i} {q p : Path J L} :
    p ∈ box i h q ↔ Same i h q p := by
  classical
  simp [box]

noncomputable def visits (F : Finset (Cell J L)) : Finset (Path J L) := by
  classical
  exact F.biUnion Cell.via

noncomputable def hit (F : Finset (Cell J L)) : ℝ :=
  ((visits F).card : ℝ) / Fintype.card (Path J L)

noncomputable def freq (z : Cell J L) : ℝ :=
  (z.via.card : ℝ) / Fintype.card (Path J L) / 6

abbrev Draw (J m : ℕ) := ∀ s : Slot J m, Pos J s.1
abbrev Label (J : ℕ) {m : ℕ} (L : Fin m → Type) := Master J L × Draw J m

variable (D : Device J m d L)

def point (t : Kind d) (a : Label J L) (s : Slot J m) : Path J L :=
  (D.turn t s.1 s.2 a.1).1

noncomputable def own (t : Kind d) (a : Label J L) (s : Slot J m) : Cell J L :=
  here s.1 (a.2 s) (point D t a s)

noncomputable def offers (t : Kind d) (a : Label J L) : Finset (Cell J L) := by
  classical
  exact univ.image (own D t a)

noncomputable def tree (t : Kind d) (a : Label J L) (s : Slot J m) : Finset (Bits (height J m)) :=
  cyl (dep J s.1 (a.2 s)) (point D t a s).1

def AtKey (t : Kind d) (a : Label J L) (s : Slot J m) (c : Ctx L) : Prop :=
  Key s.1 (point D t a s).2 c

noncomputable def marked (c : Ctx L) : Finset (Bits (height J m)) :=
  univ.biUnion (fun i => D.slice i (c i))

noncomputable def foot (t : Kind d) (a : Label J L) : Finset (Bits (height J m)) :=
  univ.biUnion (tree D t a)

def LetterBound (J : ℕ) {m : ℕ} (L : Fin m → Type) : Prop :=
  ∀ i : Fin m, (∏ j ∈ univ.filter (fun j : Fin m => j.val ≤ i.val+1), Nat.card (L j)) ≤
    2^(unitSize J i.val / 2)

def HasWeights : Prop :=
  ∀ {J m d : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (D : Device J m d L), ∃ w : Finset (Cell J L) → Cell J L → ℝ,
    ∀ t : Kind d, Moments (offers D t) freq hit w

def HasCellCount : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {J m : ℕ} {L : Fin m → Type}
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)], LetterBound J L →
    (Fintype.card (Cell J L) : ℝ) ≤ K * (2:ℝ)^height J m ∧
    (∑ z : Cell J L, Real.sqrt (freq z)) ≤ K * Real.sqrt ((2:ℝ)^height J m) ∧
    Fintype.card (Ctx L) ≤ 2^height J m

end E611

end

section

open Finset

namespace E611

variable {J m : ℕ} {i k : Fin m} {L : Fin m → Type}

theorem unit_pos (J r : ℕ) : 0 < unitSize J r := by
  unfold unitSize
  positivity

theorem unit_step (J r : ℕ) : unitSize J (r+1) = 4 * unitSize J r := by
  unfold unitSize
  rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]

theorem unit_strict (J : ℕ) : StrictMono (unitSize J) := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [unit_step]
  have := unit_pos J r
  omega

theorem unit_mono (J : ℕ) {r s : ℕ} (a : r ≤ s) : unitSize J r ≤ unitSize J s :=
  (unit_strict J).monotone a

theorem unit_gap (J : ℕ) {r s : ℕ} (a : r < s) : 4 * unitSize J r ≤ unitSize J s := by
  rw [← unit_step]
  exact unit_mono J a

theorem unit_le_height (J m : ℕ) : unitSize J m ≤ height J m := by
  have := unit_pos J m
  unfold height
  omega

theorem dep_case (J : ℕ) (i : Fin m) (h : Pos J i) :
    (unitSize J i.val ≤ dep J i h ∧ dep J i h < 4 * unitSize J i.val) ∨
    (dep J i h ≤ height J m ∧ unitSize J i.val ≤ height J m - dep J i h ∧
       height J m - dep J i h < 4 * unitSize J i.val) := by
  have h₁ := h.isLt
  have h₂ := unit_gap J i.isLt
  have h₃ := unit_le_height J m
  unfold dep
  split
  · left; omega
  · right; omega

theorem dep_bounds (J : ℕ) (i : Fin m) (h : Pos J i) :
    unitSize J i.val ≤ dep J i h ∧ dep J i h + unitSize J i.val ≤ height J m ∧
    min (dep J i h) (height J m - dep J i h) < 4 * unitSize J i.val := by
  have h₂ := unit_gap J i.isLt
  have h₃ : height J m = 2 * unitSize J m - 1 := rfl
  rcases dep_case J i h with hs | hs <;> omega

theorem dep_min (J : ℕ) (i : Fin m) (h : Pos J i) :
    unitSize J i.val ≤ dep J i h := (dep_bounds J i h).1

theorem dep_le (J : ℕ) (i : Fin m) (h : Pos J i) : dep J i h ≤ height J m := by
  have := dep_bounds J i h
  omega

theorem dep_low (J : ℕ) (i : Fin m) (h : Pos J i) :
    dep J i h < unitSize J (i.val+1) ∨ unitSize J m ≤ dep J i h := by
  have h₁ := dep_bounds J i h
  have h₂ := unit_gap J i.isLt
  have h₃ : height J m = 2 * unitSize J m - 1 := rfl
  rw [unit_step]
  omega

theorem dep_separate (J : ℕ) (a : i < k) (u : Pos J i) (v : Pos J k) :
    dep J i u ≠ dep J k v := by
  have := dep_bounds J i u
  have := dep_bounds J k v
  have := unit_gap J (show i.val < k.val from a)
  omega

theorem dep_inj (J : ℕ) (i : Fin m) : Function.Injective (dep J i) := by
  intro u v e
  apply Fin.ext
  have h₁ := u.isLt
  have h₂ := v.isLt
  have h₃ := unit_gap J i.isLt
  have h₄ : height J m = 2 * unitSize J m - 1 := rfl
  unfold dep at e
  split at e <;> split at e <;> omega

theorem dep_unique {u : Pos J i} {v : Pos J k} (a : dep J i u = dep J k v) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact False.elim (dep_separate J h u v a)
  · exact h
  · exact False.elim (dep_separate J h v u a.symm)

theorem index_inj (J m : ℕ) :
    Function.Injective (fun a : Index J m => dep J a.1 a.2) := by
  rintro ⟨i,u⟩ ⟨k,v⟩ e
  change dep J i u = dep J k v at e
  obtain rfl := dep_unique e
  obtain rfl := dep_inj J i e
  rfl

theorem dep_complete {h : ℕ} (ha : unitSize J 0 ≤ h)
    (hb : h + unitSize J 0 ≤ height J m) :
    ∃ i : Fin m, ∃ u : Pos J i, dep J i u = h := by
  have hh : height J m = 2 * unitSize J m - 1 := rfl
  have hp := unit_pos J m
  let z := min h (height J m - h)
  have hz : z < unitSize J m := by unfold z; omega
  have h₀ : unitSize J 0 ≤ z := by unfold z; omega
  let S := (range m).filter fun i => unitSize J i ≤ z
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e] at hz; omega)
  have hn : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hm, h₀⟩⟩
  let i := S.max' hn
  obtain ⟨hi,hi'⟩ := mem_filter.mp (S.max'_mem hn)
  have hi₁ : i < m := mem_range.mp hi
  have hi₂ : z < unitSize J (i+1) := by
    by_contra! he
    have him : i+1 < m := (unit_strict J).lt_iff_lt.mp (lt_of_le_of_lt he hz)
    have hb' : i+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr him, he⟩
    exact (Nat.not_succ_le_self i) (S.le_max' (i+1) hb')
  rw [unit_step] at hi₂
  change unitSize J i ≤ z at hi'
  refine ⟨⟨i, hi₁⟩, ?_⟩
  unfold z at hi' hi₂
  by_cases hx : h < unitSize J m
  · refine ⟨⟨h-unitSize J i, by dsimp; omega⟩, ?_⟩
    simp only [dep]
    split <;> omega
  · refine ⟨⟨height J m-h + 2*unitSize J i, by dsimp; omega⟩, ?_⟩
    simp only [dep]
    split <;> omega

theorem Key.refl (i : Fin m) (x : Ctx L) : Key i x x := fun _ _ => rfl

theorem Key.symm {x y : Ctx L} (a : Key i x y) : Key i y x := fun j h => (a j h).symm

theorem Key.trans {x y z : Ctx L} (a : Key i x y) (b : Key i y z) :
    Key i x z := fun j h => (a j h).trans (b j h)

theorem Key.mono {x y : Ctx L} (a : Key k x y) (b : i ≤ k) : Key i x y :=
  fun j h => a j (h.trans (Nat.add_le_add_right b 1))

theorem Same.refl (i : Fin m) (h : Pos J i) (x : Path J L) : Same i h x x :=
  ⟨Agree.refl _ _, Key.refl _ _⟩

theorem Same.symm {x y : Path J L} {h : Pos J i} (a : Same i h x y) : Same i h y x :=
  ⟨a.1.symm, a.2.symm⟩

theorem Same.trans {x y z : Path J L} {h : Pos J i} (a : Same i h x y)
    (b : Same i h y z) : Same i h x z := ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem Same.mono {x y : Path J L} {u v : Pos J i} (a : Same i v x y)
    (h : dep J i u ≤ dep J i v) : Same i u x y := ⟨a.1.mono h, a.2⟩

theorem Same.earlier {x y : Path J L} {h : Pos J k} (a : Same k h x y)
    (b : i < k) (s : Fin m → Bits (height J m)) : Earlier i (x,s) (y,s) :=
  ⟨a.1.mono ((unit_mono J b).trans (dep_min J k h)), a.2.mono b.le, rfl⟩

end E611

end

section

open Finset
namespace E611

variable {J m d : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]
  {i k : Fin m} {x y : Path J L}

theorem box_eq {h : Pos J i} (a : Same i h x y) : box i h x = box i h y := by
  ext z
  rw [mem_box, mem_box]
  exact ⟨fun b => a.symm.trans b, fun b => a.trans b⟩

theorem here_eq {h : Pos J i} : here i h x = here i h y ↔ Same i h x y := by
  constructor
  · intro e
    have a : y ∈ (here i h x).via := e.symm ▸ (show y ∈ (here i h y).via from
      mem_box.mpr (Same.refl i h y))
    exact mem_box.mp a
  · intro a
    exact Subtype.ext (Prod.ext rfl (box_eq a))

theorem here_eq_of_mem {z : Cell J L} (a : x ∈ z.via) :
    here z.ind.1 z.ind.2 x = z := by
  obtain ⟨⟨⟨k,h⟩,v⟩, y, hy⟩ := z
  change v = box k h y at hy
  subst v
  exact (here_eq.mpr (mem_box.mp a)).symm

theorem Cell.exists_here (z : Cell J L) : ∃ x : Path J L, z = here z.ind.1 z.ind.2 x := by
  obtain ⟨⟨⟨i,h⟩,v⟩, y, hy⟩ := z
  change v = box i h y at hy
  subst v
  exact ⟨y, rfl⟩

theorem Cell.via_nonempty (z : Cell J L) : z.via.Nonempty := by
  obtain ⟨q,e⟩ := z.exists_here
  exact ⟨q, by rw [e, here_via, mem_box]; exact Same.refl _ _ _⟩

theorem mem_visits {F : Finset (Cell J L)} {q : Path J L} :
    q ∈ visits F ↔ ∃ z ∈ F, q ∈ z.via := by
  classical
  exact mem_biUnion

theorem mem_visits_iff {F : Finset (Cell J L)} {q : Path J L} :
    q ∈ visits F ↔ ∃ i : Fin m, ∃ h : Pos J i, here i h q ∈ F := by
  rw [mem_visits]
  constructor
  · rintro ⟨z,hz,a⟩
    exact ⟨z.ind.1, z.ind.2, (here_eq_of_mem a).symm ▸ hz⟩
  · rintro ⟨i,h,hh⟩
    exact ⟨_,hh,mem_box.mpr (Same.refl i h q)⟩

variable {D : Device J m d L} {t : Kind d} {a : Label J L} {s r : Slot J m} {c : Ctx L}

section
omit [∀ i, Fintype (L i)]

theorem point_prev (b : i < s.1) : (point D t a s).2 i = a.1.1.2 i :=
  D.turn_else _ _ _ _ _ b.ne

theorem point_other (b : i ≠ s.1) : (point D t a s).2 i = a.1.1.2 i :=
  D.turn_else _ _ _ _ _ b

theorem point_ne (D : Device J m d L) (t : Kind d) (a : Label J L) (s : Slot J m) :
    (point D t a s).2 s.1 ≠ a.1.1.2 s.1 := D.turn_ne _ _ _ _

theorem point_mem (b : i ≤ s.1) : (point D t a s).2 i ∈ D.block t a.1 i := by
  rcases b.eq_or_lt with e | e
  · subst i
    exact D.turn_mem _ _ _ _
  · rw [point_prev e]
    exact D.stay_mem _ _ _

theorem point_slot (h : s.1 = r.1) (e : (point D t a s).2 s.1 = (point D t a r).2 s.1) :
    s = r := by
  obtain ⟨i,u⟩ := s
  obtain ⟨k,v⟩ := r
  change i = k at h
  subst k
  have := D.turn_inj t a.1 i (a₁ := u) (a₂ := v) e
  subst v
  rfl

theorem key_force (b : s.1 ≤ r.1)
    (e : (point D t a s).2 s.1 = (point D t a r).2 s.1) : s = r := by
  rcases b.eq_or_lt with h | h
  · exact point_slot h e
  · rw [point_prev h] at e
    exact False.elim (point_ne _ _ _ _ e)

theorem AtKey.eq (b : AtKey D t a s c) {j : Fin m} (h : j.val ≤ s.1.val+1) :
    (point D t a s).2 j = c j := b j h

theorem AtKey.unique (b : AtKey D t a s c) (e : AtKey D t a r c) : s = r := by
  rcases le_total s.1 r.1 with h|h
  · exact key_force h ((b.eq (by omega)).trans (e.eq (by omega)).symm)
  · exact (key_force h ((e.eq (by omega)).trans (b.eq (by omega)).symm)).symm

end

theorem own_inj (D : Device J m d L) (t : Kind d) (a : Label J L) :
    Function.Injective (own D t a) := by
  intro u v e
  let q := point D t a u
  have h : q ∈ (own D t a v).via := by
    rw [← e]
    exact mem_box.mpr (Same.refl _ _ _)
  exact AtKey.unique (D := D) (t := t) (a := a) (s := u) (c := q.2)
    (Key.refl _ _) (mem_box.mp h).2

theorem mem_offers {z : Cell J L} : z ∈ offers D t a ↔ ∃ s, own D t a s = z := by
  classical
  simp [offers]

omit [∀ i, Fintype (L i)] in
theorem mem_tree {u : Bits (height J m)} : u ∈ tree D t a s ↔
    Agree (dep J s.1 (a.2 s)) (point D t a s).1 u := mem_cyl

theorem own_mem {u : Bits (height J m)} :
    (u,c) ∈ (own D t a s).via ↔ u ∈ tree D t a s ∧ AtKey D t a s c := by
  unfold own
  rw [here_via, mem_box, mem_tree]
  rfl

omit [∀ i, Fintype (L i)]

theorem tree_avoid (b : i ≤ s.1) {l : L i} (hl : l ∈ D.block t a.1 i)
    (e : l ≠ (point D t a s).2 i) : tree D t a s ⊆ D.slice i l := by
  intro x hx
  refine D.slice_whole _ _ _ _ (D.avoid _ _ _ _ i b l hl e) ?_
  exact (mem_tree.mp hx).mono ((unit_mono J b).trans (dep_min _ _ _))

theorem AtKey.other (hs : AtKey D t a s c) (h : s ≠ r) : tree D t a r ⊆ marked D c := by
  rcases le_total s.1 r.1 with h₁ | h₁
  · refine Subset.trans (tree_avoid h₁ (l := c s.1) ?_ ?_) (subset_biUnion_of_mem (fun j => D.slice j (c j)) (mem_univ s.1))
    · rw [← hs.eq (by omega)]
      exact point_mem le_rfl
    · rw [← hs.eq (by omega)]
      exact fun b => h (key_force h₁ b)
  · refine Subset.trans (tree_avoid (le_refl r.1) (l := c r.1) ?_ ?_)
      (subset_biUnion_of_mem (fun j => D.slice j (c j)) (mem_univ r.1))
    · rw [← hs.eq (by omega)]
      exact point_mem h₁
    · rw [← hs.eq (by omega)]
      exact fun b => h (key_force h₁ b.symm).symm

end E611

end

section

open Finset
namespace E611

variable {A Z : Type} {M : ℕ}

def Paired (o : Bool → A → Finset Z) (r : Bool → Fin M → A)
    (q : Z → Fin M → Fin M → Prop) : Prop :=
  (∀ z i j, q z i j → z ∈ o false (r false i) ∧ z ∈ o true (r true j)) ∧
  (∀ z i j k, q z i j → q z i k → j = k) ∧
  (∀ z i j k, q z i k → q z j k → i = j)

noncomputable def lost [Fintype Z] (q : Z → Fin M → Fin M → Prop)
    (T : Bool → Finset (Fin M)) : Finset Z := by
  classical
  exact univ.filter fun z => ¬ ∃ i j, q z i j ∧ i ∉ T false ∧ j ∉ T true

def HasCouples : Prop :=
  ∀ (K β : ℝ), 0 < K → 0 < β → ∃ L : ℕ, 0 < L ∧
    ∀ (N : ℕ), 0 < N → ∀ (A Z : Type) [Fintype A] [Nonempty A] [Fintype Z]
      (o : Bool → A → Finset Z) (mu : Z → ℝ) (p : Finset Z → ℝ) (w : Finset Z → Z → ℝ),
      (∀ b, Moments (o b) mu p w) → (Fintype.card Z : ℝ) ≤ K * N →
      (∑ z, Real.sqrt (mu z)) ≤ K * Real.sqrt N →
      ∃ (r : Bool → Fin (L*N) → A) (q : Z → Fin (L*N) → Fin (L*N) → Prop),
        Paired o r q ∧ ∀ T : Bool → Finset (Fin (L*N)), (∀ b, (T b).card ≤ N) → p (lost q T) < β

end E611

end

section

namespace E611

def Friendly {V : Type} (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, R x y

def ClosedFamily {V : Type} (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x, (∀ y ∈ S, R x y) → x ∈ S

def HasExamples : Prop :=
  ∃ B K : ℕ, 0 < B ∧ 0 < K ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    ∃ (V : Type) (_ : Fintype V) (R : V → V → Prop),
      N ≤ Nat.card V ∧ Nat.card V ≤ B*N ∧
      (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧
      (∀ S : Finset V, Friendly R S → ClosedFamily R S → N ≤ S.card) ∧
      (∀ T : Finset V, K * T.card ≤ N →
        ∃ S : Finset V, Friendly R S ∧ ∀ x ∈ T, ∃ y ∈ S, ¬ R x y)

end E611

end

section

namespace E611

structure Board (H : ℕ) (V U : Type) where
  ok : V → V → Prop
  host : V → Finset (Row H)
  lit : U → V → Row H → Prop

def Board.Usable {H : ℕ} {V U : Type} (b : Board H V U) (K : ℕ) : Prop :=
  (∀ x, b.ok x x) ∧ (∀ x y, b.ok x y → b.ok y x) ∧
  (∀ k x r, b.lit k x r → r ∈ b.host x) ∧
  (∀ S : Finset V, Friendly b.ok S → (S.biUnion b.host).card ≤ 16 * 2^H) ∧
  ∀ (n : ℕ), K*n ≤ 2^H → ∀ X : Finset V, X.card ≤ n → ∀ Y : Finset U, Y.card ≤ n →
    ∃ k : U, k ∉ Y ∧ ∀ W : Finset (Row H), W.card ≤ 2*n →
      ∃ S : Finset V, Friendly b.ok S ∧ Disjoint S X ∧
        (∀ x ∈ S, ∃ r, b.lit k x r) ∧ W ⊆ S.biUnion b.host ∧
        ∀ r ∈ W, ∀ z, b.lit k z r → (∀ x ∈ S, b.ok z x) → z ∈ S

def HasBoards : Prop :=
  ∃ B K : ℕ, 0 < B ∧ 0 < K ∧ ∀ M : ℕ, ∃ H : ℕ, M ≤ 2^H ∧
    ∃ (V U : Type) (_ : Fintype V) (_ : Fintype U) (b : Board H V U),
      Nat.card V + Nat.card U ≤ B * 2^H ∧ b.Usable K

end E611

end

section

namespace E611

def Mid {H : ℕ} (A : ℕ) (x : Node H) : Prop :=
  ∃ h : ℕ, A ≤ h ∧ h + A ≤ H ∧ ∃ y, x.2 = cyl h y

def Tip {H : ℕ} (x : Node H) : Prop := ∃ y, x.2 = {y}

def HasPromotion : Prop :=
  ∀ {H A : ℕ}, 0 < A → 2*A ≤ H → ∀ (W U Y : Finset (Row H)),
    U.card < 2^(H-A) →
    ∃ S : Finset (Node H), (∀ x ∈ S, Valid x ∧ (Mid A x ∨ Tip x)) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (rows x) (rows y)) ∧
      W ⊆ S.biUnion rows ∧
      (S.biUnion rows).card ≤ W.card + 2*U.card + 2^A * Y.card ∧
      (∀ x ∈ S, ∀ y, Mid A y → rows y ⊆ U → ¬ rows x ⊆ rows y) ∧
      (∀ x ∈ S, Tip x → Disjoint (rows x) Y)

end E611

end

section

namespace E611

def SafeUse : Prop :=
  ∀ {J m d : ℕ} {L : Fin m → Type} (D : Device J m d L)
    {t u : Kind d} {a b : Label J L} {s r s' r' : Slot J m} {c c' : Ctx L},
    t ≠ u → AtKey D t a s c → AtKey D u b r c →
    AtKey D t a s' c' → AtKey D u b r' c' →
    (s.1 = r.1 → s = s' ∧ r = r') ∧
    ∀ (f g : Equiv.Perm (Bits (height J m))), Preserves f → Preserves g →
      (unitSize J m ≤ dep J s.1 (a.2 s) →
        Disjoint ((tree D t a s).image f) ((marked D c).image g)) →
      (unitSize J m ≤ dep J r.1 (b.2 r) →
        Disjoint ((tree D u b r).image g) ((marked D c).image f)) →
      Disjoint ((tree D t a s).image f) ((tree D u b r).image g) →
      Disjoint ((tree D t a s').image f) ((tree D u b r').image g)

end E611

end

section

open Finset
open scoped Classical
noncomputable section

namespace E611

abbrev Dir (d : ℕ) := Sheet × Fin d
abbrev Ticket (H M : ℕ) := Bits H ⊕ Fin M
abbrev Token (H d M : ℕ) := Kind d × Ticket H M

def shade {d : ℕ} (e : Dir d) (b : Bool) : Kind d := (e.1, e.2, b)

variable {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]
  {D : Device J m d L}

structure Catalog (D : Device J m d L) (M : ℕ) where
  draw : Kind d → Fin M → Label J L
  link : Dir d → Cell J L → Fin M → Fin M → Prop
  legal : ∀ e, Paired (fun b => offers D (shade e b)) (fun b => draw (shade e b)) (link e)

namespace Catalog

variable (P : Catalog D M)

def showAt (c : Ctx L) (z : Token (height J m) d M) (x : Finset (Bits (height J m))) : Prop :=
  match z.2 with
  | .inl y => x = {y}
  | .inr i => ∃ s, AtKey D z.1 (P.draw z.1 i) s c ∧ x = tree D z.1 (P.draw z.1 i) s

def paint (z : Token (height J m) d M) : Finset (Bits (height J m)) :=
  match z.2 with
  | .inl y => {y}
  | .inr i => foot D z.1 (P.draw z.1 i)

def host (z : Token (height J m) d M) := rows (H := height J m) (z.1.1,P.paint z)

def lights (c : Ctx L) (z : Token (height J m) d M) (r : Row (height J m)) : Prop :=
  ∃ x, P.showAt c z x ∧ r ∈ rows (z.1.1,x)

def linked (c : Ctx L) (e : Dir d) (v w : Ticket (height J m) M) : Prop :=
  match v,w with
  | .inl x, .inl y => x = y
  | .inr i, .inr j => ∃ z, P.link e z i j ∧ ∃ x, (x,c) ∈ z.via
  | _,_ => False

def bond (c : Ctx L) (z w : Token (height J m) d M) : Prop :=
  ∃ e v r, P.linked c e v r ∧
    ((z = (shade e false,v) ∧ w = (shade e true,r)) ∨
     (w = (shade e false,v) ∧ z = (shade e true,r)))

def ok (p : Fin d → Equiv.Perm (Bits (height J m))) (z w : Token (height J m) d M) : Prop :=
  z.1 = w.1 ∨
  (∃ c x y, P.showAt c z x ∧ P.showAt c w y) ∧
  ∀ c x y, P.showAt c z x → P.showAt c w y → P.bond c z w ∨
    (Disjoint (rows (H := height J m) (z.1.1,x)) (rows (w.1.1,y)) ∧
     Disjoint (x.image (p z.1.2.1)) (y.image (p w.1.2.1)))

def board {U : Type} (p : Fin d → Equiv.Perm (Bits (height J m))) (ctrl : U → Ctx L) :
    Board (height J m) (Token (height J m) d M) U where
  ok := P.ok p
  host := P.host
  lit k := P.lights (ctrl k)

def excluded (X : Finset (Token (height J m) d M)) (e : Dir d) (b : Bool) : Finset (Fin M) :=
  univ.filter fun i => (shade e b, Sum.inr i) ∈ X

def missing (X : Finset (Token (height J m) d M)) (e : Dir d) :=
  lost (P.link e) (excluded X e)

def available (X : Finset (Token (height J m) d M)) (c : Ctx L)
    (x : Node (height J m)) (i : Fin d) : Prop :=
  ∃ v w, P.linked c (x.1,i) v w ∧
    (shade (x.1,i) false,v) ∉ X ∧ (shade (x.1,i) true,w) ∉ X ∧
    P.showAt c (shade (x.1,i) false,v) x.2 ∧ P.showAt c (shade (x.1,i) true,w) x.2

def reliable (β : ℝ) : Prop :=
  ∀ e, ∀ T : Bool → Finset (Fin M), (∀ b, (T b).card ≤ 2^height J m) →
    hit (lost (P.link e) T) < β

def patch (X : Finset (Token (height J m) d M)) (c : Ctx L) :
    Finset (Row (height J m)) :=
  univ.filter fun r => ∃ i, (r.2,c) ∈ visits (P.missing X (r.1,i))

def holes (X : Finset (Token (height J m) d M)) : Finset (Row (height J m)) :=
  univ.filter fun r => ∃ (i : Fin d) (b : Bool), (shade (r.1,i) b,Sum.inl r.2) ∈ X

end Catalog

def Away {H : ℕ} (p : Fin d → Equiv.Perm (Bits H)) (E : Finset (Bits H)) (x : Node H) : Prop :=
  Disjoint x.2 E ∧ ∀ i j, Disjoint (x.2.image (p i)) (E.image (p j))

def Clean (D : Device J m d L) (p : Fin d → Equiv.Perm (Bits (height J m))) (c : Ctx L)
    (x : Node (height J m)) : Prop :=
  ∀ h a, x.2 = cyl h a → h ≤ height J m → unitSize J m ≤ h → Away p (marked D c) x

def HasSelection : Prop :=
  ∀ {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)] {D : Device J m d L}
    (P : Catalog D M) (p : Fin d → Equiv.Perm (Bits (height J m))),
    (∀ i, Preserves (p i)) → ∀ (X : Finset (Token (height J m) d M))
      (c : Ctx L) (S : Finset (Node (height J m))) (f : Node (height J m) → Fin d),
    (∀ x ∈ S, Clean D p c x) →
    (∀ x ∈ S, Valid x) →
    (∀ x ∈ S, P.available X c x (f x)) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (rows x) (rows y)) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (proj p (f x) x) (proj p (f y) y)) →
    ∃ R : Finset (Token (height J m) d M), Friendly (P.ok p) R ∧ Disjoint R X ∧
      (∀ z ∈ R, ∃ r, P.lights c z r) ∧ S.biUnion rows ⊆ R.biUnion P.host ∧
      ∀ r ∈ S.biUnion rows, ∀ z, P.lights c z r → (∀ y ∈ R, P.ok p z y) → z ∈ R

end E611
end

end

section

open Finset
open scoped Classical
namespace E611

variable {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]
  {D : Device J m d L} {p : Fin d → Equiv.Perm (Bits (height J m))}
  {P : Catalog D M} {c : Ctx L} {z w v : Token (height J m) d M}
  {x : Finset (Bits (height J m))} {r : Row (height J m)}

theorem shade_inj {a b : Dir d} {u v : Bool} (h : shade a u = shade b v) :
    a = b ∧ u = v := by
  simpa [shade,Prod.ext_iff,and_assoc] using h

namespace Catalog

theorem show_subset (h : P.showAt c z x) : x ⊆ P.paint z := by
  obtain ⟨t, y|i⟩ := z
  · change x = {y} at h
    exact h.subset
  · obtain ⟨s,_,rfl⟩ := h
    exact subset_biUnion_of_mem (tree D t (P.draw t i)) (mem_univ s)

theorem lights_host (h : P.lights c z r) : r ∈ P.host z := by
  obtain ⟨x,hx,hr⟩ := h
  obtain ⟨h₁,h₂⟩ := mem_rows.mp hr
  exact mem_rows.mpr ⟨h₁, show_subset hx h₂⟩

theorem bond_symm (h : P.bond c z w) : P.bond c w z := by
  obtain ⟨e,l,q,a,h'⟩ := h
  exact ⟨e,l,q,a,h'.symm⟩

theorem bond_color (h : P.bond c z w) : z.1.2.2 ≠ w.1.2.2 := by
  obtain ⟨e,l,q,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;> simp [shade]

theorem ok_refl (P : Catalog D M) (p : Fin d → Equiv.Perm (Bits (height J m)))
    (z : Token (height J m) d M) : P.ok p z z := Or.inl rfl

theorem ok_symm (h : P.ok p z w) : P.ok p w z := by
  rcases h with h | ⟨⟨c,x,y,hx,hy⟩,h⟩
  · exact Or.inl h.symm
  refine Or.inr ⟨⟨c,y,x,hy,hx⟩,?_⟩
  intro c x y hx hy
  exact (h c y x hy hx).imp bond_symm (fun h => ⟨h.1.symm,h.2.symm⟩)

private theorem one_offer {t : Kind d} {a : Label J L} {Z W : Cell J L}
    (hx : Z ∈ offers D t a) (hy : W ∈ offers D t a)
    (hc : ∃ x, (x,c) ∈ Z.via) (hd : ∃ y, (y,c) ∈ W.via) : Z = W := by
  obtain ⟨s,rfl⟩ := mem_offers.mp hx
  obtain ⟨r,rfl⟩ := mem_offers.mp hy
  obtain ⟨_,hs⟩ := hc
  obtain ⟨_,hr⟩ := hd
  exact congrArg _ ((own_mem.mp hs).2.unique (own_mem.mp hr).2)

theorem linked_right {e : Dir d} {u v w : Ticket (height J m) M}
    (h : P.linked c e u v) (h' : P.linked c e u w) : v = w := by
  cases u <;> cases v <;> cases w <;> simp only [linked] at h h'
  · exact congrArg _ (h.symm.trans h')
  · obtain ⟨Z,hz,zc⟩ := h
    obtain ⟨W,hw,wc⟩ := h'
    have he := one_offer ((P.legal e).1 _ _ _ hz).1 ((P.legal e).1 _ _ _ hw).1 zc wc
    subst W
    exact congrArg _ ((P.legal e).2.1 _ _ _ _ hz hw)

theorem linked_left {e : Dir d} {u v w : Ticket (height J m) M}
    (h : P.linked c e u w) (h' : P.linked c e v w) : u = v := by
  cases u <;> cases v <;> cases w <;> simp only [linked] at h h'
  · exact congrArg _ (h.trans h'.symm)
  · obtain ⟨Z,hz,zc⟩ := h
    obtain ⟨W,hw,wc⟩ := h'
    have he := one_offer ((P.legal e).1 _ _ _ hz).2 ((P.legal e).1 _ _ _ hw).2 zc wc
    subst W
    exact congrArg _ ((P.legal e).2.2 _ _ _ _ hz hw)

theorem bond_unique (h : P.bond c z w) (h' : P.bond c z v) : w = v := by
  obtain ⟨e,a,b,he,hz⟩ := h
  obtain ⟨f,a',b',hf,hz'⟩ := h'
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hz' with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
  · obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
    obtain ⟨rfl,_⟩ := shade_inj h₃
    subst a'
    rw [h₂, linked_right he hf]
  · exact (Bool.false_ne_true (shade_inj (Prod.mk.inj h₁).1).2).elim
  · exact (Ne.symm Bool.false_ne_true (shade_inj (Prod.mk.inj h₁).1).2).elim
  · obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
    obtain ⟨rfl,_⟩ := shade_inj h₃
    subst b'
    rw [h₂, linked_left he hf]

end Catalog
end E611

end

section

namespace E611

def HasAccess : Prop :=
  ∀ {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)] {D : Device J m d L}
    (P : Catalog D M) (X : Finset (Token (height J m) d M)),
    (Catalog.holes X).card ≤ X.card ∧
    ∀ (c : Ctx L) (x : Node (height J m)) (i : Fin d),
      ((Tip x ∧ Disjoint (rows x) (Catalog.holes X)) ∨
       (Mid (unitSize J 0) x ∧ ¬ rows x ⊆ P.patch X c)) → P.available X c x i

def HasControl : Prop :=
  ∀ {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    {D : Device J m d L} (P : Catalog D M), Fintype.card (Ctx L) ≤ 2^height J m →
    ∀ (R : ℕ) (β : ℝ), 0 < R → 0 < β → 4 * 32 * (d : ℝ) * R * β ≤ 1 →
    P.reliable β →
    ∃ (U : Type) (_ : Fintype U) (ctrl : U → Ctx L), Nat.card U ≤ 2 * 2^height J m ∧
      ∀ (X : Finset (Token (height J m) d M)), X.card ≤ 2^height J m →
        ∀ (Y : Finset U), 4 * Y.card ≤ 2^height J m →
          ∃ k : U, k ∉ Y ∧ R * (P.patch X (ctrl k)).card ≤ 2^height J m

end E611

end

section

namespace E611

def HasExtra : Prop :=
  ∀ {H A : ℕ}, 0 < A → 2*A ≤ H → ∀ (W U Y : Finset (Row H)),
    U.card < 2^(H-A) →
    ∃ S : Finset (Node H), (∀ x ∈ S, Valid x ∧ (Mid A x ∨ Tip x)) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (rows x) (rows y)) ∧
      W ⊆ S.biUnion rows ∧
      (S.biUnion rows).card ≤ W.card + 2*U.card + 2^A * Y.card ∧
      (∀ x ∈ S, ∀ y, Mid A y → rows y ⊆ U → ¬ rows x ⊆ rows y) ∧
      (∀ x ∈ S, Tip x → Disjoint (rows x) Y) ∧
      (∀ x ∈ S, ∀ y, Mid A y → rows y ⊆ W → rows x ⊆ rows y → (rows y).card ≤ (rows x).card)

end E611

end

section

namespace E611

def HasBan : Prop :=
  ∀ {J m d : ℕ} {L : Fin m → Type} (D : Device J m d L) (c : Ctx L),
    0 < m → ∀ p : Fin d → Equiv.Perm (Bits (height J m)), (∀ i, Preserves (p i)) →
      ∃ Z : Finset (Row (height J m)),
        Z.card ≤ 32 * (1+d*d) * (marked D c).card ∧
        ∀ x : Node (height J m),
          (∀ y, Mid (unitSize J 0) y → rows y ⊆ Z → rows x ⊆ rows y → (rows y).card ≤ (rows x).card) →
          Clean D p c x

end E611

end
