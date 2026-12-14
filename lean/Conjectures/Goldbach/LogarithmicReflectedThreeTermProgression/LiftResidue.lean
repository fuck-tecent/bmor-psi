import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LiftDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalDefs

/-! Passage from the directed integer shifts to uniform residues. -/

noncomputable section
namespace ShortAP.Lift
open Finset Directional
open scoped BigOperators

variable {q d : ℕ} [NeZero q]

private theorem rep_eq {h : ℤ} (hh : h ∈ segment q) : ((h : ZMod q).val : ℤ) = h := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (mem_Ico.mp hh).1 (mem_Ico.mp hh).2

private theorem rep_mem (z : ZMod q) : (z.val : ℤ) ∈ segment q :=
  mem_Ico.mpr ⟨by positivity, by exact_mod_cast z.val_lt⟩

private theorem delta_ne {u v : ℤ} (hu : u ∈ segment q) (hv : v ∈ segment q)
    (hne : u ≠ v) : ((u-v : ℤ) : ZMod q) ≠ 0 := by
  rw [Int.cast_sub, sub_ne_zero]
  intro h
  exact hne ((rep_eq hu).symm.trans ((congrArg (fun z : ZMod q => (z.val : ℤ)) h).trans
    (rep_eq hv)))

private theorem uniform_delta (f : ZMod q → ℝ) :
    (𝔼 u ∈ segment q, 𝔼 v ∈ segment q, f ((u-v : ℤ) : ZMod q)) = 𝔼 r, f r := by
  have hu (u : ℤ) : (𝔼 v ∈ segment q, f ((u-v : ℤ) : ZMod q)) = 𝔼 r, f r := by
    refine Eq.trans ?_ (Fintype.expect_equiv (Equiv.subLeft (u : ZMod q))
      (fun z => f ((u : ZMod q)-z)) f (fun _ => rfl))
    refine expect_nbij' (fun v => (v : ZMod q)) (fun z => (z.val : ℤ))
      (fun _ _ => mem_univ _) (fun z _ => rep_mem z) (fun _ hv => rep_eq hv) ?_ ?_
    · intro z _
      simp
    · intro v _
      rw [Int.cast_sub]
  simp only [hu, expect_const (show (segment q).Nonempty from ⟨_,rep_mem (0 : ZMod q)⟩)]

def residues (q : ℕ) (l : Vec d) : Fin d → ZMod q := fun i => (l i : ZMod q)

theorem uniform_box (f : (Fin d → ZMod q) → ℝ) :
    (𝔼 l ∈ box d q, f (residues q l)) = 𝔼 x, f x := by
  refine expect_nbij' (residues q) (fun z i => ((z i).val : ℤ))
    (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    exact Fintype.mem_piFinset.mpr fun i => rep_mem (z i)
  · intro l hl
    exact funext fun i => rep_eq (Fintype.mem_piFinset.mp hl i)
  · intro z _
    funext i
    simp [residues]

def append (x : Fin d → ZMod q) (v : ZMod q) : Fin (d+1) → ZMod q := Fin.snoc x v

private theorem uniform_append (f : (Fin (d+1) → ZMod q) → ℝ) :
    (𝔼 x : Fin d → ZMod q, 𝔼 v, f (append x v)) = 𝔼 y, f y := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (Fin.snocEquiv fun _ : Fin (d+1) => ZMod q) _ _ (fun _ => rfl)

def row1 (q : ℕ) (l : Vec d) (h : ℤ) : Fin (d+1) → ZMod q :=
  append (residues q l) (h : ZMod q)

def row2 (q : ℕ) (l : Vec d) (h k : ℤ) : Fin (d+2) → ZMod q :=
  append (row1 q l h) (k : ZMod q)

theorem uniform_one (f : (Fin (d+1) → ZMod q) → ℝ) :
    (𝔼 l ∈ box d q, 𝔼 u ∈ segment q, 𝔼 v ∈ segment q, f (row1 q l (u-v))) = 𝔼 x, f x := by
  simp only [row1]
  refine Eq.trans ?_ (uniform_append f)
  rw [← uniform_box]
  apply expect_congr rfl
  intro l _
  exact uniform_delta (fun t => f (append (residues q l) t))

theorem uniform_two (f : (Fin (d+2) → ZMod q) → ℝ) :
    (𝔼 l ∈ box d q, 𝔼 u ∈ segment q, 𝔼 v ∈ segment q, 𝔼 y ∈ segment q, 𝔼 z ∈ segment q,
      f (row2 q l (u-v) (y-z))) = 𝔼 x, f x := by
  refine Eq.trans ?_ (uniform_append (d := d+1) f)
  rw [← uniform_one]
  apply expect_congr rfl
  intro l _
  apply expect_congr rfl
  intro u _
  apply expect_congr rfl
  intro v _
  exact uniform_delta (fun t => f (append (row1 q l (u-v)) t))

theorem row2_ne {u v : ℤ} (l : Vec d) (k : ℤ) (hu : u ∈ segment q) (hv : v ∈ segment q)
    (hne : u ≠ v) : row2 q l (u-v) k (Fin.last d).castSucc ≠ 0 := by
  unfold row2 row1 append
  rw [Fin.snoc_castSucc, Fin.snoc_last]
  exact delta_ne hu hv hne

omit [NeZero q] in
theorem loss_le {α β ι κ : Type} [Fintype ι] [Fintype κ] {F : α → ι → ℤ}
    {G : β → κ → ZMod q} {x : α} {y : β} (hc : Fintype.card ι = Fintype.card κ)
    (p : κ → ι) (t : ZMod q) (h : ∀ i, G y i = t * (F x (p i) : ZMod q)) :
    loss F x ≤ loss G y := by
  have hs : univ.image (G y) ⊆ (univ.image (F x)).image (fun z : ℤ => t * (z : ZMod q)) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨p i, mem_univ _, rfl⟩, (h i).symm⟩
  unfold loss
  rw [hc]
  exact Nat.sub_le_sub_left ((card_le_card hs).trans card_image_le) _

/-- Uniform bounds for the residue configurations also bound the lifted ones. -/
theorem estimate_of {a b n t : ℕ} {A : Vec d → Fin a → ℤ} {B : Vec d → Fin b → ℤ}
    {r s : ℤ} {C : ℝ} (F : (Fin (d+1) → ZMod q) → Fin n → ZMod q)
    (G : (Fin (d+2) → ZMod q) → Fin t → ZMod q)
    (hF : ∀ l h, loss (formsS1 A B r s l) h ≤ loss F (row1 q l h))
    (hG : ∀ l h k, loss (formsS2 A B r s l h) k ≤ loss G (row2 q l h k))
    (pF : ∀ m : ℕ, 0 < m →
      (𝔼 x, if m ≤ loss F x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/6+1))
    (pG : ∀ m : ℕ, 0 < m →
      (𝔼 x, if x (Fin.last d).castSucc ≠ 0 ∧ m ≤ loss G x then (1:ℝ) else 0)
        ≤ C / (q:ℝ)^(m/6+1)) :
    LiftEstimate q A B r s C := by
  intro m hm
  constructor
  · refine le_trans ?_ (pF m hm)
    rw [← uniform_one]
    apply expect_le_expect
    intro l _
    apply expect_le_expect
    intro u _
    apply expect_le_expect
    intro v _
    split_ifs with h h'
    · exact le_rfl
    · exact (h' (h.trans (hF l (u-v)))).elim
    · exact zero_le_one
    · exact le_rfl
  · refine le_trans ?_ (pG m hm)
    rw [← uniform_two]
    apply expect_le_expect
    intro l _
    apply expect_le_expect
    intro u hu
    apply expect_le_expect
    intro v hv
    apply expect_le_expect
    intro y _
    apply expect_le_expect
    intro z _
    split_ifs with h h'
    · exact le_rfl
    · exact (h' ⟨row2_ne l (y-z) hu hv h.1, h.2.trans (hG l (u-v) (y-z))⟩).elim
    · exact zero_le_one
    · exact le_rfl

end ShortAP.Lift
