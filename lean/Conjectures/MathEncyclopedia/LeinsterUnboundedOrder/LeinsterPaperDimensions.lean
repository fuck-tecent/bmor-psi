import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorInput
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSwitchForms
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAsymptoticSplice

namespace SelectionLeinster

open BigOperators

def paperB (n : ℕ) := n^2
def paperK (n : ℕ) := n-10
def paperI (n : ℕ) := 2000*n
def paperT (n : ℕ) := 2*paperB n+2
def blankCount (n : ℕ) :=
  10*paperB n-1-LeinsterSelector.coordCount (paperK n) (paperB n) (paperI n) (paperT n) 0
abbrev PaperZI (n : ℕ) := LeinsterSelector.Coord (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n)
abbrev PaperVI (n : ℕ) := Fin (paperK n) × Fin (paperB n)
abbrev PaperGamma (n : ℕ) := Unit ⊕ (PaperZI n ⊕ PaperVI n)

def gammaHalf (n : ℕ) := n*(n/4)
def paperD (n : ℕ) := 10000*paperB n
def mainDegree (n : ℕ) := n^3/2+10
abbrev smalls (n : ℕ) := Fin (paperI n) ⊕ (Fin 2 × (Fin (paperK n) ⊕ Unit))
abbrev paperFactors (n : ℕ) := Unit ⊕ smalls n

instance (n : ℕ) : DecidableEq (smalls n) := inferInstanceAs (DecidableEq (Fin _ ⊕ (Fin 2 × (Fin _ ⊕ Unit))))
instance (n : ℕ) : DecidableEq (paperFactors n) := inferInstanceAs (DecidableEq (Unit ⊕ smalls n))

def smallDegree (n : ℕ) : smalls n → ℕ :=
  Sum.elim (fun _ => paperB n) (fun η => paperD n+(η.1:ℕ))

def paperDegree (n : ℕ) : paperFactors n → ℕ :=
  Sum.elim (fun _ => mainDegree n) (smallDegree n)

theorem paper_m_eq (n : ℕ) (hn : 10 ≤ n) :
    10*paperB n+paperK n*paperB n=n^3 := by
  dsimp [paperB,paperK]
  rw [← add_mul, Nat.add_sub_of_le hn]
  ring

theorem paper_cord (n : ℕ) (hn : 1000 ≤ n) :
    Fintype.card (PaperZI n)=10*paperB n-1 := by
  rw [LeinsterSelector.card_coord]
  have h0 : LeinsterSelector.coordCount (paperK n) (paperB n) (paperI n) (paperT n) 0 ≤
      10*paperB n-1 := by
    unfold LeinsterSelector.coordCount paperT paperI paperK paperB
    have h' : 1000*n ≤ n^2 := by
      rw [pow_two]
      gcongr
    have hs : n-10 ≤ n := Nat.sub_le _ _
    omega
  unfold blankCount LeinsterSelector.coordCount at *
  omega

theorem paper_gamma_card (n : ℕ) (hn : 1000 ≤ n) : Fintype.card (PaperGamma n)=n^3 := by
  have hh : Fintype.card (PaperGamma n)=1+(Fintype.card (PaperZI n)+Fintype.card (PaperVI n)) := by
    change Fintype.card (Unit ⊕ (PaperZI n ⊕ PaperVI n))=_
    rw [Fintype.card_sum (α := Unit) (β := PaperZI n ⊕ PaperVI n),Fintype.card_unit,
      Fintype.card_sum (α := PaperZI n) (β := PaperVI n)]
  rw [hh]
  rw [paper_cord n hn]
  have hV : Fintype.card (PaperVI n)=paperK n*paperB n := by
    simp only [PaperVI,Fintype.card_prod,Fintype.card_fin]
  rw [hV]
  have he := paper_m_eq n (by omega)
  have hB : 0 < paperB n := by unfold paperB; positivity
  omega

theorem gamma_embedding_room (n : ℕ) (hn : 1000 ≤ n) :
    Fintype.card (PaperZI n ⊕ PaperVI n) ≤ gammaHalf n * gammaHalf n := by
  have hm := paper_gamma_card n hn
  have hh : Fintype.card (PaperGamma n)=1+Fintype.card (PaperZI n ⊕ PaperVI n) := by
    change Fintype.card (Unit ⊕ (PaperZI n ⊕ PaperVI n))=_
    rw [Fintype.card_sum (α := Unit) (β := PaperZI n ⊕ PaperVI n),Fintype.card_unit]
  rw [hh] at hm
  have h4 : 8 ≤ n/4 := by omega
  have h8 : 8*(n/4) ≤ (n/4)*(n/4) := Nat.mul_le_mul_right (n/4) h4
  have hshift : n ≤ (n/4)*(n/4) := by omega
  have h := Nat.mul_le_mul_left (n^2) hshift
  calc
    _ ≤ n^3 := by omega
    _ = n^2*n := by ring
    _ ≤ (gammaHalf n)*(gammaHalf n) := by unfold gammaHalf; convert h using 1 <;> ring

theorem gamma_room_scalar (n : ℕ) (hn : 1000 ≤ n) :
    1+2*gammaHalf n ≤ paperB n := by
  have hq : 4*(n/4) ≤ n := by omega
  have hh := Nat.mul_le_mul_left n hq
  have hg : 2*(2*gammaHalf n) ≤ paperB n := by
    dsimp [gammaHalf,paperB]
    convert hh using 1 <;> ring
  have hp : 2 ≤ paperB n := by unfold paperB; nlinarith
  omega

theorem paper_factor_count (n : ℕ) (hn : 1000 ≤ n) :
    Fintype.card (paperFactors n) ≤ 2003*n := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Unit ⊕ (Fin (paperI n) ⊕ (Fin 2 × (Fin (paperK n) ⊕ Unit)))) ≤ _
  simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin,Nat.card_unique,paperI,paperK]
  omega

theorem paper_degree_lower (n : ℕ) (hn : 1000 ≤ n) (s : paperFactors n) :
    paperB n ≤ paperDegree n s := by
  cases s with
  | inl s =>
    change n^2 ≤ n^3/2+10
    have h' : n^2*2 ≤ n^3 := by
      calc
        _ ≤ n^2*n := Nat.mul_le_mul_left _ (by omega)
        _ = n^3 := by ring
    omega
  | inr s =>
    cases s with
    | inl s => exact le_rfl
    | inr s =>
      change paperB n ≤ 10000*paperB n+(s.1:ℕ)
      omega

theorem paper_odd_exponent_bounds (n : ℕ) :
    let d := paperD n
    let k := paperK n
    let U := (d+2)*(k+1)
    (2*oddMultiplier (d+1))^(k+1) ≤ 2^U ∧ (oddMultiplier d)^(k+1)+1 ≤ 2^U := by
  dsimp only
  let d := paperD n
  let k := paperK n
  change (2*oddMultiplier (d+1))^(k+1) ≤ 2^((d+2)*(k+1)) ∧
    (oddMultiplier d)^(k+1)+1 ≤ 2^((d+2)*(k+1))
  have h₂ : 2*oddMultiplier (d+1) ≤ (2:ℕ)^(d+2) := by
    simp only [oddMultiplier,Nat.add_sub_cancel]
    rw [pow_succ, pow_succ (2:ℕ) d]
    have : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
    omega
  have h₁ : oddMultiplier d+1 ≤ (2:ℕ)^(d+2) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.sub_le d 1)
    rw [pow_succ, pow_succ (2:ℕ) d]
    have : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
    unfold oddMultiplier
    omega
  have hpow : (oddMultiplier d)^(k+1) < (2:ℕ)^((d+2)*(k+1)) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  refine ⟨?_,by omega⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left h₂ _

theorem paper_digit_room (n : ℕ) (hn : 1000 ≤ n) :
    2 * (2:ℕ)^(2000*n^3) < ((1+2^(paperB n))^2)^(paperI n+1) := by
  have he : 2*(2:ℕ)^(2000*n^3)=2^(2000*n^3+1) := by rw [pow_succ]; ring
  rw [he]
  have hB : 1 ≤ paperB n := by unfold paperB; exact Nat.one_le_pow _ _ (by omega)
  have hp : n^3 ≤ n*paperB n := by unfold paperB; ring_nf; rfl
  simpa only [paperI,mul_assoc] using (offset_digit_bound (paperB n) 2000 (n^3) n hB hp)

end SelectionLeinster
