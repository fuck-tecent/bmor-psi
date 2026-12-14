import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DecoupleBuild
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DecoupleLiftDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! Uniform transfer from bounded tests to the second prime pattern. -/

noncomputable section
namespace ShortAP.Decouple
open Finset Filter ShortAP.Directional
open scoped BigOperators

def Uniform (X B : ℕ) (δ η : ℝ) : Prop :=
  ∀ {ν : ℤ → ℝ}, Sieve X ν →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 6 →
      ∀ (A : ι → ℤ), (∀ i, (A i).natAbs ≤ L X ^ 8) →
      Function.Injective (Sum.elim (fun _ : Unit => (0:ℤ)) A) →
      ∀ {E J Y : Finset ℤ}, Long X J → Long X Y →
      (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^B → (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) →
      (∀ x ∈ J, Within X x ∧ ∀ i, Within X (x+A i)) →
      (∀ y ∈ Y, Within X y ∧ ∀ i, Within X (y-A i)) →
      (∀ n ∈ E, ∀ y ∈ Y, Within X (n-y) ∧ ∀ i, Within X (n-y+A i)) →
      (∀ n ∈ E, ∀ x ∈ J, Within X (n-x) ∧ ∀ i, Within X (n-x-A i)) →
      ∀ e, Bounds X B ν δ η E J Y A e

variable {X q a b d C : ℕ} {A : Vec d → Fin a → ℤ} {B : Vec d → Fin b → ℤ}

private def join (X : ℕ) (A : Vec d → Fin a → ℤ) (B : Vec d → Fin b → ℤ)
    (l : Vec d) (i : Fin a ⊕ Fin b) := (W X:ℤ) * Sum.elim (A l) (B l) i

private theorem join_inj {l : Vec d} (hn : nice A B l) :
    Function.Injective (Sum.elim (fun _ : Unit => (0:ℤ)) (join X A B l)) := by
  have hw : (W X:ℤ) ≠ 0 := by exact_mod_cast (W_pos X).ne'
  have H (i : Unit ⊕ (Fin a ⊕ Fin b)) :
      Sum.elim (fun _ : Unit => (0:ℤ)) (join X A B l) i =
        (W X:ℤ) * Sum.elim (fun _ : Unit => (0:ℤ)) (Sum.elim (A l) (B l)) i := by
    cases i <;> simp [join]
  intro i j h
  rw [H,H] at h
  exact hn (mul_left_cancel₀ hw h)

private theorem join_bound {l : Vec d}
    (hu : 20*q*W X ≤ H X)
    (ha : ∀ i, |A l i| ≤ 10*(q:ℤ)) (hb : ∀ i, |B l i| ≤ 10*(q:ℤ)) (i : Fin a ⊕ Fin b) :
    |join X A B l i| ≤ (H X:ℤ) := by
  have h : |Sum.elim (A l) (B l) i| ≤ 10*(q:ℤ) := by
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  have h' : 20*(q:ℤ)*W X ≤ H X := by exact_mod_cast hu
  unfold join
  rw [abs_mul, Int.abs_natCast]
  refine (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (W X))).trans ?_
  linarith only [h', show 0 ≤ (H X:ℤ) by positivity]

private theorem within_moves {x t : ℤ} (hH : 100 * H X ≤ X)
    (ht : |t| ≤ H X) (hx : (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) :
    Within X x ∧ Within X (x+t) ∧ Within X (x-t) := by
  have h := abs_le.mp ht
  unfold Within
  omega

theorem transfer {ν : ℤ → ℝ} {E J Y : Finset ℤ} {δ η : ℝ}
    (hcrt : Uniform X C δ η) (hδ : 0 < δ) (hc : a+b ≤ 6)
    (hX : 1 ≤ X) (hL : 41 ≤ (L X:ℝ)) (hd : 1000 ≤ δ^2*(L X:ℝ))
    (hH : 100 * H X ≤ X) (hu : 20*q*W X ≤ H X)
    (ha : ∀ l ∈ box d q, ∀ i, |A l i| ≤ 10*(q:ℤ))
    (hb : ∀ l ∈ box d q, ∀ i, |B l i| ≤ 10*(q:ℤ))
    (hs : Sieve X ν) (hj : Long X J) (hy : Long X Y)
    (hx : ∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ))
    (hy' : ∀ y ∈ Y, (X:ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X:ℤ))
    (hv : ∀ n ∈ E, ∀ y ∈ Y, (X:ℤ) ≤ 4*(n-y) ∧ 10*(n-y) ≤ 19*(X:ℤ))
    (hY : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y)
    (he : (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^C)
    (hE : ∀ n ∈ E, |n| ≤ 2*(X:ℤ))
    (ht : TestBound q A B (W X) ν (f X) E J (Z X) (δ^2)) :
    Reflected q X A B ν E J Y (200*δ) := by
  have hn : E.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh, card_empty, Nat.cast_zero, zero_mul] at he
    exact (not_lt_of_ge he) (by exact_mod_cast hX)
  have hw := W_pos X
  have hZ : 0 < Z X := by unfold Z; positivity
  intro e K hk hk'
  refine estimate hn hZ hδ hY (box d q) (nice A B) _ _ ?_ ?_ ?_
  · intro l hl hnl
    have hsize : Fintype.card (Fin a ⊕ Fin b) ≤ 6 := by simpa using hc
    have hbnd := join_bound hu (ha l hl) (hb l hl)
    have hroot (i) : (join X A B l i).natAbs ≤ L X ^ 8 := by
      have h1 : (join X A B l i).natAbs ≤ H X := by
        have hh := abs_le.mp (hbnd i)
        omega
      have hL0 : 1 ≤ L X := by exact_mod_cast (show (1:ℝ) ≤ L X by linarith)
      exact h1.trans (Nat.pow_le_pow_right hL0 (by decide))
    have hjv : ∀ x ∈ J, Within X x ∧ ∀ i, Within X (x+join X A B l i) :=
      fun x hm => ⟨(within_moves hH (t:=0) (by simp) (hx x hm)).1,
        fun i => (within_moves hH (hbnd i) (hx x hm)).2.1⟩
    have hyv : ∀ y ∈ Y, Within X y ∧ ∀ i, Within X (y-join X A B l i) :=
      fun y hm => ⟨(within_moves hH (t:=0) (by simp) (hy' y hm)).1,
        fun i => (within_moves hH (hbnd i) (hy' y hm)).2.2⟩
    have hjv' : ∀ n ∈ E, ∀ y ∈ Y, Within X (n-y) ∧ ∀ i, Within X (n-y+join X A B l i) :=
      fun n hn y hm => ⟨(within_moves hH (t:=0) (by simp) (hv n hn y hm)).1,
        fun i => (within_moves hH (hbnd i) (hv n hn y hm)).2.1⟩
    have hstat := hcrt hs hsize (join X A B l) hroot (join_inj hnl) hj hy he hE hjv hyv hjv'
      (fun n hn x hm => hyv _ (hY n hn x hm)) e
    refine build_input hX hL hd hE he hs hsize hj hjv hyv hjv' ?_ ?_ hstat
    · intro x
      simp [Fintype.prod_sum_type,join,target,mul_assoc]
    · intro y hym
      simpa [U,Fintype.prod_sum_type,join,mul_assoc] using hk' l hl y hym
  · exact fun l hl hh y hym => by_contra fun h => hh (hk l hl y hym h)
  · exact fun D hD hnice => ht D hD (fun l _ y h => hnice l y h)

end ShortAP.Decouple
