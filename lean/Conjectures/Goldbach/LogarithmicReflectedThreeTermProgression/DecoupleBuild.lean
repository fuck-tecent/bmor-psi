import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Decouple
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DecoupleThin

/-! Arithmetic input for the conditional row estimate on one shape. -/
noncomputable section
namespace ShortAP.Decouple
open Finset

variable {X C : ℕ} {ν : ℤ → ℝ} {ι : Type} [Fintype ι] {A : ι → ℤ}

private theorem on_range (hs : Sieve X ν) {x : ℤ} (hx : Within X x) :
    0 ≤ ν x ∧ ν x ≤ 40 * (L X:ℝ) :=
  let h := hs.2 x hx.1 hx.2
  ⟨h.1.trans h.2.1,h.2.2⟩

private theorem g_le_V (hs : Sieve X ν) {x : ℤ}
    (hx : Within X x ∧ ∀ i, Within X (x+A i)) :
    |(ν x - 1) * ∏ i, f X (x+A i)| ≤ V ν A x := by
  have hx0 := (on_range hs hx.1).1
  have h (i : ι) := hs.2 _ (hx.2 i).1 (hx.2 i).2
  rw [abs_mul,abs_of_nonneg (prod_nonneg (fun i _ => (h i).1))]
  apply mul_le_mul _ _ (prod_nonneg (fun i _ => (h i).1)) (by positivity)
  · rw [abs_le]
    constructor <;> linarith
  · exact prod_le_prod₀ (fun i _ => (h i).1) (fun i _ => (h i).2.1)

private theorem product_bound (hc : Fintype.card ι ≤ 6) (hL : 41 ≤ (L X:ℝ))
    (hs : Sieve X ν) {b : ℝ} (hb : b ≤ 1 + 40 * (L X:ℝ))
    {a : ι → ℤ} (ha : ∀ i, Within X (a i)) :
    b * (∏ i, ν (a i)) ≤ (L X:ℝ)^14 := by
  have hL1 : 1 ≤ (L X:ℝ) := by linarith
  have hb' : 1 + 40 * (L X:ℝ) ≤ (L X:ℝ)^2 := by
    nlinarith only [hL]
  have hp : ∀ i, 0 ≤ ν (a i) ∧ ν (a i) ≤ (L X:ℝ)^2 := by
    intro i
    have h := on_range hs (ha i)
    exact ⟨h.1, h.2.trans (le_trans (by linarith : 40*(L X:ℝ) ≤ 1 + 40*(L X:ℝ)) hb')⟩
  calc
    _ ≤ (L X:ℝ)^2 * (∏ _i : ι, (L X:ℝ)^2) :=
      mul_le_mul (hb.trans hb') (prod_le_prod₀ (fun i _ => (hp i).1) (fun i _ => (hp i).2))
        (prod_nonneg (fun i _ => (hp i).1)) (sq_nonneg _)
    _ ≤ _ := by
      rw [prod_const,card_univ,← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ hL1 (by omega)

theorem build_input {E J Y : Finset ℤ} {δ η : ℝ} {e : Bool} {g K : ℤ → ℝ}
    (hX : 1 ≤ X) (hL : 41 ≤ (L X:ℝ)) (hd : 1000 ≤ δ^2*(L X:ℝ))
    (hE : ∀ n ∈ E, |n| ≤ 2*(X:ℤ))
    (he : (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^C)
    (hs : Sieve X ν) (hc : Fintype.card ι ≤ 6) (hj : Long X J)
    (hx : ∀ x ∈ J, Within X x ∧ ∀ i, Within X (x+A i))
    (hy : ∀ y ∈ Y, Within X y ∧ ∀ i, Within X (y-A i))
    (hv : ∀ n ∈ E, ∀ y ∈ Y, Within X (n-y) ∧ ∀ i, Within X (n-y+A i))
    (hg : ∀ x, g x = (ν x - 1) * ∏ i, f X (x+A i))
    (hK : ∀ y ∈ Y, 0 ≤ K y ∧ K y ≤ U ν A e y)
    (hb : Bounds X C ν δ η E J Y A e) :
    Nonempty (Input E J Y (Z X) δ g K) := by
  have hL1 : 1 ≤ (L X:ℝ) := by linarith
  refine ⟨{
    V := V ν A
    U := U ν A e
    nice := goodDiff X C E η A
    M := (L X:ℝ)^14
    m0 := one_le_pow₀ hL1
    jmax := ?_
    gV := ?_
    V0 := ?_
    Vmax := ?_
    BU := hK
    Umax := ?_
    Umass := hb.Umass
    Vvar := hb.Vvar
    unfit := good_probability C hX hL1 hd hE he hb.tails
    VVmass := fun h hh => hb.VVmass h hh.1 hh.2.1
    VVvar := fun h hh => hb.VVvar h hh.1 hh.2.1 hh.2.2
  }⟩
  · exact hj.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (by unfold Z; positivity))
  · intro x h
    rw [hg]
    exact g_le_V hs (hx x h)
  · intro n hn y h
    exact (abs_nonneg _).trans (g_le_V hs (hv n hn y h))
  · intro x h
    exact product_bound hc hL hs (by linarith [(on_range hs (hx x h).1).2]) (hx x h).2
  · intro y h
    unfold U
    apply product_bound hc hL hs _ (hy y h).2
    split <;> linarith [(on_range hs (hy y h).1).2]

end ShortAP.Decouple
