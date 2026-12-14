import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalGeneric
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalMass

/-! Pointwise costs of exceptional directions and estimates over the long interval. -/
noncomputable section
namespace ShortAP.Directional
open Finset
open scoped BigOperators Classical

theorem injective_loss {ι : Type} [Fintype ι] {F : ℤ → ι → ℤ} {h : ℤ}
    (hle : loss F h = 0) : Function.Injective (F h) := by
  have h₁ : (univ.image (F h)).card = (univ : Finset ι).card := by
    rw [loss, ← card_univ] at hle
    exact le_antisymm card_image_le (Nat.sub_eq_zero_iff_le.mp hle)
  exact fun _ _ he => card_image_iff.mp h₁ (mem_univ _) (mem_univ _) he

namespace Scheme
variable {m a b : ℕ} (p : Scheme m a b)
variable {D : Vec m → ℤ → ℝ} {l : Vec m} {h k : ℤ} {ι : Type} [Fintype ι]

private def charge (F : ι → ℤ) (x : ℤ) : ℝ :=
  ∏ i, (p.ν (x+p.W*F i) + 1)

theorem ν_nonneg (x : ℤ) : 0 ≤ p.ν x := (p.hf x).trans (p.hν x)

private theorem charge_nonneg (F : ι → ℤ) (x : ℤ) : 0 ≤ p.charge F x :=
  prod_nonneg fun _ _ => add_nonneg (p.ν_nonneg _) zero_le_one

private theorem block_le {g : ℤ → ℝ} (hg : ∀ x, 0 ≤ g x) (hv : ∀ x, g x ≤ p.ν x)
    (F : ι → ℤ) (x : ℤ) : |block F p.W g x| ≤ p.charge F x := by
  unfold block charge
  rw [abs_of_nonneg (prod_nonneg fun _ _ => hg _)]
  exact prod_le_prod₀ (fun _ _ => hg _) (fun _ _ =>
    (hv _).trans (le_add_of_nonneg_right zero_le_one))

private theorem abs_delta (x : ℤ) : |p.ν x - 1| ≤ p.ν x + 1 := by
  simpa only [abs_of_nonneg (p.ν_nonneg x),abs_one] using abs_sub (p.ν x) 1

private theorem abs_test (hd : p.Admissible D) (l : Vec m) (y : ℤ) :
    |p.test D l y| ≤ 3 := by
  unfold test
  split
  · exact hd.1 _ _
  · norm_num

private theorem abs_center (hd : p.Admissible D) (n : ℤ) (l : Vec m) (x : ℤ) :
    |p.center D n l x| ≤ (p.ν x + 1)*3 := by
  unfold center
  have hv := p.ν_nonneg x
  split
  · rw [abs_mul]
    exact mul_le_mul (p.abs_delta x) (p.abs_test hd _ _) (abs_nonneg _) (by positivity)
  · rw [abs_zero]; positivity

private theorem charge_one (l : Vec m) (h x : ℤ) :
    p.charge (formsS1 p.A p.B p.r p.s l h) x =
      ((p.ν (x-p.dR h)+1)*(p.ν x+1)) * (p.charge (p.A l) x * p.charge (p.pair h l) x) := by
  unfold charge
  rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_sum_type]
  simp only [formsS1, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true,
    ite_false, mul_zero, add_zero, neg_mul, mul_neg, dR, sub_eq_add_neg, pair, dup]

private theorem abs_first (hd : p.Admissible D) (n h : ℤ) (l : Vec m) (x : ℤ) :
    |p.first D n h l x| ≤ 9 * p.charge (formsS1 p.A p.B p.r p.s l h) x := by
  rw [p.first_eq hd,middle,p.charge_one]
  simp only [abs_mul]
  have ha := p.charge_nonneg (p.A l) x
  have hb := p.charge_nonneg (p.pair h l) x
  have hc := p.ν_nonneg x
  refine (mul_le_mul (p.block_le p.hf p.hν _ _)
    (mul_le_mul (p.block_le p.ν_nonneg (fun _ => le_rfl) _ _)
      (mul_le_mul (p.abs_center hd _ _ _) (p.abs_center hd _ _ _)
        (abs_nonneg _) (by positivity))
      (by positivity) ha)
    (by positivity) hb).trans_eq ?_
  ring

private theorem inj_pair_of_zero
    (hz : loss (formsS1 p.A p.B p.r p.s l) h = 0) :
    h ≠ 0 ∧ Function.Injective (p.pair h l) := by
  have hi := injective_loss hz
  constructor
  · intro hh
    subst h
    have he := hi (a₁ := Sum.inl true) (a₂ := Sum.inl false) (by simp [formsS1])
    cases he
  · intro i j hij
    exact Sum.inr.inj (Sum.inr.inj (hi (a₁ := Sum.inr (Sum.inr i))
      (a₂ := Sum.inr (Sum.inr j)) hij))

private theorem abs_cut (hd : p.Admissible D) (n h : ℤ) (l : Vec m) (x : ℤ) :
    |p.first D n h l x - p.kept D n h l x| ≤
      if loss (formsS1 p.A p.B p.r p.s l) h = 0 then 0
      else 9 * p.charge (formsS1 p.A p.B p.r p.s l h) x := by
  by_cases hi : h ≠ 0 ∧ Function.Injective (p.pair h l)
  · rw [p.first_eq hd,kept,ite_eq_right hi.1,weight,ite_eq_left hi.2,block,sub_self,abs_zero]
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (p.charge_nonneg _ _)
  · rw [ite_eq_right (mt p.inj_pair_of_zero hi)]
    have hk : p.kept D n h l x = 0 := by
      by_cases hh : h = 0
      · simp [kept,hh]
      · simp [kept,weight,show ¬ Function.Injective (p.pair h l) from fun hb => hi ⟨hh,hb⟩]
    rw [hk,sub_zero]
    exact p.abs_first hd _ _ _ _

private theorem abs_kernel (l : Vec m) (h k x : ℤ) :
    |p.kernel l h k x| ≤ p.charge (formsS2 p.A p.B p.r p.s l h k) x := by
  unfold kernel charge
  rw [abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  split
  · exact p.abs_delta _
  · rw [abs_of_nonneg (p.ν_nonneg _)]
    exact le_add_of_nonneg_right zero_le_one

private theorem abs_last (D : Vec m → ℤ → ℝ) (n h k : ℤ) (l : Vec m) (x : ℤ)
    (ht : |p.testQuad D h k l (n-x)| ≤ 81) :
    |p.last D n h k l x| ≤ 81 * p.charge (formsS2 p.A p.B p.r p.s l h k) x := by
  rw [last_eq]
  have hc := p.charge_nonneg (formsS2 p.A p.B p.r p.s l h k) x
  split
  · split
    · rw [abs_mul, mul_comm 81]
      exact mul_le_mul (p.abs_kernel _ _ _ _) ht (abs_nonneg _) hc
    · rw [zero_mul,abs_zero]; positivity
  · rw [abs_zero]; positivity

private theorem charge_le [DecidableEq ι] (hc : Fintype.card ι ≤ 16)
    (F : ι → ℤ) (hf : ∀ i, |F i| ≤ 20*(p.q:ℤ)) :
    (∑ x ∈ p.J, p.charge F x) ≤ p.C * p.L^(Fintype.card ι - (univ.image F).card) * p.Z := by
  have h0 : 0 ∈ segment p.q := mem_Ico.mpr ⟨le_rfl,by exact_mod_cast p.hq⟩
  have hju : p.J ⊆ p.U := by
    intro x hx
    simpa using p.hR 0 h0 x hx
  exact (sum_le_sum_of_subset_of_nonneg hju fun x _ _ => p.charge_nonneg F x).trans
    (p.mass hc F hf)

theorem first_le (hd : p.Admissible D) (n : ℤ)
    (hh : |h| ≤ (p.q:ℤ)) (hl : l ∈ box m p.q) :
    (∑ x ∈ p.J, p.first D n h l x)/p.Z ≤
      (∑ x ∈ p.J, p.kept D n h l x)/p.Z +
        9*p.C*lossCost p.L (loss (formsS1 p.A p.B p.r p.s l) h) := by
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, ← sum_sub_distrib, div_le_iff₀ p.hZ]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum (fun x _ => p.abs_cut hd n h l x)).trans ?_
  unfold lossCost
  by_cases ht : loss (formsS1 p.A p.B p.r p.s l) h = 0
  · simp [ht]
  simp only [ite_eq_right ht, ← mul_sum]
  have hc : Fintype.card (Bool ⊕ Fin a ⊕ Bool × Fin b) ≤ 16 := by
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod]
    have := p.na
    have := p.nb
    omega
  refine (mul_le_mul_of_nonneg_left
    (p.charge_le hc _ (p.short_one hh hl)) (by norm_num : (0:ℝ) ≤ 9)).trans_eq ?_
  unfold loss
  ring

theorem last_le {δ : ℝ} (hδ : 0 < δ) (hv : p.Variance δ) (hd : p.Admissible D)
    (hh : |h| ≤ (p.q:ℤ)) (hk : |k| ≤ (p.q:ℤ)) (hl : l ∈ box m p.q) :
    (𝔼 n ∈ p.E, (∑ x ∈ p.J, p.last D n h k l x) / p.Z) ≤
      1000*δ + 81*p.C*(if h = 0 then 0 else
        lossCost p.L (loss (formsS2 p.A p.B p.r p.s l h) k)) := by
  by_cases hh' : h = 0
  · simp only [hh', last, ite_true, sum_const_zero, zero_div, expect_const_zero, mul_zero, add_zero]
    positivity
  rw [ite_eq_right hh',lossCost]
  by_cases ht : loss (formsS2 p.A p.B p.r p.s l h) k = 0
  · rw [ite_eq_left ht, mul_zero, add_zero]
    exact p.generic_last hδ hv hd hl hh hk (injective_loss ht)
  rw [ite_eq_right ht]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ 1000*δ))
  apply expect_le p.hE
  intro n _
  rw [div_le_iff₀ p.hZ]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum (fun x _ => p.abs_last D n h k l x (p.testQuad_le hd _ _ _ _))).trans ?_
  rw [← mul_sum]
  have hc : Fintype.card (Bool × Bool ⊕ Bool × Fin a ⊕ Bool × Fin b) ≤ 16 := by
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod]
    have := p.na
    have := p.nb
    omega
  refine (mul_le_mul_of_nonneg_left
    (p.charge_le hc _ (p.short_two hh hk hl)) (by norm_num : (0:ℝ) ≤ 81)).trans_eq ?_
  unfold loss
  ring

end Scheme
end ShortAP.Directional
