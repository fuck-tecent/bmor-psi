import Conjectures.Erdos.Ms19VojtaProductCount.Pairs
import Conjectures.Erdos.Ms19VojtaProductCount.Places

/-!
Only the arity, degree bound and search depth are quoted. The field,
individual points and the proposed covering cost vary over the contexts.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open OAI.NumberTheory.Transcendence.Arith
open Transfer.StandardArithmetic

structure Context where
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  x : ℕ → K
  q : Cost K

instance contextField (c : Context) : Field c.K := c.fieldK
instance contextNF (c : Context) : NumberField c.K := c.nfK

def total (c : Context) (m : ℕ) := ∑ i : Fin m, height (c.x i)

theorem total_zero (c : Context) : total c 0 = 0 := by simp [total]

theorem total_succ (c : Context) (m : ℕ) :
    total c (m+1) = total c m + height (c.x m) := by
  unfold total
  rw [Fin.sum_univ_castSucc]
  rfl

def violates (c : Context) (p : ℕ × ℕ) (d : ℕ) : Prop :=
  Module.finrank ℚ c.K ≤ p.2 ∧
  0 ≤ c.q ∧
  (∀ i : ℕ, i < p.1 → c.x i ≠ 0 ∧ c.x i ≠ 1 ∧
      hit (c.x i) ≤ c.q ∧ hit (c.x i - 1) ≤ c.q) ∧
  good c.x p.1 d ∧
  2 * (Real.log |(NumberField.discr c.K : ℝ)| / (Module.finrank ℚ c.K : ℝ) +
    mean c.q + (d : ℝ)) < total c p.1

theorem violates_anti (c : Context) (p : ℕ × ℕ) (d e : ℕ) (h : d ≤ e)
    (he : violates c p e) : violates c p d := by
  obtain ⟨hd,hq,hx,hg,ht⟩ := he
  exact ⟨hd,hq,hx,fun y u hu => hg y u (pair_mono h hu),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Nat.cast_le.mpr h)) zero_le_two) ht⟩

theorem standard_bound {m D d : ℕ} (h : ∀ c, ¬violates c (m,D) d)
    (K : Type) [Field K] [NumberField K] (hk : Module.finrank ℚ K ≤ D)
    (t : Fin m → K) (ht : ∀ i, t i ≠ 0 ∧ t i ≠ 1)
    (ha : MvPolynomial.aeval t (avoid m d) ≠ 0) :
    let n := (Module.finrank ℚ K : ℝ)
    ∃ T : Finset (NumberField.FinitePlace K), (T : Set _) = badSet t ∧
      (∑ i : Fin m, Height.logHeight ![t i, (1 : K)] / n) / 2 ≤
        Real.log |(NumberField.discr K : ℝ)| / n +
        (∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / n) + (d : ℝ) := by
  classical
  let T := (badSet_finite ht).toFinset
  have hT : (T : Set _) = badSet t := Set.Finite.coe_toFinset _
  refine ⟨T,hT,?_⟩
  let x : ℕ → K := fun i => if h : i < m then t ⟨i,h⟩ else 0
  let c : Context := ⟨K,x,unionCost T⟩
  have hx : (fun i : Fin m => x i) = t := by
    funext i
    exact dite_eq_left i.isLt
  have hg : good x m d := good_of_avoid (by rw [hx]; exact ha)
  have hu : total c m = ∑ i : Fin m,
      Height.logHeight ![t i, (1 : K)] / (Module.finrank ℚ K : ℝ) := by
    change (∑ i : Fin m, height (x i)) = _
    exact Finset.sum_congr rfl fun i _ => (congrArg height (congrFun hx i)).trans
      (normalized_height (t i))
  by_contra! hlt
  apply h c
  refine ⟨hk,unionCost_nonneg T,?_,hg,?_⟩
  · intro i hi
    have hxi : c.x i = t ⟨i,hi⟩ := dite_eq_left hi
    rw [hxi]
    exact ⟨(ht _).1,(ht _).2,unionCost_covers hT _⟩
  · change 2 * (Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
        mean (unionCost T) + (d : ℝ)) < total c m
    rw [hu, mean_unionCost]
    linarith only [hlt]

end OAI.NumberTheory.EffectiveVojta.Product

end
