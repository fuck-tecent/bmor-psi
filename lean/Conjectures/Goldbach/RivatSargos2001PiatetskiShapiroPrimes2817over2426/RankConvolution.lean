import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankBoxes

/-! Arithmetic functions supported on the original dyadic coordinate intervals.
The convolution algebra gives exact complementary group coefficients. -/
namespace RivatSargos2001
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
open PSScratch.HeathBrown (shortMu)
open PSScratch.HeathBrownDyadic (vWeight prod_conv_apply_Icc)
noncomputable section

def hbMask (e : ℕ) (F : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := if Nat.log 2 n = e then F n else 0
  map_zero' := by simp

def hbFree {s : ℕ} (j : Fin s) : ArithmeticFunction ℝ :=
  if j.val = 0 then ArithmeticFunction.log else zeta

theorem hbFree_apply {s : ℕ} (j : Fin s) (n : ℕ) : hbFree j n = vWeight j n := by
  dsimp [hbFree,vWeight]
  by_cases hj : j.val=0
  · simp [hj,ArithmeticFunction.log_apply]
  · simp [hj,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]

def hbAtom {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) : Fin (r+s) → ArithmeticFunction ℝ :=
  Fin.append (fun i => hbMask (ef.1 i) (shortMu z)) (fun j => hbMask (ef.2 j) (hbFree j))

def hbCoeff {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (u : Finset (Fin (r+s))) : ArithmeticFunction ℝ :=
  ∏ i ∈ u, hbAtom z ef i

private theorem hb_mask_prod {ι : Type*} [Fintype ι] (u v : ι → ℕ) (F : ι → ℝ) :
    (∏ i, if u i=v i then F i else 0) = if u=v then ∏ i, F i else 0 := by
  classical
  by_cases h : u=v
  · subst v; simp
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by by_contra! hall; exact h (funext hall)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem hb_append_prod {r s : ℕ} {α : Type*} [CommMonoid α]
    (a : Fin r → α) (b : Fin s → α) :
    (∏ i, Fin.append a b i) = (∏ i, a i)*(∏ j, b j) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

private theorem hb_atom_product {r s : ℕ} (z : ℕ) (ef p : FactorTuple r s) :
    (∏ i, hbAtom z ef i (Fin.append p.1 p.2 i)) =
      if tupleBox p=ef then tupleWeight z p else 0 := by
  obtain ⟨ed,en⟩ := ef
  let ef : FactorTuple r s := (ed,en)
  rw [Fin.prod_univ_add]
  simp only [hbAtom,Fin.append_left,Fin.append_right]
  change (∏ i, if Nat.log 2 (p.1 i)=ef.1 i then shortMu z (p.1 i) else 0) *
    (∏ j, if Nat.log 2 (p.2 j)=ef.2 j then hbFree j (p.2 j) else 0) = _
  rw [hb_mask_prod (fun i => Nat.log 2 (p.1 i)) ef.1,hb_mask_prod (fun j => Nat.log 2 (p.2 j)) ef.2]
  simp only [ef,tupleBox,Prod.mk.injEq,tupleWeight,hbFree_apply]
  split_ifs <;> simp_all

private theorem hb_conv_box {r s X k : ℕ} (z : ℕ) (ef : FactorTuple r s) (hk : 1 ≤ k) (hkX : k ≤ X) :
    hbCoeff z ef univ k =
      ∑ p ∈ rankTuples r s X, if tupleValue p=k ∧ tupleBox p=ef then tupleWeight z p else 0 := by
  let a := hbAtom z ef
  let U (b : ℕ) := Fintype.piFinset (fun _ : Fin (r+s) => Icc 1 b)
  let W := fun y : Fin (r+s) → ℕ => if (∏ i, y i) = k then ∏ i, a i (y i) else 0
  have he : (∑ y ∈ U k, W y) = ∑ y ∈ U X, W y := by
    apply sum_subset
    · intro y hy; apply Fintype.mem_piFinset.mpr; intro i
      obtain ⟨h1,h2⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
      exact mem_Icc.mpr ⟨h1,h2.trans hkX⟩
    · intro y hy hy'
      apply ite_eq_right
      intro hv
      apply hy'
      apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_Icc.mpr ⟨(mem_Icc.mp (Fintype.mem_piFinset.mp hy i)).1,
        Nat.le_of_dvd (by omega) (hv ▸ dvd_prod_of_mem y (mem_univ i))⟩
  rw [hbCoeff,prod_conv_apply_Icc _ hk]
  change (∑ y ∈ U k, W y) = _
  rw [he]
  symm
  refine sum_bij (fun p _ => Fin.append p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hd,hn⟩ := mem_product.mp hp
    apply Fintype.mem_piFinset.mpr
    intro t
    refine Fin.addCases (fun i => by rw [Fin.append_left]; exact Fintype.mem_piFinset.mp hd i)
      (fun j => by rw [Fin.append_right]; exact Fintype.mem_piFinset.mp hn j) t
  · intro p1 _ p2 _ hh
    refine Prod.ext ?_ ?_
    · ext i; have := congrFun hh (Fin.castAdd s i); simpa only [Fin.append_left] using this
    · ext j; have := congrFun hh (Fin.natAdd r j); simpa only [Fin.append_right] using this
  · intro y hy
    have h := Fintype.mem_piFinset.mp hy
    refine ⟨(fun i => y (Fin.castAdd s i),fun j => y (Fin.natAdd r j)),
      mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => h _),Fintype.mem_piFinset.mpr (fun _ => h _)⟩,?_⟩
    ext t
    exact Fin.addCases (fun i => by rw [Fin.append_left]) (fun j => by rw [Fin.append_right]) t
  · intro p _
    dsimp only [W,a]
    rw [hb_append_prod,hb_atom_product]
    change _ = if tupleValue p=k then _ else _
    split_ifs <;> simp_all

/-- Each coordinate box equals the Dirichlet convolution of any two complementary
groups of its masked factors, including the initial and final incomplete bins. -/
theorem rank_box_convolution {r s X : ℕ} (z : ℕ) (ef : FactorTuple r s) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ X) (f : ℕ → ℂ) (u : Finset (Fin (r+s))) :
    rankBoxSum z X K ef f = ∑ k ∈ K, (((hbCoeff z ef u * hbCoeff z ef uᶜ) k : ℝ) : ℂ)*f k := by
  have he : hbCoeff z ef u * hbCoeff z ef uᶜ = hbCoeff z ef univ :=
    prod_mul_prod_compl u _
  rw [he]
  symm
  calc
    _ = ∑ k ∈ K, ∑ p ∈ rankTuples r s X,
        if tupleValue p=k ∧ tupleBox p=ef then (tupleWeight z p:ℂ)*f k else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [hb_conv_box z ef (hK k hk).1 (hK k hk).2,Complex.ofReal_sum,sum_mul]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
    _ = _ := by
      rw [sum_comm,rankBoxSum,sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hre : tupleBox p=ef
      · simp only [hre,and_true]
        by_cases hv : tupleValue p ∈ K
        · rw [ite_eq_left hv,sum_eq_single_of_mem (tupleValue p) hv]
          · simp
          · intro k _ h
            rw [ite_eq_right (Ne.symm h)]
        · rw [ite_eq_right hv]
          apply sum_eq_zero
          intro k hk
          exact ite_eq_right (fun (heq : tupleValue p = k) => hv (heq ▸ hk))
      · simp [hre]

end
end RivatSargos2001
