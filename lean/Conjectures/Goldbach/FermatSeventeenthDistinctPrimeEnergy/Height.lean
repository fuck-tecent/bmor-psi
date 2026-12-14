import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitRad

-- Forms6
section
/- We use the uniform linear forms theorem of OpenAI/math as ported
   in AlpogeResearchHeightExceptionCount, under the Apache 2.0 license.
   Five coordinates give a unimodular frame for the hyperplane of sum zero.
   At every place we omit one of the six coordinates of largest norm. -/
noncomputable section
namespace Energy44
namespace Forms
open Real Goldbach.Splits OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian NumberField
open MvPolynomial

abbrev V := Fin 6 → ℚ
abbrev U := Fin 6 → ℕ
def idx (j : Fin 6) (i : Fin 5) := Equiv.swap j (Fin.last 5) (Fin.castSucc i)
def mat (j : Fin 6) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i k => if Fin.castSucc i = j then -1 else if i=k then 1 else 0

lemma self_mat (j : Fin 6) : mat j * mat j = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  revert j i k
  decide

def units (j : Fin 6) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ :=
  ⟨mat j,mat j,self_mat j,self_mat j⟩

lemma swap_sum (j : Fin 6) {M : Type} [AddCommMonoid M] (x : Fin 6 → M) :
    ∑ i, x (idx j i) + x j = ∑ i, x i := by
  have h := Equiv.sum_comp (Equiv.swap j (Fin.last 5)) x
  rw [Fin.sum_univ_castSucc] at h
  simpa only [idx,Equiv.swap_apply_right] using h

lemma base (i : Fin 5) : idx (Fin.last 5) i = i.castSucc := by simp [idx]

lemma transfer {x : V} (he : ∑ i, x i = 0) (j : Fin 6) :
    ((units j).val.map (Int.castRingHom ℚ)).mulVec (x ∘ idx j) =
      x ∘ idx (Fin.last 5) := by
  funext i
  dsimp only [units, Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [base]
  by_cases h : i.castSucc = j
  · rw [h]
    have hs := (swap_sum j x).trans he
    simp only [Matrix.map_apply, mat, Matrix.of_apply,h,↓reduceIte,map_neg,map_one,
      neg_mul, one_mul, Finset.sum_neg_distrib]
    exact neg_eq_of_add_eq_zero_right hs
  · have hh : idx j i = i.castSucc := Equiv.swap_apply_of_ne_of_ne h i.castSucc_ne_last
    simp [mat,h,ite_mul,hh]


lemma local_max (x : V) (v : Place ℚ) :
    ∃ j, (∑ i, lam x v i) = ∑ i, lam x v (idx j i) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => v.abv (x j))
    Finset.univ_nonempty
  have h : v.abvMax x = v.abv (x j) := le_antisymm
      (v.abvMax_le (v.abv.nonneg _) (fun i => hj i (Finset.mem_univ _)))
      (v.le_abvMax (Set.finite_range x) j)
  have hz : lam x v j = 0 := by rw [lam,h,sub_self]
  exact ⟨j,by simpa only [hz,add_zero] using (swap_sum j (lam x v)).symm⟩

lemma estimate : ∃ (P : MvPolynomial (Fin 5) ℚ) (C : ℝ), P ≠ 0 ∧
    (∃ e, P.IsHomogeneous e) ∧
    ∀ x : V, (∀ i, x i ≠ 0) → (∑ i, x i) = 0 →
      eval ![x 0,x 1,x 2,x 3,x 4] P ≠ 0 →
      projectiveHeight x ≤ 2 * radical x + 2 * C := by
  obtain ⟨P,hp,hom,h⟩ := (uniformFormsBound (Fin 5) (Fin 6)).2 (Fin 6)
    idx (Fin.last 5) units 30000 (by norm_num)
  obtain ⟨B,hb⟩ := h 1 one_pos
  refine ⟨P,B * cost 1 ℚ,hp,⟨_,hom⟩,?_⟩
  intro x hx he hne
  have hv : aeval (x ∘ idx (Fin.last 5)) P ≠ 0 := by
    rw [aeval_eq_eval,show x ∘ idx (Fin.last 5) = ![x 0,x 1,x 2,x 3,x 4] by
      funext i; fin_cases i <;> rw [Function.comp_apply,base] <;> rfl]
    exact hne
  choose sel hs using local_max x
  have hall := hasMean_sum_lam x
  have hn := (hall.le (light_sum_lam x (fun v => idx (sel v))).hasMean
    (fun v => (hs v).le)).trans (hb ℚ x hv hx (transfer he) sel)
  norm_num [factor] at hn
  linarith only [hn]

structure Packet (p : U) (x : V) : Prop where
  hp : ∀ i, (p i).Prime
  hi : Function.Injective p
  hx : ∀ i, x i = (p i:ℚ)^17 ∨ x i = -(p i:ℚ)^17

namespace Packet

variable {p : U} {x : V} (h : Packet p x)
include h

lemma abv (v : Place ℚ) (i : Fin 6) : v.abv (x i) = v.abv ((p i ^ 17 : ℕ):ℚ) := by
  rcases h.hx i with a|a <;> simp [a]

lemma nz (i : Fin 6) : x i ≠ 0 := by
  have hp : 0 < p i := (h.hp i).pos
  have hn : (p i:ℚ)^17 ≠ 0 := by positivity
  exact (h.hx i).elim (fun a => a.symm ▸ hn) (fun a => a.symm ▸ neg_ne_zero.mpr hn)

lemma prim (q : ℕ) (hq : q.Prime) : ∃ i, ¬q ∣ p i ^ 17 := by
  by_contra! hh
  have eq (i : Fin 6) : q = p i :=
    (Nat.prime_dvd_prime_iff_eq hq (h.hp i)).mp (hq.dvd_of_dvd_pow (hh i))
  exact (show (0:Fin 6) ≠ 1 by decide) (h.hi ((eq 0).symm.trans (eq 1)))

lemma height (i : Fin 6) : 17 * log (p i:ℝ) ≤ projectiveHeight x := by
  apply (Gauge.hasMean_arch _).le
    (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range x))
  intro v
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (Place.isInf_inf v)]
    have hle := (Place.inf v).le_abvMax (Set.finite_range x) i
    rw [h.abv] at hle
    change v ((p i ^ 17:ℕ):ℚ) ≤ _ at hle
    rw [InfinitePlace.map_natCast] at hle
    have hp := (h.hp i).pos
    have h' := log_le_log (by positivity) hle
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using h'
  | fin v =>
    rw [Gauge.arch_eq_zero (Place.not_isInf_fin v)]
    obtain ⟨i,hi⟩ := h.prim _ v.resPrime.property
    apply log_nonneg
    have hle := v.place.le_abvMax (Set.finite_range x) i
    rw [h.abv] at hle
    exact (fin_one v hi).ge.trans hle

lemma radical_le : 17 * radical x ≤ 6 * projectiveHeight x := by
  let a : V := fun i => ((p i ^ 17:ℕ):ℚ)
  have er : radical x = radical a := by
    rw [radical_eq_mean, radical_eq_mean]
    congr 1
    funext w
    simp only [localRad,h.abv,a]
    split <;> rfl
  have hr : radical x ≤ log ((∏ i, p i : ℕ) : ℝ) := by
    rw [er]
    apply rad_cover (f := fun i => p i ^ 17)
      (Finset.prod_pos fun i _ => (h.hp i).pos) (fun i => pow_pos (h.hp i).pos _)
    intro q hq i hi
    exact (hq.dvd_of_dvd_pow hi).trans (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (h.hp i).ne_zero)] at hr
  refine (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 17)).trans ?_
  rw [Finset.mul_sum]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.height i)
  simpa using he

end Packet

theorem exceptional :
    ∃ (P : MvPolynomial (Fin 5) ℚ) (d T : ℕ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ p : U, ∀ x : V, Packet p x → T ≤ p 0 → (∑ i, x i) = 0 →
        eval ![x 0,x 1,x 2,x 3,x 4] P = 0 := by
  obtain ⟨P,B,hp,⟨d,hd⟩,he⟩ := estimate
  obtain ⟨T,hT⟩ := exists_nat_gt (exp (2 * B / 5))
  refine ⟨P,d,T,hp,hd,?_⟩
  intro p x hh hl hs
  by_contra hn
  have h : 2 * B / 5 < log (p 0:ℝ) :=
    (lt_log_iff_exp_lt (Nat.cast_pos.mpr (hh.hp 0).pos)).mpr
      (hT.trans_le (by exact_mod_cast hl))
  linarith only [he x hh.nz hs hn, hh.height 0, hh.radical_le,h]

end Forms
end Energy44

end
end
