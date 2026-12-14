import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftEuler

/-!
Both families depend polynomially on the horizontal parameter. We first
compute its degree on each geometric monomial and then collect equal
degrees. The identities also apply at parameter zero.
-/

noncomputable section
namespace Dwork.FKM.Shift
open Finset hiding sum_apply

variable (p : ℕ) [Fact p.Prime] (hp : 101 < p) (large : Bool) (a b l : ℂ_[p])

def orderT (p : ℕ) (large : Bool) (v : Triple) : ℕ :=
  r large * gap p false v.1 +
    (if large then s large else 0) * gap p false v.2.1 +
    (if large then 0 else s large) * gap p false v.2.2

private theorem scalar_param (t : ℂ_[p]) (v : Triple) :
    scalar p false false false (a*t^(r large))
        (b*t^(if large then s large else 0)) (l*t^(if large then 0 else s large)) v =
      t^orderT p large v * scalar p false false false a b l v := by
  simp only [scalar,orderT,mul_pow,pow_add,pow_mul]
  ac_rfl

private theorem atom_H (v : Triple) (hv : v ∈ cube p false false false) (f : W p) :
    atom p hp large false v (H large f) =
      (orderT p large v:ℂ_[p]) • atom p hp large false v f +
      (p:ℂ_[p]) • H large (atom p hp large false v f) := by
  have h0 := atom_X p hp large false v 0 (by simp) f
  have h1 := atom_X p hp large false v 1 (by simp) f
  have g1 := gap_cast p (mem_product.mp hv).1
  have g2 := gap_cast p (mem_product.mp (mem_product.mp hv).2).1
  have g3 := gap_cast p (mem_product.mp (mem_product.mp hv).2).2
  cases large <;> simp [exponent,exponents] at h0 h1 <;>
    simp [H,orderT,h0,h1,g1,g2,g3] <;> module

private theorem polynomial_of_family (D : EndW p) (U : ℂ_[p] → EndW p) (S : Finset Triple)
    (d : Triple → ℕ) (A : Triple → EndW p)
    (hU : ∀ (t : ℂ_[p]) (f : W p), U t f = ∑ v ∈ S, t^(d v) • A v f)
    (hD : ∀ v ∈ S, ∀ f, A v (D f) = (d v:ℂ_[p]) • A v f + (p:ℂ_[p]) • D (A v f)) :
    ∃ V : ℕ → EndW p, ∃ n : ℕ, ∀ (t : ℂ_[p]) (f : W p),
      U t f = (∑ i ∈ range n, t^i • V i f) ∧
      (∑ i ∈ range n, ((i:ℂ_[p])*t^i) • V i f) +
        (p:ℂ_[p]) • D (U t f) = U t (D f) := by
  let n := S.sup d + 1
  let V (i : ℕ) := ∑ v ∈ S with d v = i, A v
  have hd : ∀ v ∈ S, d v ∈ range n := fun _ hv =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hv))
  have regroup (g : ℕ → ℂ_[p]) (f : W p) :
      ∑ i ∈ range n, g i • V i f = ∑ v ∈ S, g (d v) • A v f := by
    rw [← sum_fiberwise_of_maps_to hd (fun v => g (d v) • A v f)]
    refine sum_congr rfl fun i _ => ?_
    unfold V
    rw [sum_apply,Finset.smul_sum]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  refine ⟨V,n,fun t f => ⟨(hU t f).trans (regroup (fun i => t^i) f).symm,?_⟩⟩
  rw [regroup (fun i => (i:ℂ_[p]) * t^i) f,hU,hU,map_sum,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [hD v hv,map_smul]
  module


theorem T_horizontal :
    ∃ V : ℕ → EndW p, ∃ n : ℕ, ∀ (t : ℂ_[p]) (f : W p),
      let U := T p hp large false false false (a*t^(r large))
        (b*t^(if large then s large else 0)) (l*t^(if large then 0 else s large))
      U f = (∑ i ∈ range n, t^i • V i f) ∧
      (∑ i ∈ range n, ((i:ℂ_[p])*t^i) • V i f) +
        (p:ℂ_[p]) • H large (U f) = U (H large f) := by
  refine polynomial_of_family p (H large)
    (fun t => T p hp large false false false (a*t^(r large))
      (b*t^(if large then s large else 0)) (l*t^(if large then 0 else s large)))
    (cube p false false false) (orderT p large)
    (fun v => scalar p false false false a b l v • atom p hp large false v) ?_ ?_
  · intro t f
    rw [T_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [scalar_param,mul_smul,smul_apply]
  · intro v hv f
    rw [smul_apply,atom_H p hp large v hv,smul_apply,map_smul]
    module

end Dwork.FKM.Shift
