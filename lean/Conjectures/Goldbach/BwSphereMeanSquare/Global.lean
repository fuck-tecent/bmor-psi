import Conjectures.Goldbach.BwSphereMeanSquare.Local
import Conjectures.Goldbach.BwSphereMeanSquare.Decay
import Conjectures.Goldbach.BwSphereMeanSquare.Moment
namespace Sphere
open Finset Real
noncomputable section
variable {b h k n : ℕ} {C X H K d : ℝ} {m₀ : ℤ} {u : ℕ → ℤ}

lemma cond_sum (hd : digits b h u)
    (hv : ∀ A ∈ layer h k, Valid C X (target b m₀ u A))
    (hn : n ≤ h) (hl : Local b C K d X H n) :
    ∑ A ∈ layer h k, loss H (target b m₀ u A) ≤
      ∑ A ∈ layer h k, K * exp (-(d*om X H) * (radius (spots n).card (A ∩ spots n).card:ℝ)) := by
  have sub := spots_mono hn
  rw [split_sum _ _ sub,split_sum _ _ sub]
  apply sum_le_sum
  intro B hb
  obtain ⟨hs,hc⟩ := mem_filter.mp hb
  have hB := mem_powerset.mp hs
  let t := k-B.card
  have ha (A) (hA : A ∈ layer n t) : Disjoint B A :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hB hx)).2 ((mem_powersetCard.mp hA).1 hy)
  have he (A) (hA : A ∈ layer n t) :
      target b m₀ u (B ∪ A) = target b (target b m₀ u B) u A := by
    unfold target
    rw [sum_union (ha A hA),add_assoc]
  have hz (A) (hA : A ∈ layer n t) : Valid C X (target b (target b m₀ u B) u A) := by
    rw [← he A hA]
    apply hv
    obtain ⟨hx,hy⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨union_subset (hB.trans sdiff_subset) (hx.trans sub),
      by rw [card_union_of_disjoint (ha A hA),hy];unfold t;omega⟩
  have hloc := hl t (target b m₀ u B) u (fun i hi => hd i (sub hi)) hz
  apply le_trans (le_of_eq (sum_congr rfl (fun A hA => congrArg (loss H) (he A hA))))
  apply hloc.trans_eq
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro A hA
  have heq : (B ∪ A) ∩ spots n = A := by
    ext i
    simp only [mem_inter,mem_union]
    have h1 := fun hi : i ∈ B => (mem_sdiff.mp (hB hi)).2
    have h2 := fun hi : i ∈ A => (mem_powersetCard.mp hA).1 hi
    tauto
  rw [heq,(mem_powersetCard.mp hA).2,spots_card]
  congr 2
  ring

lemma global_sum (v : Scale b C X H) (hk : k ≤ h) (hd : digits b h u)
    (hv : ∀ A ∈ layer h k, Valid C X (target b m₀ u A))
    (hn : n ≤ h) (hn' : h ≤ 4*n) (hK : 0 < K) (h0 : 0 < d) (h1 : d ≤ 1/512)
    (hl : Local b C K d X H n) :
    ∑ A ∈ layer h k, loss H (target b m₀ u A) ≤
      ((layer h k).card:ℝ)*(2*K * exp (-(d/128)*(radius h k:ℝ)*om X H)) := by
  have h2 := two_hits (spots_mono hn) (by simpa only [spots_card] using hn')
    (mul_nonneg h0.le v.om_bounds.1) (by nlinarith [v.om_bounds.1,v.om_bounds.2])
    (k:=k) (by rwa [spots_card])
  apply (cond_sum hd hv hn hl).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left h2 hK.le).trans_eq
  rw [spots_card,show -(d*om X H)/128*(radius h k:ℝ) =
      -(d/128)*(radius h k:ℝ)*om X H by ring]
  unfold layer
  ring

def diffG (H : ℝ) (z : ℤ) := G z.natAbs H - S z.natAbs

set_option maxHeartbeats 600000 in
lemma restore {T : Finset F} {f : F → ℤ} {V M B R : ℝ} (hV : 0 < V)
    (hM : 0 < M) (hB : 0 < B) (hp : ∀ A ∈ T, loss H (f A) ≤ B^2)
    (hl : ∑ A ∈ T, loss H (f A) ≤ (T.card:ℝ)*(V*exp (2*R)))
    (hm : ∑ A ∈ T, D (f A).natAbs ^ 4 ≤ (T.card:ℝ)*M) :
    ∑ A ∈ T, diffG H (f A)^2 ≤ (T.card:ℝ)*(√(V*(B^2*M))*exp R) := by
  let a := fun A => diffG H (f A) / D (f A).natAbs
  let q := fun A => a A * D (f A).natAbs ^ 2
  have hq (A : F) : diffG H (f A)^2 = a A * q A := by
    have hd : 0 < D (f A).natAbs := by linarith [D1 (f A).natAbs]
    unfold q a
    field_simp
  have hq' : ∑ A ∈ T, q A^2 ≤ B^2 * ((T.card:ℝ)*M) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (sq_nonneg B))
    rw [mul_sum]
    apply sum_le_sum
    intro A hA
    rw [show q A^2 = loss H (f A)*D (f A).natAbs^4 by
      change (a A * D (f A).natAbs^2)^2 = (a A)^2 * _
      ring]
    exact mul_le_mul_of_nonneg_right (hp A hA) (by positivity)
  have ha : ∑ A ∈ T, a A^2 ≤ (T.card:ℝ)*(V*exp (2*R)) := hl
  simp_rw [hq]
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq T a q).trans
  apply (mul_le_mul ha hq' (sum_nonneg (by intros;positivity)) (by positivity)).trans_eq
  rw [mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ V*(B^2*M)),two_mul,exp_add]
  ring
end
end Sphere
