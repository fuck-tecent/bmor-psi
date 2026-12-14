import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Local

/-!
# The summable series for the noncentral rational frequencies

Parseval gives the full squared mass at p. Each nonzero term gains
a further p^(-1/32) by the bilinear estimate at a quadratic phase.
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
open Local

def decay (n : ℕ) : ℝ := (n:ℝ)^(1/32:ℝ)
def cost (r : Fr K) := ‖ram r‖^2 / decay (addOrderOf r)
def mass (m : ℕ) := ∑ b ∈ tors K m, cost b
def residue (n : ℕ) := 8 / (n:ℝ)^(1+1/32:ℝ)

lemma cost_nonneg (r : Fr K) : 0 ≤ cost r := by unfold cost decay;positivity
lemma cost_zero : cost 0 = 1 := by simp [cost,decay,ram_zero]
lemma mass_nonneg (m : ℕ) : 0 ≤ mass m := sum_nonneg fun r _ => cost_nonneg r

lemma mass_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    mass (m*n) = mass m * mass n := by
  unfold mass
  rw [tors_coprime hm hn h,sum_mul_sum]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  have hd := (mem_tors_iff_dvd hm).mp hr
  have hd' := (mem_tors_iff_dvd hn).mp hs
  have hc := (AddCommute.all r s).addOrderOf_add_eq_mul_addOrderOf_of_coprime
    (Nat.Coprime.of_dvd hd hd' h)
  unfold cost decay
  rw [ram_mul_tors hm hn h r s hr hs,norm_mul,mul_pow,hc,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm]

lemma units_ratio {p u : ℕ} (hp : 2 ≤ p) (hu : (p-1)^2 ≤ u) :
    (p:ℝ)^2/u-1 ≤ 8/p := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hu' : ((p:ℝ)-1)^2 ≤ u := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr hu
    rwa [Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_one] at h
  calc
    _ ≤ (p:ℝ)^2/((p:ℝ)-1)^2-1 := by
      have ht : 0 < (p:ℝ)-1 := by linarith
      gcongr
    _ ≤ 8/p := by
      have h : 0 < (p:ℝ)-1 := by linarith
      field_simp
      nlinarith [sq_nonneg ((p:ℝ)-2)]

lemma mass_prime {p : ℕ} (hp : p.Prime) : mass p ≤ 1 + residue p := by
  let _ := fintypeQMod (show (p:O) ≠ 0 by exact_mod_cast hp.ne_zero)
  have h₁ := ram_plancherel hp
  rw [card_qMod_units_eq_qTotient (show (p:O) ≠ 0 by exact_mod_cast hp.ne_zero)] at h₁
  have h₂ := units_ratio hp.two_le (units_prime_lower hp)
  have h₃ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hz := zero_mem_tors K hp.pos
  have he : ∑ r ∈ (tors K p).erase 0, cost r =
      ((p:ℝ)^2/qTotient (p:O)-1) / decay p := by
    rw [← h₁,← add_sum_erase _ _ hz,ram_zero,norm_one,one_pow,add_sub_cancel_left,sum_div]
    apply sum_congr rfl
    intro r hr
    obtain ⟨hne,hmem⟩ := mem_erase.mp hr
    rw [cost,primeOrder hp r hmem hne]
  rw [mass,← add_sum_erase _ _ hz,cost_zero,he]
  apply add_le_add_right
  rw [residue,Real.rpow_add h₃,Real.rpow_one,← div_div]
  exact div_le_div_of_nonneg_right h₂ (by unfold decay;positivity)

lemma mass_bound {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) :
    mass (∏ p ∈ S, p) ≤ Real.exp (∑ p ∈ S, residue p) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : tors K 1 = {0} := by ext;rw [mem_tors one_pos,one_smul,mem_singleton]
    simp [mass,h,cost_zero]
  | @insert p S h ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hpS : ∀ q ∈ S, Nat.Prime q := fun q hq => hp _ (mem_insert_of_mem hq)
    have hs : 0 < ∏ q ∈ S, q := prod_pos (fun q hq => (hpS q hq).pos)
    have hc : p.Coprime (∏ q ∈ S, q) :=
      Nat.coprime_prod_right_iff.mpr (fun q hq =>
        (Nat.coprime_primes hp' (hpS _ hq)).mpr (by rintro rfl;exact h hq))
    rw [prod_insert h,sum_insert h,mass_mul hp'.pos hs hc,Real.exp_add]
    exact mul_le_mul ((mass_prime hp').trans (by rw [add_comm];exact Real.add_one_le_exp _))
      (ih hpS) (mass_nonneg _) (Real.exp_pos _).le

end SLEis
end
