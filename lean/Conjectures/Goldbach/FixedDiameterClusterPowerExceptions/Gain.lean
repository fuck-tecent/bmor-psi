import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.GainMass
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Geometric
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.EulerTail
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.TupleBasic

/-!
The unrestricted product mass controls both normalizing factors.
For the specialized factor, keep a squarefree tuple of product at
most the square root of the level with the designated coordinate
fixed to one. Reinserting a coprime integer from the support of the
one-dimensional weight preserves the level constraint.
-/
noncomputable section
namespace FixedCluster
open Finset Filter Function

namespace Gain

variable {K W R D X : ℕ} {M ε L : ℝ} {g : ℕ → ℝ} {d : Fin K → ℕ} {j : Fin K}

theorem inner_sub (W R K : ℕ) : inner W R K ⊆ tdom W R K := by
  intro d hd
  obtain ⟨h,hs,hr⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨h,hs,(Nat.le_self_pow (by decide) _).trans hr⟩

theorem bounds (hg : GeometricPack M K X (primorial D) R g) (hR : 2 ≤ R)
    (hRX : R ≤ X) (h : Tail D K X ε) (he : (K:ℝ)*ε ≤ 1/4) :
    (tau (primorial D) R g)^K / 2 ≤ sieveA (primorial D) R (y (K:=K) g) ∧
      sieveA (primorial D) R (y (K:=K) g) ≤ (tau (primorial D) R g)^K := by
  have eq : sieveA (primorial D) R (y (K:=K) g) =
      ∑ d ∈ tdom (primorial D) R K, density g d :=
    sum_congr rfl fun d hd => (density_sq g (mem_tdom.mp hd).2.1).symm
  rw [eq]
  constructor
  · exact (inner_mass hg hR hRX h he).trans (sum_le_sum_of_subset_of_nonneg
      (inner_sub _ _ _) fun _ _ _ => density_nonneg _ _)
  · rw [← mass_full]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => density_nonneg _ _

private theorem inner_slot (hg : g 1 = 1) (W : ℕ) (hR : 1 ≤ R) (j : Fin K) :
    (∑ d ∈ inner W R K, density g d) ≤
      (∑ d ∈ inner W R K with d j = 1, density g d) * tau W R g := by
  have eq : ((inner W R K).filter fun d => d j = 1) =
      (slot W R j).filter (fun d => Squarefree (tprod d) ∧ tprod d ^ 2 ≤ R) :=
    filter_comm _ _ _
  rw [eq,inner,sum_filter,sum_slot hR W j,sum_filter,sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hj := (mem_filter.mp hd).2
  rw [tau,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [density_insert hg hj,tprod_insert hj]
  split
  next h =>
    have hl := Nat.le_mul_of_pos_right (tprod d) (domain ha).1.1
    rw [ite_eq_left (show Squarefree (tprod d) ∧ tprod d ^ 2 ≤ R from
      ⟨(Nat.squarefree_mul_iff.mp h.1).2.1,(Nat.pow_le_pow_left hl 2).trans h.2⟩)]
  next =>
    exact mul_nonneg (ite_nonneg (density_nonneg _ _) le_rfl)
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

private theorem extend_mem (hg : GeometricPack M K X W R g)
    (hd : d ∈ inner W R K) (hj : d j = 1) {a : ℕ}
    (ha : a ∈ gDomain W R) (hc : a.Coprime (tprod d)) (hga : g a ≠ 0) :
    update d j a ∈ tdom W R K := by
  obtain ⟨h,hs,hr⟩ := mem_filter.mp hd
  have hsq : a^2 ≤ R := (Nat.pow_le_pow_right (domain ha).1.1 (by decide : 2 ≤ 8)).trans
    (hg.supp _ hga)
  refine mem_filter.mpr ⟨insert_mem h ha j,?_⟩
  rw [tprod_insert hj]
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨hc.symm,hs,(domain ha).2.1⟩,?_⟩
  exact (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    (by rw [mul_pow,sq R]; exact Nat.mul_le_mul hr hsq)

private theorem slot_lower (hg : GeometricPack M K X (primorial D) R g)
    (hRX : R ≤ X) (h : Tail D K X ε) (he : ε ≤ 1/2)
    (hd : d ∈ inner (primorial D) R K) (hj : d j = 1) :
    y g d * lam (primorial D) R g ≤ 2 * yj (primorial D) R g j d := by
  let W := primorial D
  have hd' : d ∈ full W R K := (mem_filter.mp hd).1
  have hl := coprime_loss h (prod_pos_of_mem hd').ne' (prod_le_of_mem hd' hRX)
    hg.nonneg hg.anti R
  have hc : lam W R g ≤ 2 * ∑ a ∈ gDomain W R with a.Coprime (tprod d),
      g a / (a.totient : ℝ) := by
    have hsum := sum_filter_add_sum_filter_not (gDomain W R)
      (fun a => a.Coprime (tprod d)) (fun a => g a/(a.totient:ℝ))
    have h0 : 0 ≤ lam W R g := (zero_le_one.trans hg.tau_ge).trans hg.tau_le
    unfold lam at h0 ⊢
    linarith only [hsum,hl,mul_le_mul_of_nonneg_right he h0]
  refine (mul_le_mul_of_nonneg_left hc (y_nonneg hg.nonneg d)).trans ?_
  rw [mul_left_comm, yj,ite_eq_left hj, sum_filter,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun a ha => ?_
  by_cases hgood : a.Coprime (tprod d) ∧ g a ≠ 0
  · rw [ite_eq_left hgood.1,ite_eq_left (extend_mem hg hd hj ha hgood.1 hgood.2),
      y,y,insert_prod g hg.one hj,← mul_div_assoc]
  · have hz : (if a.Coprime (tprod d) then g a / (a.totient:ℝ) else 0) = 0 := by
      split
      next he => rw [not_not.mp (fun h0 => hgood ⟨he,h0⟩),zero_div]
      next => rfl
    rw [hz,mul_zero]
    exact ite_nonneg (div_nonneg (y_nonneg hg.nonneg _) (Nat.cast_nonneg _)) le_rfl

theorem bound_j_lower (hg : GeometricPack M K X (primorial D) R g) (hR : 2 ≤ R)
    (hRX : R ≤ X) (h : Tail D K X ε) (he : (K:ℝ)*ε ≤ 1/4) (he' : ε ≤ 1/2) (j : Fin K) :
    tau (primorial D) R g ^ K * lam (primorial D) R g ^ 2 ≤
      8 * tau (primorial D) R g * sieveA (primorial D) R (yj (primorial D) R g j) := by
  let W := primorial D
  let S := (inner W R K).filter fun d => d j = 1
  have ht : 0 ≤ tau W R g := zero_le_one.trans hg.tau_ge
  have hm : tau W R g ^ K / 2 ≤ (∑ d ∈ S, density g d) * tau W R g :=
    (inner_mass hg hR hRX h he).trans (inner_slot hg.one W (by omega) j)
  have hS : S ⊆ tdom W R K := (filter_subset _ _).trans (inner_sub W R K)
  have hs : (∑ d ∈ S, density g d) * (lam W R g)^2 ≤
      4 * sieveA W R (yj W R g j) := by
    rw [sum_mul,sieveA,mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ =>
      mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
    intro d hd
    have hq := slot_lower hg hRX h he' (mem_filter.mp hd).1 (mem_filter.mp hd).2
    have hs0 := mul_nonneg (y_nonneg hg.nonneg d) (ht.trans hg.tau_le)
    rw [density_sq _ (mem_tdom.mp (hS hd)).2.1,div_mul_eq_mul_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← mul_pow,show (4:ℝ)=2^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ hs0 hq _
  nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (lam W R g)),
    mul_le_mul_of_nonneg_left hs ht]

theorem bound_j_upper (hg : GeometricPack M K X W R g) (hR : 1 ≤ R) (j : Fin K) :
    sieveA W R (yj W R g j) * tau W R g ≤ tau W R g ^ K * lam W R g ^ 2 := by
  have hslot (d : Fin K → ℕ) (hj : d j = 1) :
      yj W R g j d ≤ y g d * lam W R g := by
    rw [yj,ite_eq_left hj,lam,mul_sum]
    refine sum_le_sum fun a _ => ?_
    split
    · rw [y,y,insert_prod g hg.one hj,mul_div_assoc]
    · exact mul_nonneg (y_nonneg hg.nonneg d) (div_nonneg (hg.nonneg _) (Nat.cast_nonneg _))
  let S := (tdom W R K).filter fun d => d j = 1
  have hsub : S ⊆ slot W R j := by
    intro d hd
    obtain ⟨hu,he⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1,he⟩
  have hx : sieveA W R (yj W R g j) ≤ (∑ d ∈ slot W R j, density g d) * lam W R g ^ 2 := by
    let f (d : Fin K → ℕ) := (yj W R g j d)^2 / ((tprod d).totient:ℝ)
    have eq : ∑ d ∈ S, f d = sieveA W R (yj W R g j) := by
      refine sum_subset (filter_subset _ _) fun d hd hn => ?_
      have hj : yj W R g j d = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hd,yj_slot h⟩)
      simp [f,hj]
    rw [← eq,sum_mul]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (density_nonneg _ _) (sq_nonneg _))
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
    rw [density_sq _ (mem_tdom.mp h₁).2.1,div_mul_eq_mul_div,← mul_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (yj_nonneg hg.nonneg W R j d) (hslot d h₂) 2) (Nat.cast_nonneg _)
  rw [← mass_slot hR W j hg.one, mul_right_comm _ (tau W R g) (lam W R g ^ 2)]
  exact mul_le_mul_of_nonneg_right hx (zero_le_one.trans hg.tau_ge)

theorem factors (hg : GeometricPack (8*L) K X (primorial D) R g) (hR : 2 ≤ R)
    (hRX : R ≤ X) (h : Tail D K X ε) (he : (K:ℝ)*ε ≤ 1/4) (he' : ε ≤ 1/2) :
    let W := primorial D
    0 < sieveA W R (y (K:=K) g) ∧
      ∀ j : Fin K, 0 < sieveA W R (yj W R g j) ∧
        L * Real.log X * sieveA W R (y (K:=K) g) ≤
          (K:ℝ) * ((W:ℝ)/W.totient) * sieveA W R (yj W R g j) := by
  let W := primorial D
  obtain ⟨hlo,hhi⟩ := bounds hg hR hRX h he
  have ht : 0 < tau W R g := zero_lt_one.trans_le hg.tau_ge
  have hl : 0 < lam W R g := ht.trans_le hg.tau_le
  have ha : 0 < sieveA W R (y (K:=K) g) :=
    lt_of_lt_of_le (by change 0 < (tau W R g)^K / 2; positivity) hlo
  refine ⟨ha,fun j => ?_⟩
  have hb := bound_j_lower hg hR hRX h he he' j
  have hj : 0 < sieveA W R (yj W R g j) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 8 * tau W R g by positivity)
    exact lt_of_lt_of_le (show 0 < tau W R g ^ K * lam W R g ^ 2 by positivity) hb
  refine ⟨hj,?_⟩
  let b := (W:ℝ)/W.totient
  have hb0 : 0 ≤ b := by unfold b; positivity
  by_cases hL : 0 ≤ L * Real.log X
  · apply (mul_le_mul_iff_right₀ (show 0 < 8 * tau W R g by positivity)).mp
    calc
      _ ≤ 8 * tau W R g * (L * Real.log X * tau W R g ^ K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi hL) (by positivity)
      _ = (8*L*tau W R g*Real.log X) * tau W R g ^ K := by ring
      _ ≤ ((K:ℝ) * lam W R g ^ 2 * b) * tau W R g ^ K :=
        mul_le_mul_of_nonneg_right hg.gain (by positivity)
      _ = (K:ℝ)*b * (tau W R g ^ K * lam W R g ^ 2) := by ring
      _ ≤ (K:ℝ)*b * (8 * tau W R g * sieveA W R (yj W R g j)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp only [b, W]; ring
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hL) ha.le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb0) hj.le)

end Gain

theorem gain_eventually (L : ℝ) : ∀ᶠ K : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    let W := primorial ⌊Real.log X / 100000⌋₊
    let R := ⌊(X : ℝ)^(1/1000:ℝ)⌋₊
    ∃ g : ℕ → ℝ, GeometricPack (8*L) K X W R g ∧
      0 < sieveA W R (y (K:=K) g) ∧
      ∀ j : Fin K, 0 < sieveA W R (yj W R g j) ∧
        L * Real.log X * sieveA W R (y (K:=K) g) ≤
          (K:ℝ) * ((W:ℝ)/W.totient) * sieveA W R (yj W R g j) := by
  filter_upwards [geometric_pack (8*L)] with K hk
  let ε := 1 / (4 * ((K : ℝ)+1))
  have hp : 0 < ε := by unfold ε; positivity
  have he : (K:ℝ)*ε ≤ 1/4 := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have he' : ε ≤ 1/2 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  have ht : Tendsto (fun X : ℕ => ⌊(X : ℝ)^(1/1000:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : 0 < (1/1000:ℝ))).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hk,prime_divisor_tail K hp, ht.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with X hg htail hR hX
  obtain ⟨g,hg⟩ := hg
  have hRX : ⌊(X : ℝ)^(1/1000:ℝ)⌋₊ ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
      (show (1/1000:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    exact_mod_cast (Nat.floor_le (by positivity)).trans h
  exact ⟨g,hg,Gain.factors hg hR hRX htail he he'⟩

end FixedCluster
