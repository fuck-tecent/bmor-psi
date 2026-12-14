import Conjectures.Goldbach.Ogp05Divisor.DvBase
import Conjectures.Goldbach.Ogp05Divisor.AdADistance
import Conjectures.Goldbach.Ogp05Divisor.AdSLarge

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05
namespace Angular

lemma split_mul {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (hc : IsCoprime x y) :
    B2 (x*y) = B2 x + B2 y ∧ oddPart (x*y) = oddPart x * oddPart y := by
  have hd := ((gCoprime_iff_isCoprime hx hy).mpr hc).2.2
  have h₁ (p : G) (hp : p ∈ gPrimeFactors x) : gVal (x*y) p = gVal x p := by
    have hpp := (mem_gPrimeFactors.1 hp).2.1
    have hny : p ∉ gPrimeFactors y := Finset.disjoint_left.1 hd hp
    rw [gVal_mul hx hy hpp.2, gVal_eq_zero_of_not_mem hy hpp hny, add_zero]
  have h₂ (p : G) (hp : p ∈ gPrimeFactors y) : gVal (x*y) p = gVal y p := by
    have hpp := (mem_gPrimeFactors.1 hp).2.1
    have hnx : p ∉ gPrimeFactors x := Finset.disjoint_right.1 hd hp
    rw [gVal_mul hx hy hpp.2, gVal_eq_zero_of_not_mem hx hpp hnx, zero_add]
  simp only [B2, oddPart, gPrimeFactors_mul hx hy, prod_union hd, sum_union hd]
  exact ⟨congrArg₂ (· + ·) (sum_congr rfl fun p hp => congrArg b (h₁ p hp))
    (sum_congr rfl fun p hp => congrArg b (h₂ p hp)),
    congrArg₂ (· * ·) (prod_congr rfl fun p hp => congrArg o (h₁ p hp))
    (prod_congr rfl fun p hp => congrArg o (h₂ p hp))⟩

lemma odd_positive (z : G) : 0 < oddPart z := by
  refine prod_pos (fun p _ => Nat.div_pos ?_ (by positivity))
  exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)

lemma at_prime {p : G} (hp : Prime p) : B2 p = 1 ∧ oddPart p = 1 := by
  have hh := isPrimaryPrime_primary hp
  have h₁ : gPrimeFactors p = {primary p} := by
    rw [← gPrimeFactors_primary p,gPrimeFactors_prime hh]
  have h₂ : gVal p (primary p) = 1 := by
    rw [← gVal_primary hp.ne_zero hh.2,gVal_self_of_prime hh.2]
  simp only [B2,oddPart,h₁,sum_singleton,prod_singleton,h₂]
  have h₃ : b 1 = 1 := Nat.Prime.factorization_self Nat.prime_two
  simp [o,h₃]

variable {n : ℕ}

def twist (u : ℝ) (ξ : DirichletCharacter ℂ n) (z : G) : ℂ :=
  if z = 0 then 0 else phase u ^ B2 z * ξ (oddPart z)

lemma mult (u : ℝ) (ξ : DirichletCharacter ℂ n) : B (twist u ξ) := by
  refine ⟨by simp [twist], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · simp [hz,twist]
    rw [twist,ite_eq_right hz,norm_mul,norm_pow,Repel.phase_abs,one_pow,one_mul]
    exact ξ.norm_le_one _
  · intro x y hx hy hxy
    obtain ⟨he,ho⟩ := split_mul hx hy hxy
    rw [twist,ite_eq_right (mul_ne_zero hx hy),twist,ite_eq_right hx,twist,ite_eq_right hy,
      he,ho,pow_add,Nat.cast_mul,map_mul]
    ring

lemma unit_ok (u : ℝ) (ξ : DirichletCharacter ℂ n) : U (twist u ξ) 0 := by
  refine Or.inr ⟨by decide, fun z hz => ?_⟩
  have h : gPrimeFactors z = ∅ := by
    simpa [gPrimeFactors_one] using (gPrimeFactors_unit_mul (z:=1) hz)
  simp [twist,hz.ne_zero,B2,oddPart,h]

lemma same (u : ℝ) (ξ : DirichletCharacter ℂ n) {p : G} (hp : Prime p) :
    twist u ξ p = F u p := by
  obtain ⟨h1,h2⟩ := at_prime hp
  simp [twist,hp.ne_zero,h1,h2,F_prime u hp]

lemma equal_loss (u : ℝ) (ξ : DirichletCharacter ℂ n) (X : ℝ) :
    D X (log X) X X (twist u ξ) 0 = D X (log X) X X (F u) 0 := by
  have h (χ : Fn) (m : ℤ) (t : ℝ) :
      B2.twistLoss X (twist u ξ) 0 χ m t = B2.twistLoss X (F u) 0 χ m t := by
    unfold B2.twistLoss
    congr 1
    apply tsum_congr
    intro z
    split
    · rename_i hz
      rw [same u ξ hz.1]
    · rfl
  simp only [D,losses,h]

lemma big_prime (X : ℕ) :
    ∃ n : ℕ, n.Prime ∧ ∀ w ∈ As05.S X, oddPart (As05.Z w) < n ∧ oddPart (As05.Z w+1) < n := by
  let A (w : ℤ × ℤ) := max (oddPart (As05.Z w)) (oddPart (As05.Z w+1))
  obtain ⟨n,hn,hp⟩ := Nat.exists_infinite_primes ((As05.S X).sup A + 1)
  refine ⟨n,hp,fun w hw => ?_⟩
  exact max_lt_iff.mp ((Finset.le_sup (f:=A) hw).trans_lt hn)

lemma massive {p : ℕ} [Fact p.Prime] {a d : ℕ} (ha : 0 < a) (ha' : a < p) (hd : d < p) :
    (∑ ξ : DirichletCharacter ℂ p, ξ⁻¹ a * ξ d) =
      if a = d then (p.totient : ℂ) else 0 := by
  have h₁ : ((a:ZMod p).val) = a := ZMod.val_natCast_of_lt ha'
  have h₂ : ((d:ZMod p).val) = d := ZMod.val_natCast_of_lt hd
  have h0 : IsUnit (a:ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    rw [h,ZMod.val_zero] at h₁
    omega
  have he : ((a:ZMod p) = d) ↔ a = d := by
    exact ⟨fun h => by rw [h,h₂] at h₁; exact h₁.symm, by rintro rfl; rfl⟩
  simp only [MulChar.inv_apply',DirichletCharacter.sum_char_inv_mul_char_eq ℂ h0,he]

lemma term {p : ℕ} [Fact p.Prime] (t : ℝ) {z : G} (hz : z ≠ 0) (hz' : z+1 ≠ 0)
    (h₁ : oddPart z < p) (h₂ : oddPart (z+1) < p) :
    (∑ ξ : DirichletCharacter ℂ p, twist (-t) ξ⁻¹ z * twist t ξ (z+1)) =
        p.totient * ((good z : ℂ) * phase (t*((B2 (z+1):ℝ) - B2 z))) := by
  have he : phase (t*((B2 (z+1):ℝ) - B2 z)) = phase (-t) ^ B2 z * phase t ^ B2 (z+1) := by
    rw [phase,phase,phase,←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  calc
    _ = (∑ ξ : DirichletCharacter ℂ p, ξ⁻¹ (oddPart z) * ξ (oddPart (z+1))) *
        (phase (-t) ^ B2 z * phase t ^ B2 (z+1)) := by
      rw [sum_mul]
      refine sum_congr rfl fun ξ _ => ?_
      rw [twist,ite_eq_right hz,twist,ite_eq_right hz']
      ring
    _ = _ := by
      rw [massive (odd_positive _) h₁ h₂]
      by_cases h : oddPart z = oddPart (z+1) <;> simp [good,h]

lemma sample {n : ℕ} [Fact n.Prime] (X : ℕ) (t : ℝ)
    (h : ∀ w ∈ As05.S X, oddPart (As05.Z w) < n ∧ oddPart (As05.Z w+1) < n) :
    (∑ ξ : DirichletCharacter ℂ n, corr X (twist (-t) ξ⁻¹) (twist t ξ) 1 1 0) =
      (n.totient:ℂ) * ∑ w ∈ As05.S X, (good (As05.Z w) : ℂ) *
       phase (t * ((B2 (As05.Z w + 1) : ℝ) - (B2 (As05.Z w) : ℝ))) := by
  have eq (ξ : DirichletCharacter ℂ n) :
      corr X (twist (-t) ξ⁻¹) (twist t ξ) 1 1 0 =
        ∑ w ∈ As05.S X, twist (-t) ξ⁻¹ (As05.Z w) * twist t ξ (As05.Z w + 1) := by
    rw [corr,show coset (X : ℝ) 1 0 = disk X by simp [coset]]
    exact As05.S_sum X (fun z => twist (-t) ξ⁻¹ z * twist t ξ (z+1))
      (by simp [twist]) (by simp [twist])
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun w hw => term t (As05.in_S.mp hw).2.1 (As05.in_S.mp hw).2.2
    (h w hw).1 (h w hw).2

lemma squeeze (X : ℕ) (t K : ℝ)
    (h : ∀ (n : ℕ) [Fact n.Prime] (ξ : DirichletCharacter ℂ n),
      ‖corr X (twist (-t) ξ⁻¹) (twist t ξ) 1 1 0‖ ≤ K) :
    ‖∑ w ∈ As05.S X, (good (As05.Z w) : ℂ) *
       phase (t * ((B2 (As05.Z w + 1) : ℝ) - (B2 (As05.Z w) : ℝ)))‖ ≤ K := by
  obtain ⟨n,hn,h'⟩ := big_prime X
  let _ : Fact n.Prime := ⟨hn⟩
  have hp : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn.pos
  apply le_of_mul_le_mul_left _ hp
  rw [← Complex.norm_natCast (n.totient),← norm_mul,← sample X t h', Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun ξ _ => h n ξ).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

end Angular
open Angular

theorem large (hall : As05.AsDiskAll) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π →
      (V X)^(-3/8:ℝ) ≤ |t| → ‖chi X t‖ ≤ C / V X := by
  obtain ⟨c,hc,hsep⟩ := Dv05Aux.distance
  obtain ⟨K,hK,hdisk⟩ := hall
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K*π,by positivity,?_⟩
  filter_upwards [hsep,large_log c hc,hV.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 10000,As05.log_bound 2,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 24))] with X hsep' hlog hv hx hs hl u hu hu'
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have hx3 : 3 ≤ (X:ℝ) := by exact_mod_cast (show 3≤X by omega)
  have hl1 : 1 ≤ log (X:ℝ) := by linarith
  have hsep'' := hsep' (-u) (by rwa [abs_neg]) (by rwa [abs_neg])
  have hlb := As05.S_lower hx
  have hpos : 0 < ((As05.S X).card:ℝ) := by linarith
  have hv0 : 0 < V X := by linarith
  rw [chi,norm_div,Complex.norm_natCast,div_le_iff₀ hpos]
  apply squeeze
  intro n hn ξ
  let L := min ((log X)^(1/200000:ℝ)) (exp (D X (log X) X X (twist (-u) ξ⁻¹) 0 / 40))
  have hL : V X ^ (1/GaussDisk.b) ≤ L := by
    unfold L
    rw [equal_loss]
    exact large_scales hc hv hl1 rfl hsep'' hlog
  have hb := b_pos
  have hL1 : 1 ≤ L^(1/100:ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow hv (by positivity)).trans hL) (by norm_num)
  have hq := Real.rpow_le_self_of_one_le hl1 (by norm_num : (4/200000:ℝ)≤1)
  have hs' := As05.shift_size hx3 hl hs
  have hbase := hdisk X (log X) X X (twist (-u) ξ⁻¹) (twist u ξ) 0 0 hx3 (mult _ _) (mult _ _)
    (unit_ok _ _) hq hs' 1 1 N_one.ge (N_one.le.trans hL1) one_ne_zero
  change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then twist (-u) ξ⁻¹ z*twist u ξ (z+1) else 0‖/(π*X) ≤
    K*L^(-GaussDisk.b) at hbase
  rw [corr_sum] at hbase
  have h := As05.shift_decay (by linarith : 0<(X:ℝ)) hK hv (by positivity) hL hbase
  rw [one_div,inv_mul_cancel₀ hb.ne',Real.rpow_one] at h
  apply h.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlb (by positivity)) hv0.le

end Dv05
