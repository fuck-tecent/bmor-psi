import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack041

section PartBDAux

noncomputable section
namespace Chen1715.BD

open Finset Filter
open Goldbach.Dyadic2k.HighModulus

 
def auxModuli (E : ℕ) : Finset ℕ := if E = 1 then {1} else ablAuxiliaryPrimes E

theorem auxModuli_mem {E e : ℕ} (he : e ∈ auxModuli E) :
    E ≤ e ∧ e ≤ 2*E := by
  unfold auxModuli at he
  split at he
  · simp_all
  · have h := mem_Ioc.mp (mem_filter.mp he).1
    omega

theorem hbClassVar_nonneg (q : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ hbClassVar q I a := by
  unfold hbClassVar
  split
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

private def modPairs (E : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((auxModuli E) ×ˢ S).filter (fun p => p.2.Coprime p.1)

private def product (p : ℕ × ℕ) := p.2 * p.1

private theorem sum_aux_window (E : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e), f (q*e)) =
      ∑ p ∈ modPairs E S, f (product p) := by
  simp [modPairs, product, sum_filter, sum_product]

private theorem product_fiber_card {P : Finset (ℕ × ℕ)} {m : ℕ} (hm : 0 < m) :
    ((P.filter (fun p => product p = m)).card : ℝ) ≤ m.divisors.card := by
  exact_mod_cast (show (P.filter (fun p => product p = m)).card ≤ m.divisors.card from by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, by simpa only [product, Nat.mul_comm] using
        (mem_filter.mp hp).2.symm⟩, hm.ne'⟩
    · intro p hp p' hp' he
      have h₁ := (mem_filter.mp hp).2
      have h₂ := (mem_filter.mp hp').2
      have hp₀ : 0 < p.1 := by
        by_contra! hn
        have hz : p.1 = 0 := Nat.eq_zero_of_le_zero hn
        simp [product,hz,hm.ne'.symm] at h₁
      apply Prod.ext he
      apply Nat.eq_of_mul_eq_mul_right hp₀
      change product p = p'.2*p.1
      rw [h₁,he,← h₂]
      rfl)

private theorem product_variance_le {P : Finset (ℕ × ℕ)}
    (hP : ∀ p ∈ P, 0 < product p) (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ p ∈ P, hbClassVar (product p) I a) ≤
      ∑ m ∈ P.image product, (m.divisors.card : ℝ) * hbClassVar m I a := by
  rw [← sum_fiberwise_of_maps_to' (s := P) (t := P.image product)
    (fun p hp => mem_image_of_mem product hp) (fun m => hbClassVar m I a)]
  apply sum_le_sum
  intro m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (product_fiber_card (hP p hp)) (hbClassVar_nonneg _ _ _)

 
theorem sum_aux_variance {H N E Q A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q)
    (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 A η a)
    {t : ℕ} (ht : 0 < t) (htH : t ≤ H) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N)) (hbMasked t a)) ≤ (N:ℝ)^2/Real.log H^A := by
  let Y := ((Q+1)/2)*E
  let P := modPairs E S
  have hY : 0 < Y := by unfold Y; exact Nat.mul_pos (by omega) hE
  have hYQ : Y ≤ Q*E := Nat.mul_le_mul_right E (by omega)
  have hYgeom : (Y:ℝ)*(H:ℝ)^η ≤ N := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ (H:ℝ)^η)).trans hgeom
    exact_mod_cast hYQ
  have hP (p : ℕ × ℕ) (hp : p ∈ P) : Y ≤ product p ∧ product p ≤ 12*Y := by
    obtain ⟨he, hq⟩ := mem_product.mp (mem_filter.mp hp).1
    have hq' := hS p.2 hq
    have ⟨he₁,he₂⟩ := auxModuli_mem he
    have h₁ : (Q+1)/2 ≤ p.2 := by have := hq'.1; omega
    have h₂ : p.2 ≤ 3*Q := hq'.2
    refine ⟨Nat.mul_le_mul h₁ he₁, ?_⟩
    calc
      _ ≤ (3*Q)*(2*E) := Nat.mul_le_mul h₂ he₂
      _ = 6*(Q*E) := by ring
      _ ≤ 6*((2*((Q+1)/2))*E) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right E (by omega))
      _ = _ := by unfold Y; ring
  rw [sum_aux_window E S (fun m => hbClassVar m (Ioc N (2*N)) (hbMasked t a))]
  refine (product_variance_le (fun p hp => hY.trans_le (hP p hp).1) _ _).trans ?_
  have hh := hBDH Y t hY hYgeom ht htH (P.image product) (by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact hP p hp)
  simpa only [pow_one] using hh

 
theorem aux_card_log {α : ℝ} (hα : 0 < α) :
    ∀ᶠ H : ℕ in atTop, ∀ E : ℕ, E = 1 ∨ (H:ℝ)^α ≤ E →
      E ≤ H → (E:ℝ)/4 ≤ ((auxModuli E).card:ℝ)*Real.log H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨E₀,h₀⟩ := eventually_atTop.mp abl_eventually_auxiliaryPrimes_card
  filter_upwards [ht.eventually ((tendsto_rpow_atTop hα).eventually_ge_atTop (max (2:ℕ) E₀ : ℕ)),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with H hH hlog E he hEH
  change 1 ≤ Real.log (H:ℝ) at hlog
  rcases he with rfl | he
  · simp [auxModuli]
    linarith
  have hE₂ : 2 ≤ E := (le_max_left _ _).trans (by exact_mod_cast hH.trans he)
  have hEE : E₀ ≤ E := (le_max_right _ _).trans (by exact_mod_cast hH.trans he)
  have hCard := h₀ E hEE
  have hlogE : 0 < Real.log E := Real.log_pos (by exact_mod_cast (show 1 < E by omega))
  have hLog : Real.log (E:ℝ) ≤ Real.log (H:ℝ) :=
    Real.log_le_log (by positivity : (0:ℝ) < E) (by exact_mod_cast hEH : (E:ℝ) ≤ H)
  have hCard' : (E:ℝ) ≤ ((ablAuxiliaryPrimes E).card:ℝ)*(4*Real.log E) :=
    (div_le_iff₀ (by positivity)).mp hCard
  have hmul := mul_le_mul_of_nonneg_left hLog (show 0 ≤ ((ablAuxiliaryPrimes E).card:ℝ) by positivity)
  unfold auxModuli
  rw [ite_eq_right (by omega : E ≠ 1)]
  linarith only [hCard',hmul]

end Chen1715.BD
end

end PartBDAux

section PartBDKernel

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus

namespace Chen1715.BD

private theorem pair_same_class (A : Finset ℕ) {e : ℕ} (he : 0 < e) (a : ℕ → ℂ) :
    (∑ v ∈ range e, (∑ x ∈ A.filter (fun x => x % e=v), a x) *
      star (∑ y ∈ A.filter (fun y => y % e=v), a y)) =
    ∑ x ∈ A, ∑ y ∈ A, if x % e=y % e then a x * star (a y) else 0 := by
  simp only [sum_filter, star_sum, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm (s := range e) (t := A)
    (f := fun v y => ∑ x ∈ A, (if x % e=v then a x else 0)*star (if y % e=v then a y else 0))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm (s := range e) (t := A)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x % e)]
  · by_cases h : x % e=y % e
    · simp [h]
    · simp [h, Ne.symm h]
  · intro v hv hne
    have h : x % e ≠ v := Ne.symm hne
    simp [h]
  · intro h
    exact (h (mem_range.mpr (Nat.mod_lt x he))).elim

 
theorem zeroPair_sub {m e : ℕ} (hm : 0 < m) (he : 0 < e)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    let A := I.filter (fun n => n.Coprime (m*e))
    let b (v : ℕ) := (∑ x ∈ A.filter (fun x => x % e=v), a x)/(m.totient:ℂ)
    r4ZeroPair m e I a =
      (∑ x ∈ A, ∑ y ∈ A, if x % e=y % e ∧ x % m=y % m then a x * star (a y) else 0) -
        ∑ v ∈ range e, (m.totient:ℂ)*(b v * star (b v)) := by
  classical
  let A := I.filter (fun n => n.Coprime (m*e))
  let s (v : ℕ) := ∑ x ∈ A.filter (fun x => x % e=v), a x
  let φ : ℂ := m.totient
  change r4ZeroPair m e I a = _ - ∑ v ∈ range e, φ*(s v/φ * star (s v/φ))
  have hφ : φ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne'
  have hstar : star φ = φ := by simp [φ]
  have hmass (z : ℂ) : φ*(z/φ * star (z/φ)) = (z*star z)/φ := by
    rw [star_div₀,hstar]
    field_simp
  simp_rw [hmass]
  rw [← sum_div,pair_same_class A he a]
  unfold r4ZeroPair
  change (∑ x ∈ A, ∑ y ∈ A, a x * star (a y)*r4ZeroKernel m e x y) =
    (∑ x ∈ A, ∑ y ∈ A, if x % e=y % e ∧ x % m=y % m then a x * star (a y) else 0) -
      (∑ x ∈ A, ∑ y ∈ A, if x % e=y % e then a x * star (a y) else 0)/φ
  simp only [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x % e=y % e <;> by_cases h' : x % m=y % m <;>
    simp [r4ZeroKernel,h,h',φ,div_eq_mul_inv,mul_sub]

end Chen1715.BD
end

end PartBDKernel

section PartBDWeighted

noncomputable section
namespace Chen1715.BD

open Finset Filter
open Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem norm_weighted_sq {ι : Type} (T : Finset ι) (w f : ι → ℂ) :
    ‖∑ t ∈ T, w t*f t‖^2 ≤
      (∑ t ∈ T, ‖w t‖)*(∑ t ∈ T, ‖w t‖*‖f t‖^2) := by
  let e (t : ι) := Real.sqrt ‖w t‖
  have he (t : ι) : e t ^ 2 = ‖w t‖ := Real.sq_sqrt (norm_nonneg _)
  have hs := sum_mul_sq_le_sq_mul_sq T e (fun t => e t * ‖f t‖)
  have ht (t : ι) : e t * (e t * ‖f t‖) = ‖w t‖ * ‖f t‖ := by
    rw [← mul_assoc, ← pow_two, he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  simpa only [ht, mul_pow, he] using hs

theorem variance_sum_le {ι : Type} (T : Finset ι) (I : Finset ℕ) (m : ℕ)
    (w : ι → ℂ) (a : ι → ℕ → ℂ) :
    hbClassVar m I (fun n => ∑ t ∈ T, w t*a t n) ≤
      (∑ t ∈ T, ‖w t‖) * ∑ t ∈ T, ‖w t‖ * hbClassVar m I (a t) := by
  classical
  by_cases hm : 0 < m
  · let : NeZero m := ⟨hm.ne'⟩
    simp only [hbClassVar,dite_eq_left hm]
    let V (t : ι) (u : (ZMod m)ˣ) := ablUnitClassMass I (a t) u
    let U := ablUnitClassMass (s := m) I (fun n => ∑ t ∈ T, w t*a t n)
    have hU (u : (ZMod m)ˣ) : U u = ∑ t ∈ T, w t*V t u := by
      unfold U V ablUnitClassMass
      simp only [← sum_filter,mul_sum]
      rw [sum_comm]
    have hmU : ablClassMean U = ∑ t ∈ T, w t*ablClassMean (V t) := by
      unfold ablClassMean
      simp only [hU, sum_div, ← mul_div_assoc, mul_sum]
      exact sum_comm
    have hdiff (u : (ZMod m)ˣ) :
        U u-ablClassMean U = ∑ t ∈ T, w t*(V t u-ablClassMean (V t)) := by
      simp only [hU,hmU,mul_sub,sum_sub_distrib]
    unfold ablClassVariance
    change (∑ u : (ZMod m)ˣ, ‖U u-ablClassMean U‖^2) ≤ _
    simp_rw [hdiff]
    refine (sum_le_sum (fun u _ => norm_weighted_sq T w (fun t => V t u-ablClassMean (V t)))).trans_eq ?_
    rw [← mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (ZMod m)ˣ)) (t := T)]
    congr 1
    exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
  · simp [hbClassVar,hm]

set_option maxHeartbeats 1000000 in

 
theorem sum_weighted_aux_variance {H N E Q A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q)
    (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 A η a)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (w : ℕ → ℂ) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), w t * hbMasked t a n)) ≤
        (∑ t ∈ T, ‖w t‖)^2 * ((N:ℝ)^2/Real.log H^A) := by
  let B := ∑ t ∈ T, ‖w t‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  let R (e : ℕ) := S.filter (fun q => q.Coprime e)
  let V (e q t : ℕ) := hbClassVar (q*e) (Ioc N (2*N)) (hbMasked t a)
  have hV (e q t : ℕ) : 0 ≤ V e q t := hbClassVar_nonneg _ _ _
  have hrow (e q : ℕ) :
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), w t*hbMasked t a n) ≤
      B * ∑ t ∈ T, ‖w t‖*V e q t := by
    have hw := variance_sum_le (T.filter (fun t => t.Coprime e)) (Ioc N (2*N)) (q*e)
      w (fun t => hbMasked t a)
    change _ ≤ (∑ t ∈ T.filter (fun t => t.Coprime e), ‖w t‖) *
      ∑ t ∈ T.filter (fun t => t.Coprime e), ‖w t‖*V e q t at hw
    refine hw.trans ?_
    apply mul_le_mul
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        mul_nonneg (norm_nonneg _) (hV e q t))
    · exact sum_nonneg fun t _ => mul_nonneg (norm_nonneg _) (hV e q t)
    · exact hB
  refine (sum_le_sum (fun e _ => sum_le_sum fun q _ => hrow e q)).trans ?_
  have heq :
      (∑ e ∈ auxModuli E, ∑ q ∈ R e, B * ∑ t ∈ T, ‖w t‖ * V e q t) =
        B * ∑ t ∈ T, ‖w t‖ * ∑ e ∈ auxModuli E, ∑ q ∈ R e, V e q t := by
    simp only [← mul_sum]
    congr 1
    have hflip (e : ℕ) :
        (∑ q ∈ R e, ∑ t ∈ T, ‖w t‖ * V e q t) =
        ∑ t ∈ T, ∑ q ∈ R e, ‖w t‖ * V e q t := sum_comm
    simp_rw [hflip]
    rw [sum_comm (s := auxModuli E) (t := T)]
    simp only [← mul_sum]
  rw [heq]
  calc
    _ ≤ B * ∑ t ∈ T, ‖w t‖*((N:ℝ)^2/Real.log H^A) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) hB
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact sum_aux_variance hE hQ S hS hgeom hBDH (mem_Ioc.mp (hT ht)).1 (mem_Ioc.mp (hT ht)).2
    _ = _ := by
      rw [← sum_mul]
      dsimp [B]
      ring

theorem divisor_reciprocal_budget {H J : ℕ} (hH : 0 < H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ t ∈ T, ‖β t/(t:ℂ)‖) ≤ (1+Real.log H)^(2^J) := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  calc
    _ ≤ ∑ t ∈ T, (fouvryTau (2^J) t : ℝ)/(t:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (hβ t ht).trans (by
        rw [← fouvryTau_two]
        exact_mod_cast fouvryTau_pow_le 2 J (mem_Ioc.mp (hT ht)).1.ne')
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans (by
      simpa only [Nat.floor_natCast] using sum_fouvryTau_div_le_real (2^J) hH')

 
theorem sum_divisor_aux_variance {H N E Q A J : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hH : 0 < H) (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q) (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 (A+2*2^J+1) η a)
    (hlog : (2:ℝ)^(2*2^J : ℕ) ≤ Real.log H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), β t/(t:ℂ) * hbMasked t a n)) ≤
      (N:ℝ)^2 / Real.log H^A := by
  have hl : 1 ≤ Real.log H := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hlog
  have hbase := divisor_reciprocal_budget hH T hT β hβ
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log H)
    (by linarith : 1+Real.log H ≤ 2*Real.log H) (2^J)
  have hL₁ : 0 ≤ ∑ t ∈ T, ‖β t/(t:ℂ)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hsq := pow_le_pow_left₀ hL₁ (hbase.trans hp) 2
  rw [← pow_mul, Nat.mul_comm (2^J) 2, mul_pow] at hsq
  have hsq' := hsq.trans (mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ Real.log H^(2*2^J : ℕ)))
  refine (sum_weighted_aux_variance hE hQ S hS hgeom hBDH T hT (fun t => β t/(t:ℂ))).trans ?_
  refine (mul_le_mul_of_nonneg_right hsq' (by positivity)).trans_eq ?_
  simp only [pow_add, pow_one]
  field_simp [show Real.log H ≠ 0 by linarith]

end Chen1715.BD
end

end PartBDWeighted
