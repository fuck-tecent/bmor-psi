import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMinor
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.LinearAndWeyl

noncomputable section
open Finset
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticDifference

namespace KawadaWooley.QuinticVaughanMinor

/-- The quartic phase after the positive shift h in a fifth-power monomial. -/
def shiftPhase (α : ℝ) (h : ℤ) (x : ℝ) := α*((x+(h:ℝ))^5-x^5)

def threeBox (N : ℕ) := Fintype.piFinset (fun _ : Fin 3 => Icc (-(N:ℤ)) N)

private theorem difference_interval {k : ℕ} (A B : ℤ) (u : Fin k → ℤ) :
    ∃ l r : ℤ, weylInterval A B u = Ioc l r ∧ r-l ≤ max 0 (B-A) := by
  induction k with
  | zero => exact ⟨A,B,rfl,le_max_right _ _⟩
  | succ k ih =>
    obtain ⟨l,r,he,hl⟩ := ih (fun i => u i.succ)
    refine ⟨max l (l-u 0), min r (r-u 0), ?_, ?_⟩
    · rw [weylInterval, he]
      ext t
      simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
      omega
    · omega

/-- Three more differences of the first fifth-power difference yield the frequency 120αhuvw. -/
theorem quartic_triple_difference (α : ℝ) (h : ℤ) (u : Fin 3 → ℤ) (x : ℝ) :
    iterForwardDiff (fun i => (u i:ℝ)) (shiftPhase α h) x =
    iterForwardDiff (fun i => (u i:ℝ)) (shiftPhase α h) 0 + (α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ))*x := by
  simp only [iterForwardDiff, forwardDiff, shiftPhase, show (0:Fin 2).succ = 1 by decide, show (0:Fin 1).succ = 1 by decide, show (1:Fin 2).succ = 2 by decide]
  ring

private theorem inner_linear_bound (α : ℝ) (h : ℤ) (u : Fin 3 → ℤ) (A B : ℤ) (N : ℕ)
    (hlen : B-A ≤ N) :
    ‖∑ x ∈ weylInterval A B u, e (iterForwardDiff (fun i => (u i:ℝ)) (shiftPhase α h) (x:ℝ))‖ ≤
    linearExpBound (N:ℝ) (α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ)) := by
  obtain ⟨l,r,he,hl⟩ := difference_interval A B u
  rw [he]
  by_cases hr : l ≤ r
  · let θ := α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ)
    let b := iterForwardDiff (fun i => (u i:ℝ)) (shiftPhase α h) 0
    have hh : (∑ x ∈ Ioc l r, e (iterForwardDiff (fun i => (u i:ℝ)) (shiftPhase α h) (x:ℝ))) =
        e b * ∑ x ∈ Ioc l r, e (θ*(x:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (congrArg e (quartic_triple_difference α h u x)).trans (e_add _ _)
    rw [hh, norm_mul, norm_e, one_mul]
    exact norm_sum_Ioc_int_e_le_linearExpBound θ hr (by omega)
  · rw [Ioc_eq_empty (by omega : ¬ l < r), sum_empty, norm_zero]
    exact linearExpBound_nonneg (Nat.cast_nonneg _) _

/-- The Weyl eighth-power estimate for each shift and any subinterval of length at most N. -/
theorem quartic_slice_eighth (α : ℝ) (h : ℤ) (M n N : ℕ) (hn : n ≤ N) :
    ‖∑ x ∈ Ioc M (M+n), e (shiftPhase α h (x:ℝ))‖ ^ 8 ≤
    (2*(N:ℝ))^4 * ∑ u ∈ threeBox N, linearExpBound N (α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ)) := by
  have hpos (u : Fin 3 → ℤ) : 0 ≤ linearExpBound N (α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ)) :=
    linearExpBound_nonneg (Nat.cast_nonneg _) _
  by_cases hn0 : n = 0
  · subst n
    simpa using (mul_nonneg (show 0 ≤ (2*(N:ℝ))^4 by positivity)
      (Finset.sum_nonneg fun u (_ : u ∈ threeBox N) => hpos u))
  have hweyl := weyl_squaring_ineq 3 (shiftPhase α h) M n (by omega)
  norm_num only [Nat.reducePow, Nat.reduceSub, pow_one] at hweyl
  apply hweyl.trans
  apply mul_le_mul
  · gcongr
  · calc _ ≤ ∑ u ∈ threeBox n, linearExpBound N (α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ)) :=
           Finset.sum_le_sum fun u _ => inner_linear_bound α h u _ _ N (by omega)
         _ ≤ _ := by
           apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => hpos u)
           intro u hu
           refine Fintype.mem_piFinset.mpr fun i => ?_
           have hv := mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
           exact mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · positivity

/-- Hölder applied over the permitted first shifts. -/
theorem aggregate_slices (α : ℝ) (S : Finset ℤ) (M n : ℤ → ℕ) (N : ℕ)
    (hn : ∀ h ∈ S, n h ≤ N) :
    ‖∑ h ∈ S, ∑ x ∈ Ioc (M h) (M h + n h), e (shiftPhase α h (x:ℝ))‖^8 ≤
    (S.card:ℝ)^7 * (2*N)^4 * ∑ h ∈ S, ∑ u ∈ threeBox N,
      linearExpBound N (α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ)) := by
  let F := fun h => ∑ x ∈ Ioc (M h) (M h + n h), e (shiftPhase α h (x:ℝ))
  calc ‖∑ h ∈ S, F h‖^8 ≤ (∑ h ∈ S, ‖F h‖)^8 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 8
       _ ≤ (S.card:ℝ)^7 * ∑ h ∈ S, ‖F h‖^8 := pow_sum_le_card_mul_sum_pow (fun _ _ => norm_nonneg _) 7
       _ ≤ (S.card:ℝ)^7 * ∑ h ∈ S, (2*(N:ℝ))^4 * ∑ u ∈ threeBox N,
           linearExpBound N (α*120*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)*(u 2:ℝ)) :=
         mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => quartic_slice_eighth α h _ _ N (hn _ hh)) (by positivity)
       _ = _ := by rw [← Finset.mul_sum]; ring

def quad (z : ℤ × (Fin 3 → ℤ)) : ℕ :=
  z.1.natAbs * (z.2 0).natAbs * (z.2 1).natAbs * (z.2 2).natAbs

def packed (z : ℤ × (Fin 3 → ℤ)) : Fin 4 → ℤ := Fin.cons z.1 z.2

private theorem quad_packed (z : ℤ × (Fin 3 → ℤ)) :
    ∏ i, (packed z i).natAbs = quad z := by
  simp [packed, quad, Fin.prod_univ_succ, mul_assoc]

private theorem quad_fiber_le {U : ℕ} {T : Finset (ℤ × (Fin 3 → ℤ))}
    (hT : ∀ z ∈ T, ∀ i, packed z i ∈ Icc (-(U:ℤ)) U) {r : ℕ} (hr : 1 ≤ r) :
    ((T.filter fun z => quad z = r).card) ≤ 16 * r.divisors.card^3 := by
  let V := Fintype.piFinset (fun _ : Fin 4 => Icc (-(U:ℤ)) U)
  have hc : (T.filter fun z => quad z = r).card ≤
      (V.filter fun v => ∏ i, (v i).natAbs = r).card := by
    apply card_le_card_of_injOn packed
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hT _ hz), (quad_packed _).trans he⟩
    · intro x _ y _ h
      apply Prod.ext
      · simpa [packed] using congrFun h 0
      · funext i
        simpa [packed] using congrFun h i.succ
  exact hc.trans (card_int_tuples_prod_natAbs_eq_le 4 U r (by decide) hr)

private theorem abs_linear (N : ℕ) (α : ℝ) (z : ℤ × (Fin 3 → ℤ)) :
    linearExpBound N (α*120*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ)*(z.2 2:ℝ)) =
    linearExpBound N (α*((120*quad z:ℕ):ℝ)) := by
  let b : ℤ := z.1 * z.2 0 * z.2 1 * z.2 2
  have he : b.natAbs = quad z := by simp [b,quad,Int.natAbs_mul]
  have ha : |(b:ℝ)| = (quad z:ℝ) := by rw [← he, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hf : α*120*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ)*(z.2 2:ℝ) = α*(120*(b:ℝ)) := by simp [b]; ring
  rw [hf]
  push_cast
  rw [← ha]
  by_cases hb : 0 ≤ (b:ℝ)
  · rw [abs_of_nonneg hb]
  · rw [abs_of_neg (lt_of_not_ge hb), mul_neg, mul_neg, linearExpBound_neg]

/-- Vaughan's grouping of the nonzero frequencies 120huvw. Only products up to R are summed.
The argument allows a proper subset of the full quad box, so R can be H*N³. -/
theorem nonzero_frequency_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N U R q : ℕ) (a : ℤ) (α : ℝ) (T : Finset (ℤ × (Fin 3 → ℤ))),
      1 ≤ q → a.natAbs.Coprime q → |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      (∀ z ∈ T, ∀ i, packed z i ∈ Icc (-(U:ℤ)) U) →
      (∀ z ∈ T, quad z ∈ Icc 1 R) →
      (∑ z ∈ T, linearExpBound N (α*120*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ)*(z.2 2:ℝ))) ≤
      (16*(C*(R:ℝ)^δ)^3)*9*
        (((120*R:ℕ):ℝ)+q) * Real.log (2*q) +
      (16*(C*(R:ℝ)^δ)^3)*9*(((120*R:ℕ):ℝ)*N/q) := by
  obtain ⟨C,hC,hdiv⟩ := card_divisors_le_rpow hδ
  refine ⟨C,hC,?_⟩
  intro N U R q a α T hq hcop hα hT hR
  let D := 16*(C*(R:ℝ)^δ)^3
  let L := fun r : ℕ => linearExpBound N (α*(r:ℝ))
  have hL (r : ℕ) : 0 ≤ L r := linearExpBound_nonneg (Nat.cast_nonneg N) _
  have hD : 0 ≤ D := by dsimp [D];positivity
  simp_rw [abs_linear]
  change (∑ z ∈ T, L (120*quad z)) ≤ _
  have hgroup : (∑ z ∈ T, L (120*quad z)) ≤ D*(∑ r ∈ Icc 1 R, L (120*r)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hconst : (∑ z ∈ T.filter (fun z => quad z = r), L (120*quad z)) =
        ((T.filter (fun z => quad z = r)).card:ℝ) * L (120*r) := by
      rw [Finset.sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]]
      simp
    rw [hconst]
    apply mul_le_mul_of_nonneg_right _ (hL _)
    have hrc := quad_fiber_le hT (mem_Icc.mp hr).1
    have hr' := (hdiv r (mem_Icc.mp hr).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg r) (show (r:ℝ) ≤ (R:ℝ) by exact_mod_cast (mem_Icc.mp hr).2) hδ.le) hC.le)
    calc _ ≤ ((16*r.divisors.card^3 : ℕ):ℝ) := by exact_mod_cast hrc
         _ ≤ _ := by
           change _ ≤ 16*(C*(R:ℝ)^δ)^3
           push_cast
           gcongr
  have hmult : (∑ r ∈ Icc 1 R, L (120*r)) ≤ ∑ v ∈ Icc 1 (120*R), L v := by
    have he : (∑ r ∈ Icc 1 R, L (120*r)) = ∑ v ∈ (Icc 1 R).image (fun r => 120*r), L v := by
      rw [sum_image]
      intro _ _ _ _ h
      exact Nat.mul_left_cancel (by decide : 0 < 120) h
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hL r)
    rintro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨hl,hr⟩ := mem_Icc.mp hr
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hlin := sum_Icc_linearExpBound_le hq hcop hα (120*R) (Nat.cast_nonneg N)
  apply (hgroup.trans (mul_le_mul_of_nonneg_left (hmult.trans hlin) hD)).trans_eq
  unfold D
  ring


end KawadaWooley.QuinticVaughanMinor
