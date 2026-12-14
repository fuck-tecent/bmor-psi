import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDifference
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.LinearAndWeyl

noncomputable section
open Finset
open AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticDifference

namespace KawadaWooley.QuarticMinor

def cubic (α : ℝ) (h : ℤ) (x : ℝ) : ℝ :=
  α * (4*(h:ℝ)*x^3 + 6*(h:ℝ)^2*x^2 + 4*(h:ℝ)^3*x + (h:ℝ)^4)

def twoBox (N : ℕ) := Fintype.piFinset (fun _ : Fin 2 => Icc (-(N:ℤ)) N)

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

/-- Two more differences of the first quartic difference yield the frequency 24αhuv. -/
theorem cubic_double_difference (α : ℝ) (h : ℤ) (u : Fin 2 → ℤ) (x : ℝ) :
    iterForwardDiff (fun i => (u i:ℝ)) (cubic α h) x =
    iterForwardDiff (fun i => (u i:ℝ)) (cubic α h) 0 + (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ))*x := by
  simp only [iterForwardDiff, forwardDiff, cubic, show (0:Fin 1).succ = 1 by decide]
  ring

private theorem inner_linear_bound (α : ℝ) (h : ℤ) (u : Fin 2 → ℤ) (A B : ℤ) (N : ℕ)
    (hlen : B-A ≤ N) :
    ‖∑ x ∈ weylInterval A B u, e (iterForwardDiff (fun i => (u i:ℝ)) (cubic α h) (x:ℝ))‖ ≤
    linearExpBound (N:ℝ) (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)) := by
  obtain ⟨l,r,he,hl⟩ := difference_interval A B u
  rw [he]
  by_cases hr : l ≤ r
  · let θ := α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)
    let b := iterForwardDiff (fun i => (u i:ℝ)) (cubic α h) 0
    have hh : (∑ x ∈ Ioc l r, e (iterForwardDiff (fun i => (u i:ℝ)) (cubic α h) (x:ℝ))) =
        e b * ∑ x ∈ Ioc l r, e (θ*(x:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (congrArg e (cubic_double_difference α h u x)).trans (e_add _ _)
    rw [hh, norm_mul, norm_e, one_mul]
    exact norm_sum_Ioc_int_e_le_linearExpBound θ hr (by omega)
  · rw [Ioc_eq_empty (by omega : ¬ l < r), sum_empty, norm_zero]
    exact linearExpBound_nonneg (Nat.cast_nonneg _) _

/-- The Weyl fourth-power estimate for each shift and any subinterval of length at most N. -/
theorem cubic_slice_fourth (α : ℝ) (h : ℤ) (M n N : ℕ) (hn : n ≤ N) :
    ‖∑ x ∈ Ioc M (M+n), e (cubic α h (x:ℝ))‖ ^ 4 ≤
    2*(N:ℝ) * ∑ u ∈ twoBox N, linearExpBound N (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)) := by
  have hpos (u : Fin 2 → ℤ) : 0 ≤ linearExpBound N (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)) :=
    linearExpBound_nonneg (Nat.cast_nonneg _) _
  by_cases hn0 : n = 0
  · subst n
    simpa using (mul_nonneg (show 0 ≤ 2*(N:ℝ) by positivity)
      (Finset.sum_nonneg fun u (_ : u ∈ twoBox N) => hpos u))
  have hweyl := weyl_squaring_ineq 2 (cubic α h) M n (by omega)
  norm_num only [Nat.reducePow, Nat.reduceSub, pow_one] at hweyl
  apply hweyl.trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num)
  · calc _ ≤ ∑ u ∈ twoBox n, linearExpBound N (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)) :=
           Finset.sum_le_sum fun u _ => inner_linear_bound α h u _ _ N (by omega)
         _ ≤ _ := by
           apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => hpos u)
           intro u hu
           refine Fintype.mem_piFinset.mpr fun i => ?_
           have hv := mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
           exact mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · positivity

/-- Cauchy applied twice over the permitted first shifts. -/
theorem aggregate_slices (α : ℝ) (S : Finset ℤ) (M n : ℤ → ℕ) (N : ℕ)
    (hn : ∀ h ∈ S, n h ≤ N) :
    ‖∑ h ∈ S, ∑ x ∈ Ioc (M h) (M h + n h), e (cubic α h (x:ℝ))‖^4 ≤
    (S.card:ℝ)^3 * (2*N) * ∑ h ∈ S, ∑ u ∈ twoBox N,
      linearExpBound N (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)) := by
  let F := fun h => ∑ x ∈ Ioc (M h) (M h + n h), e (cubic α h (x:ℝ))
  calc ‖∑ h ∈ S, F h‖^4 ≤ (∑ h ∈ S, ‖F h‖)^4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 4
       _ ≤ (S.card:ℝ)^3 * ∑ h ∈ S, ‖F h‖^4 := pow_sum_le_card_mul_sum_pow (fun _ _ => norm_nonneg _) 3
       _ ≤ (S.card:ℝ)^3 * ∑ h ∈ S, 2*(N:ℝ) * ∑ u ∈ twoBox N,
           linearExpBound N (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)) :=
         mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => cubic_slice_fourth α h _ _ N (hn _ hh)) (by positivity)
       _ = _ := by rw [← Finset.mul_sum]; ring

def allowedShifts (P W : ℝ) := (Icc (-⌊cutoff P W⌋) ⌊cutoff P W⌋).erase 0

def sliceStart (P : ℝ) (h : ℤ) := ⌊P⌋₊ + (-h).toNat
def sliceLength (P : ℝ) (h : ℤ) := ⌊2*P⌋₊ - h.toNat - sliceStart P h

private theorem shift_slices (P W : ℝ) (z : ℕ × ℤ) :
    z ∈ shifts P W ↔ z.2 ∈ allowedShifts P W ∧
    z.1 ∈ Ioc (sliceStart P z.2) (sliceStart P z.2 + sliceLength P z.2) := by
  classical
  rw [shifts, Finset.mem_filter, Finset.mem_product]
  rcases z with ⟨x,h⟩
  simp only [allowedShifts, KawadaWooley.QuarticRanges.dyadic,
    mem_Ioc, mem_image, mem_erase, sliceStart, sliceLength]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hh⟩,hn,⟨y,⟨hc,hd⟩,he⟩⟩
    exact ⟨⟨hn,hh⟩,by omega,by omega⟩
  · rintro ⟨⟨hn,hh⟩,hl,hr⟩
    refine ⟨⟨⟨by omega,by omega⟩,hh⟩,hn,((x:ℤ)+h).toNat, ⟨by omega,by omega⟩,by omega⟩

theorem kernel_as_slices (P W α : ℝ) :
    shortKernel P W α = ∑ h ∈ allowedShifts P W, ∑ x ∈ Ioc (sliceStart P h)
      (sliceStart P h + sliceLength P h), e (cubic α h (x:ℝ)) := by
  rw [kernel_eq_cubic]
  refine (sum_finset_product_right (shifts P W) (allowedShifts P W)
    (fun h => Ioc (sliceStart P h) (sliceStart P h + sliceLength P h)) (shift_slices P W)).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro x _
  unfold cubic cubicPhase
  push_cast
  rfl

theorem kernel_three_frequency_bound (P W α : ℝ) (N : ℕ)
    (hN : ⌊2*P⌋₊ - ⌊P⌋₊ ≤ N) :
    ‖shortKernel P W α‖^4 ≤ ((allowedShifts P W).card:ℝ)^3 * (2*N) *
      ∑ h ∈ allowedShifts P W, ∑ u ∈ twoBox N,
        linearExpBound N (α*24*(h:ℝ)*(u 0:ℝ)*(u 1:ℝ)) := by
  rw [kernel_as_slices]
  apply aggregate_slices
  intro h _
  unfold sliceLength sliceStart
  omega

private def triple (z : ℤ × (Fin 2 → ℤ)) : ℕ :=
  z.1.natAbs * (z.2 0).natAbs * (z.2 1).natAbs

private def packed (z : ℤ × (Fin 2 → ℤ)) : Fin 3 → ℤ := Fin.cons z.1 z.2

private theorem triple_packed (z : ℤ × (Fin 2 → ℤ)) :
    ∏ i, (packed z i).natAbs = triple z := by
  simp [packed, triple, Fin.prod_univ_succ, mul_assoc]

private theorem triple_fiber_le {U : ℕ} {T : Finset (ℤ × (Fin 2 → ℤ))}
    (hT : ∀ z ∈ T, ∀ i, packed z i ∈ Icc (-(U:ℤ)) U) {r : ℕ} (hr : 1 ≤ r) :
    ((T.filter fun z => triple z = r).card) ≤ 8 * r.divisors.card^2 := by
  let V := Fintype.piFinset (fun _ : Fin 3 => Icc (-(U:ℤ)) U)
  have hc : (T.filter fun z => triple z = r).card ≤
      (V.filter fun v => ∏ i, (v i).natAbs = r).card := by
    apply card_le_card_of_injOn packed
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hT _ hz), (triple_packed _).trans he⟩
    · intro x _ y _ h
      apply Prod.ext
      · simpa [packed] using congrFun h 0
      · funext i
        simpa [packed] using congrFun h i.succ
  exact hc.trans (card_int_tuples_prod_natAbs_eq_le 3 U r (by decide) hr)

private theorem abs_linear (N : ℕ) (α : ℝ) (z : ℤ × (Fin 2 → ℤ)) :
    linearExpBound N (α*24*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ)) =
    linearExpBound N (α*((24*triple z:ℕ):ℝ)) := by
  let b : ℤ := z.1 * z.2 0 * z.2 1
  have he : b.natAbs = triple z := by simp [b,triple,Int.natAbs_mul]
  have ha : |(b:ℝ)| = (triple z:ℝ) := by rw [← he, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hf : α*24*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ) = α*(24*(b:ℝ)) := by simp [b]; ring
  rw [hf]
  push_cast
  rw [← ha]
  by_cases hb : 0 ≤ (b:ℝ)
  · rw [abs_of_nonneg hb]
  · rw [abs_of_neg (lt_of_not_ge hb), mul_neg, mul_neg, linearExpBound_neg]

/-- Vaughan's grouping of the nonzero frequencies 24huv. Only products up to R are summed.
The argument allows a proper subset of the full triple box, so R can be H*N². -/
theorem nonzero_frequency_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N U R q : ℕ) (a : ℤ) (α : ℝ) (T : Finset (ℤ × (Fin 2 → ℤ))),
      1 ≤ q → a.natAbs.Coprime q → |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      (∀ z ∈ T, ∀ i, packed z i ∈ Icc (-(U:ℤ)) U) →
      (∀ z ∈ T, triple z ∈ Icc 1 R) →
      (∑ z ∈ T, linearExpBound N (α*24*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ))) ≤
      (8*(C*(R:ℝ)^δ)^2)*9*
        (((24*R:ℕ):ℝ)+q) * Real.log (2*q) +
      (8*(C*(R:ℝ)^δ)^2)*9*(((24*R:ℕ):ℝ)*N/q) := by
  obtain ⟨C,hC,hdiv⟩ := card_divisors_le_rpow hδ
  refine ⟨C,hC,?_⟩
  intro N U R q a α T hq hcop hα hT hR
  let D := 8*(C*(R:ℝ)^δ)^2
  let L := fun r : ℕ => linearExpBound N (α*(r:ℝ))
  have hL (r : ℕ) : 0 ≤ L r := linearExpBound_nonneg (Nat.cast_nonneg N) _
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (sq_nonneg _)
  simp_rw [abs_linear]
  change (∑ z ∈ T, L (24*triple z)) ≤ _
  have hgroup : (∑ z ∈ T, L (24*triple z)) ≤ D*(∑ r ∈ Icc 1 R, L (24*r)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hconst : (∑ z ∈ T.filter (fun z => triple z = r), L (24*triple z)) =
        ((T.filter (fun z => triple z = r)).card:ℝ) * L (24*r) := by
      rw [Finset.sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]]
      simp
    rw [hconst]
    apply mul_le_mul_of_nonneg_right _ (hL _)
    have hrc := triple_fiber_le hT (mem_Icc.mp hr).1
    have hr' := (hdiv r (mem_Icc.mp hr).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg r) (show (r:ℝ) ≤ (R:ℝ) by exact_mod_cast (mem_Icc.mp hr).2) hδ.le) hC.le)
    calc _ ≤ ((8*r.divisors.card^2 : ℕ):ℝ) := by exact_mod_cast hrc
         _ ≤ _ := by
           change _ ≤ 8*(C*(R:ℝ)^δ)^2
           push_cast
           gcongr
  have hmult : (∑ r ∈ Icc 1 R, L (24*r)) ≤ ∑ v ∈ Icc 1 (24*R), L v := by
    have he : (∑ r ∈ Icc 1 R, L (24*r)) = ∑ v ∈ (Icc 1 R).image (fun r => 24*r), L v := by
      rw [sum_image]
      intro _ _ _ _ h
      exact Nat.mul_left_cancel (by decide : 0 < 24) h
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hL r)
    rintro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨hl,hr⟩ := mem_Icc.mp hr
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hlin := sum_Icc_linearExpBound_le hq hcop hα (24*R) (Nat.cast_nonneg N)
  apply (hgroup.trans (mul_le_mul_of_nonneg_left (hmult.trans hlin) hD)).trans_eq
  unfold D
  ring

private theorem two_zero_card (N : ℕ) :
    ((twoBox N).filter (fun u => u 0 = 0 ∨ u 1 = 0)).card ≤ 4*N+2 := by
  let A := Icc (-(N:ℤ)) N
  have hA : A.card = 2*N+1 := by simp [A,Int.card_Icc]; omega
  have h0 : ((twoBox N).filter fun u => u 0 = 0).card ≤ A.card := by
    apply card_le_card_of_injOn (fun u => u 1)
    · intro u hu
      exact Fintype.mem_piFinset.mp (mem_filter.mp hu).1 1
    · intro u hu v hv he
      funext i
      fin_cases i
      · exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      · exact he
  have h1 : ((twoBox N).filter fun u => u 1 = 0).card ≤ A.card := by
    apply card_le_card_of_injOn (fun u => u 0)
    · intro u hu
      exact Fintype.mem_piFinset.mp (mem_filter.mp hu).1 0
    · intro u hu v hv he
      funext i
      fin_cases i
      · exact he
      · exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  rw [Finset.filter_or]
  exact (card_union_le _ _).trans (by omega)

/-- The minor-arc estimate before extracting a fourth root. The zero-product term has
order H*N², and all nonzero frequency products satisfy |huv| ≤ H*N². -/
theorem vaughan_kernel_fourth {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P W α : ℝ) (a : ℤ) (q N H : ℕ),
    ⌊2*P⌋₊-⌊P⌋₊ ≤ N → ⌊cutoff P W⌋ ≤ (H:ℤ) →
    1 ≤ q → a.natAbs.Coprime q → |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
    let R := H*N^2
    ‖shortKernel P W α‖^4 ≤ ((allowedShifts P W).card:ℝ)^3 * (2*N) *
      (((allowedShifts P W).card:ℝ)*(4*N+2)*N +
       (8*(C*(R:ℝ)^δ)^2)*9*((((24*R:ℕ):ℝ)+q)*Real.log (2*q)+((24*R:ℕ):ℝ)*N/q)) := by
  obtain ⟨C,hC,hfreq⟩ := nonzero_frequency_bound hδ
  refine ⟨C,hC,?_⟩
  intro P W α a q N H hN hH hq hcop hα
  let S := allowedShifts P W
  let Z := S ×ˢ twoBox N
  let F := fun z : ℤ × (Fin 2 → ℤ) => linearExpBound N (α*24*(z.1:ℝ)*(z.2 0:ℝ)*(z.2 1:ℝ))
  let R := H*N^2
  have hs {h : ℤ} (hh : h ∈ S) : h.natAbs ≤ H ∧ h ≠ 0 := by
    obtain ⟨hn,hv⟩ := mem_erase.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hv
    exact ⟨by omega,hn⟩
  have hu {u : Fin 2 → ℤ} (hh : u ∈ twoBox N) (i : Fin 2) : (u i).natAbs ≤ N := by
    obtain ⟨hl,hv⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hh i)
    omega
  have hzcard : (Z.filter fun z => triple z = 0).card ≤ S.card * (4*N+2) := by
    have hincl : Z.filter (fun z => triple z = 0) ⊆
        S ×ˢ ((twoBox N).filter fun u => u 0 = 0 ∨ u 1 = 0) := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hh,hh'⟩ := mem_product.mp hz
      refine mem_product.mpr ⟨hh,mem_filter.mpr ⟨hh',?_⟩⟩
      simpa [triple, mul_eq_zero, (hs hh).2, or_assoc] using he
    exact (card_le_card hincl).trans (by rw [card_product]; exact Nat.mul_le_mul_left _ (two_zero_card N))
  have hzsum : (∑ z ∈ Z.filter (fun z => triple z = 0), F z) ≤ (S.card:ℝ)*(4*N+2)*N := by
    calc _ ≤ ∑ _z ∈ Z.filter (fun z => triple z = 0), (N:ℝ) :=
           sum_le_sum fun z _ => linearExpBound_le_left _ _
         _ = ((Z.filter (fun z => triple z = 0)).card:ℝ)*N := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hzcard) (Nat.cast_nonneg _)
  let T := Z.filter (fun z => ¬ triple z = 0)
  have hT {z} (hz : z ∈ T) := mem_product.mp (mem_filter.mp hz).1
  have hbox : ∀ z ∈ T, ∀ i, packed z i ∈ Icc (-((H+N:ℕ):ℤ)) (H+N:ℕ) := by
    intro z hz i
    obtain ⟨hh,hv⟩ := hT hz
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := (hs hh).1
      simp only [packed,Fin.cons_zero,mem_Icc,Nat.cast_add]
      omega
    · have h := hu hv j
      simp only [packed,Fin.cons_succ,mem_Icc,Nat.cast_add]
      omega
  have hR : ∀ z ∈ T, triple z ∈ Icc 1 R := by
    intro z hz
    obtain ⟨hh,hv⟩ := hT hz
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mem_filter.mp hz).2,?_⟩
    have h := Nat.mul_le_mul (Nat.mul_le_mul (hs hh).1 (hu hv 0)) (hu hv 1)
    simpa only [triple,R,pow_two,mul_assoc] using h
  have hsum := hfreq N (H+N) R q a α T hq hcop hα hbox hR
  apply (kernel_three_frequency_bound P W α N hN).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ h ∈ S, ∑ u ∈ twoBox N, F (h,u)) ≤ _
  rw [← sum_product']
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun z => triple z = 0) F]
  change (∑ z ∈ Z.filter (fun z => triple z = 0), F z) + (∑ z ∈ T, F z) ≤ _
  apply (add_le_add hzsum hsum).trans_eq
  dsimp only [S,R]
  ring

private theorem bound_fourth_rhs {S H N R A B q C D V Y : ℝ} (hS : 0 ≤ S) (hs : S ≤ 3*H)
    (hH : 1 ≤ H) (hN : 1 ≤ N) (hR : R=H*N^2) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hq : N ≤ q) (hq' : q ≤ A*R) (hC : 0 < C) (hD : 0 < D)
    (hV0 : 0 ≤ V) (hV : V ≤ B) (hY0 : 0 ≤ Y) (hY : Y ≤ D*B) :
    S^3*(2*N)*(S*(4*N+2)*N + 8*(C*V)^2*9*((24*R+q)*Y+24*R*N/q)) ≤
    54*(18+72*C^2*((24+A)*D+24))*H^4*N^3*B^4 := by
  have hH0 : 0 ≤ H := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hq0 : 0 < q := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hAR : 24*R+q ≤ (24+A)*R := by linarith
  have hadd : (24*R+q)*Y + 24*R*N/q ≤ ((24+A)*D+24)*R*B := by
    have h1 := mul_le_mul hAR hY hY0 (by positivity : 0 ≤ (24+A)*R)
    have h2 : 24*R*N/q ≤ 24*R := (div_le_iff₀ hq0).mpr (by gcongr)
    have h3 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 24*R)
    linarith only [h1,h2,h3]
  have hdiag : S*(4*N+2)*N ≤ 18*R := by
    rw [hR]
    have he := mul_le_mul hs (show 4*N+2 ≤ 6*N by linarith) (by positivity) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right he hN0]
  have hB3 : B^3 ≤ B^4 := by exact pow_le_pow_right₀ hB (by decide)
  have hB4 : 1 ≤ B^4 := one_le_pow₀ hB
  have ho : 8*(C*V)^2*9*((24*R+q)*Y+24*R*N/q) ≤
      (72*C^2*((24+A)*D+24))*R*B^4 := by
    calc _ ≤ 8*(C*B)^2*9*(((24+A)*D+24)*R*B) := by gcongr
         _ = (72*C^2*((24+A)*D+24))*R*B^3 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hB3 (by positivity)
  have hd' : S*(4*N+2)*N ≤ 18*R*B^4 := by
    exact hdiag.trans (le_mul_of_one_le_right (by positivity) hB4)
  calc _ ≤ (3*H)^3*(2*N)*((18+72*C^2*((24+A)*D+24))*R*B^4) := by
          apply mul_le_mul
          · gcongr
          · linarith only [hd',ho]
          · positivity
          · positivity
       _ = _ := by rw [hR]; ring

/-- The pointwise quarter-power saving on Vaughan's minor arcs, using a reduced
approximant with denominator between N and A*H*N². -/
theorem vaughan_minor_arc {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P W α : ℝ) (a : ℤ) (q N H : ℕ),
      1 ≤ H → H ≤ N → ⌊2*P⌋₊-⌊P⌋₊ ≤ N → ⌊cutoff P W⌋ ≤ (H:ℤ) →
      N ≤ q → (q:ℝ) ≤ A*(H*N^2:ℕ) → a.natAbs.Coprime q → |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ‖shortKernel P W α‖ ≤ K*(H:ℝ)*(N:ℝ)^(3/4+ε) := by
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,h⟩ := vaughan_kernel_fourth hδ
  let D := (2*A)^δ/δ
  have hD : 0 < D := by dsimp [D]; positivity
  let K₀ := 54*(18+72*C^2*((24+A)*D+24))
  let K := max K₀ 1
  have hK : 1 ≤ K := le_max_right _ _
  refine ⟨K,by linarith,?_⟩
  intro P W α a q N H hH hHN hn hw hq hq' hc hα
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast le_trans hH hHN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hq0 : 1 ≤ q := by omega
  let R := H*N^2
  have hR : (R:ℝ) = (H:ℝ)*(N:ℝ)^2 := by simp [R]
  let B := (N:ℝ)^ε
  have hB : 1 ≤ B := Real.one_le_rpow hN hε.le
  have hV : (R:ℝ)^δ ≤ B := by
    have hr : (R:ℝ) ≤ (N:ℝ)^3 := by
      have hh : (H:ℝ) ≤ (N:ℝ) := by exact_mod_cast hHN
      rw [hR, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (N:ℝ))]
    have he : ((N:ℝ)^3)^δ = B := by
      rw [← Real.rpow_natCast_mul hN0.le 3]
      congr 1
      dsimp [δ]
      ring
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hr hδ.le).trans_eq he
  have hLog : Real.log (2*q) ≤ D*B := by
    have hi : (2*(q:ℝ))^δ ≤ (2*A)^δ * (R:ℝ)^δ := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 2*A) (Nat.cast_nonneg R)]
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      change 2*(q:ℝ) ≤ (2*A)*(R:ℝ)
      linarith
    calc _ ≤ (2*(q:ℝ))^δ/δ := Real.log_le_rpow_div (by positivity) hδ
         _ ≤ ((2*A)^δ*B)/δ := by gcongr; exact hi.trans (mul_le_mul_of_nonneg_left hV (by positivity))
         _ = _ := by unfold D; ring
  have hsize : ((allowedShifts P W).card:ℝ) ≤ 3*H := by
    have ht : allowedShifts P W ⊆ Icc (-(H:ℤ)) H := by
      intro x hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_erase.mp hx).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hh := card_le_card ht
    rw [Int.card_Icc] at hh
    exact_mod_cast (show (allowedShifts P W).card ≤ 3*H by omega)
  have hraw := h P W α a q N H hn hw hq0 hc hα
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq0
  have hy : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  have hbound := bound_fourth_rhs (Nat.cast_nonneg _) hsize hH' hN hR hA hB
    (show (N:ℝ) ≤ q by exact_mod_cast hq) hq' hC hD (Real.rpow_nonneg (Nat.cast_nonneg _) _) hV
    hy hLog
  have h4 : ‖shortKernel P W α‖^4 ≤ K₀*(H:ℝ)^4*(N:ℝ)^3*B^4 := by
    apply hraw.trans
    push_cast at hbound ⊢
    simpa only [hR,K₀] using hbound
  have hK4 : K₀ ≤ K^4 := (le_max_left _ _).trans (le_self_pow₀ hK (by decide))
  have hpow : ((N:ℝ)^(3/4+ε))^4 = (N:ℝ)^3*B^4 := by
    rw [Real.rpow_add hN0,mul_pow]
    congr 1
    rw [← Real.rpow_mul_natCast hN0.le (3/4:ℝ) 4]
    norm_num
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow,mul_pow,hpow]
  calc _ ≤ K₀*(H:ℝ)^4*(N:ℝ)^3*B^4 := h4
       _ ≤ K^4*(H:ℝ)^4*((N:ℝ)^3*B^4) := by
         have hg := mul_le_mul_of_nonneg_right hK4 (by positivity : 0 ≤ (H:ℝ)^4*(N:ℝ)^3*B^4)
         linarith only [hg]

/-- The minor-arc bound at all real dyadic scales for which the proven frequency
cutoff is at most D*P^ν. This includes each of the four steps leading to (4.11). -/
theorem vaughan_real_scale {ε A D ν : ℝ} (hε : 0 < ε) (hA : 1 ≤ A)
    (hD : 1 ≤ D) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P W α : ℝ) (a : ℤ) (q : ℕ),
      1 ≤ P → cutoff P W ≤ D*P^ν → P ≤ q → (q:ℝ) ≤ A*P^(ν+2) →
      a.natAbs.Coprime q → |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ‖shortKernel P W α‖ ≤ C*P^(ν+3/4+ε) := by
  obtain ⟨K,hK,h⟩ := vaughan_minor_arc hε hA
  refine ⟨K*(D+1)*2^(3/4+ε),by positivity,?_⟩
  intro P W α a q hp hcut hpq hq hc ha
  have hp0 : 0 < P := by linarith
  let X := P^ν
  let N := ⌈P⌉₊
  let H := min N ⌈D*X⌉₊
  have hx : 1 ≤ X := Real.one_le_rpow hp hν₀
  have hxp : X ≤ P := by
    calc X ≤ P^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hp hν₁
         _ = P := Real.rpow_one _
  have hn0 : P ≤ (N:ℝ) := Nat.le_ceil P
  have hH : X ≤ (H:ℝ) := by
    dsimp only [H]
    rw [Nat.cast_min]
    exact le_min (hxp.trans hn0) ((show X ≤ D*X by exact le_mul_of_one_le_left (by linarith) hD).trans (Nat.le_ceil _))
  have hH1 : 1 ≤ H := by exact_mod_cast hx.trans hH
  have hiN : (N:ℝ) ≤ 2*P := by linarith [Nat.ceil_lt_add_one hp0.le]
  have hiH : (H:ℝ) ≤ (D+1)*X := by
    have h := (show (H:ℝ) ≤ (⌈D*X⌉₊:ℝ) by exact_mod_cast min_le_right N ⌈D*X⌉₊)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D*X from mul_nonneg (by linarith) (by linarith))]
  have hw : ⌊cutoff P W⌋ ≤ (H:ℤ) := by
    have hle : cutoff P W ≤ (H:ℝ) := by
      dsimp only [H]
      rw [Nat.cast_min]
      exact le_min ((min_le_left _ _).trans hn0) (hcut.trans (Nat.le_ceil _))
    exact_mod_cast (Int.floor_le _).trans hle
  have hlen : ⌊2*P⌋₊ - ⌊P⌋₊ ≤ N := by
    have hfloor := Nat.floor_le (by linarith : 0 ≤ 2*P)
    have h1 := Nat.lt_floor_add_one P
    have h' : (⌊2*P⌋₊:ℝ) < ((⌊P⌋₊ + N + 1:ℕ):ℝ) := by push_cast; linarith
    have h'' : ⌊2*P⌋₊ < ⌊P⌋₊ + N + 1 := by exact_mod_cast h'
    omega
  have hq' : (q:ℝ) ≤ A * (H*N^2:ℕ) := by
    have eP : P^(ν+2) = X*P^2 := by
      dsimp [X]
      rw [← Real.rpow_two P,← Real.rpow_add hp0]
    rw [eP] at hq
    push_cast
    apply hq.trans
    gcongr
  have hh := h P W α a q N H hH1 (min_le_left _ _) hlen hw (Nat.ceil_le.mpr hpq) hq' hc ha
  calc _ ≤ K*(H:ℝ)*(N:ℝ)^(3/4+ε) := hh
       _ ≤ K*((D+1)*X)*(2*P)^(3/4+ε) := by gcongr
       _ = _ := by
         rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp0.le]
         unfold X
         have he : P^ν*P^(3/4+ε) = P^(ν+3/4+ε) := by
           rw [← Real.rpow_add hp0]
           congr 1
           ring
         rw [← he]
         ring

/-- On the first (4.11) diminishing range, ν=1/4. Thus Vaughan's
P^(1+ν-1/4+ε) minor-arc saving becomes precisely P^(1+ε). -/
theorem first_I5_minor {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P α : ℝ) (a : ℤ) (q : ℕ),
      1 ≤ P → P ≤ q → (q:ℝ) ≤ A*P^(9/4:ℝ) → a.natAbs.Coprime q →
      |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ‖shortKernel P (6*(2*KawadaWooley.QuarticRanges.size P 1)^4) α‖ ≤ C*P^(1+ε) := by
  obtain ⟨C,hC,h⟩ := vaughan_real_scale (D := 24) (ν := 1/4) hε hA (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro P α a q hp hpq hq hc ha
  have hcut := first_I5_cutoff (show 0 < P by linarith)
  have hq' : (q:ℝ) ≤ A*P^((1/4:ℝ)+2) := by norm_num; exact hq
  have he := h P _ α a q hp hcut hpq hq' hc ha
  norm_num at he
  exact he

/-- A witness-free quarter-power saving on the complementary arcs for an unequal
dyadic tail of r quartic sums with largest remaining scale at most P^μ. -/
theorem diminishing_range_minor_arcs {ε A μ : ℝ} (hε : 0 < ε) (hA : 2 ≤ A)
    (hμ₀ : 3/4 ≤ μ) (hμ₁ : μ ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P α : ℝ), 1 ≤ P →
      α ∈ AnalyticNumberTheory.AdditiveNumberTheory.minorArcs P (A*P^(4*μ-3+2)) →
      ‖shortKernel P (r*(2*P^μ)^4) α‖ ≤ C*P^(4*μ-3+3/4+ε) := by
  let ν := 4*μ-3
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hν' : ν ≤ 1 := by dsimp [ν]; linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C,hC,h⟩ := vaughan_real_scale (D := 4*r) hε (show 1 ≤ A by linarith)
    (show 1 ≤ 4*(r:ℝ) by linarith) hν hν'
  refine ⟨C,hC,?_⟩
  intro P α hp hminor
  let Q := A*P^(ν+2)
  have hPQ : 2*P ≤ Q := by
    have he : P ≤ P^(ν+2) := by
      calc P = P^(1:ℝ) := (Real.rpow_one _).symm
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
    exact mul_le_mul hA he (by linarith) (by linarith)
  obtain ⟨a,q,hqP,hqQ,hcop,happrox⟩ :=
    AnalyticNumberTheory.AdditiveNumberTheory.mem_minorArcs_approx hp hPQ hminor
  have hq0 : (0:ℝ) < q := by linarith
  apply h P _ α a q hp (cutoff_power (by linarith) r μ) hqP.le hqQ hcop
  apply happrox.trans
  apply one_div_le_one_div_of_le (sq_pos_of_pos hq0)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left hqQ hq0.le

/-- The concrete first I₅ step has μ=13/16, six shorter coordinates, and ν=1/4. -/
theorem first_I5_on_minor_arcs {ε A : ℝ} (hε : 0 < ε) (hA : 2 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P α : ℝ), 1 ≤ P →
      α ∈ AnalyticNumberTheory.AdditiveNumberTheory.minorArcs P (A*P^(9/4:ℝ)) →
      ‖shortKernel P (6*(2*KawadaWooley.QuarticRanges.size P 1)^4) α‖ ≤ C*P^(1+ε) := by
  have h := diminishing_range_minor_arcs (μ := 13/16) hε hA (by norm_num) (by norm_num) 6 (by decide)
  norm_num [KawadaWooley.QuarticRanges.size,KawadaWooley.QuarticRanges.rangeExponent] at h ⊢
  exact h

end KawadaWooley.QuarticMinor
