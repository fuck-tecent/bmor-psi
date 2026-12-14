import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumArithmetic
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.RoughPeaks
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearStart
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearAsymptotic

open Finset

namespace BilateralAnchor.Linear

abbrev Kernel := ℕ → ℕ → ℂ

abbrev Test := Kernel →ₗ[ℂ] ℂ

variable {ι : Type*}

noncomputable def score (s : Finset ι) (L : ι → Test) (F : Kernel) :=
  ∑ j ∈ s, ‖L j F‖

theorem score_add (s : Finset ι) (L : ι → Test) (F G : Kernel) :
    score s L (F+G) ≤ score s L F + score s L G := by
  unfold score
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [map_add]; exact norm_add_le _ _

theorem score_sum {κ : Type*} (s : Finset ι) (L : ι → Test) (t : Finset κ)
    (F : κ → Kernel) :
    score s L (∑ i ∈ t, F i) ≤ ∑ i ∈ t, score s L (F i) := by
  unfold score
  rw [sum_comm (s := t)]
  exact sum_le_sum fun j _ => by rw [map_sum]; exact norm_sum_le _ _

theorem score_nat (s : Finset ι) (L : ι → Test) (n : ℕ) (F : Kernel) :
    score s L ((n:ℂ) • F) = n*score s L F := by
  unfold score
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,norm_mul,Complex.norm_natCast]

abbrev Signs (r : ℕ) := Fin r → Bool

noncomputable def sign {r : ℕ} (σ : Signs r) (x : Fin r) : ℂ :=
  if σ x then 1 else -1

theorem sign_norm {r : ℕ} (σ : Signs r) (x : Fin r) : ‖sign σ x‖ = 1 := by
  unfold sign
  split <;> simp

private def flip {r : ℕ} (x : Fin r) : Signs r ≃ Signs r where
  toFun σ y := if y = x then !(σ y) else σ y
  invFun σ y := if y = x then !(σ y) else σ y
  left_inv σ := by ext y; by_cases h : y = x <;> simp [h]
  right_inv σ := by ext y; by_cases h : y = x <;> simp [h]

theorem sign_sum {r : ℕ} (x y : Fin r) :
    (∑ σ : Signs r, sign σ x * sign σ y) =
      (Fintype.card (Signs r):ℂ) * (if x = y then 1 else 0) := by
  by_cases h : x = y
  · subst y
    have hz (σ : Signs r) : sign σ x * sign σ x = 1 := by
      unfold sign
      split <;> simp
    simp [hz]
  have h₁ (σ : Signs r) : sign (flip x σ) x * sign (flip x σ) y =
      -(sign σ x * sign σ y) := by
    have hf : sign (flip x σ) x = - sign σ x := by
      cases hx : σ x <;> simp [flip,sign,hx]
    rw [hf,neg_mul,show sign (flip x σ) y = sign σ y by simp [flip,sign,Ne.symm h]]
  have hl := Equiv.sum_comp (flip x) (fun σ => sign σ x * sign σ y)
  simp only [h₁,sum_neg_distrib] at hl
  rw [ite_eq_right h,mul_zero]
  exact neg_eq_self.mp hl

noncomputable def pure (a b : ℕ → ℂ) : Kernel := fun x y => a x * b y

theorem sign_select (s : Finset ι) (L : ι → Test) {r : ℕ} (p q : ℕ → Fin r)
    (a b : ℕ → ℂ) :
    ∃ σ : Signs r,
      score s L (fun m n => if p m = q n then a m * b n else 0) ≤
      score s L (pure (fun m => a m*sign σ (p m)) (fun n => b n*sign σ (q n))) := by
  let F (σ : Signs r) := pure (fun m => a m*sign σ (p m)) (fun n => b n*sign σ (q n))
  let G : Kernel := fun m n => if p m = q n then a m * b n else 0
  have hz : (∑ σ, F σ) = (Fintype.card (Signs r):ℂ) • G := by
    funext m n
    rw [Finset.sum_apply, Finset.sum_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    have he (σ : Signs r) : F σ m n = (a m*b n)*(sign σ (p m)*sign σ (q n)) := by
      unfold F pure
      ring
    simp_rw [he,← mul_sum,sign_sum]
    unfold G
    split <;> ring
  have hb := score_sum s L univ F
  rw [hz,score_nat] at hb
  by_contra! hh
  have hu := sum_lt_sum_of_nonempty (s := (univ : Finset (Signs r)))
    univ_nonempty (show ∀ σ ∈ univ, score s L (F σ) < score s L G from fun σ _ => hh σ)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  exact hu.not_ge hb

end BilateralAnchor.Linear

namespace BilateralAnchor.Linear

variable {ι : Type*}

noncomputable def testLT (p q : ℕ → ℕ) : Kernel :=
  fun x y => if p x < q y then 1 else 0

private theorem better (k : ℕ) (a b c d : ℝ) (ha : a ≤ k*c) (hb : b ≤ d) :
    a+b ≤ (k+1:ℕ)*c ∨ a+b ≤ (k+1:ℕ)*d := by
  push_cast
  rcases le_total d c with h|h
  · left
    linarith only [ha,hb,h]
  · right
    linarith only [ha,hb,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)]

/-- A threshold comparison on two separate inputs loses at most one unit
of norm per binary digit. One rank-one sign pattern attains the bound. -/
theorem binary_select (s : Finset ι) (L : ι → Test) (k : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ x, p x < 2^k) (hq : ∀ y, q y < 2^k) :
    ∃ a b : ℕ → ℂ, (∀ x, ‖a x‖ ≤ 1) ∧ (∀ y, ‖b y‖ ≤ 1) ∧
      score s L (testLT p q) ≤ k * score s L (pure a b) := by
  induction k generalizing p q with
  | zero =>
    have ht : testLT p q = 0 := by
      funext x y
      have hv := hq y
      rw [pow_zero] at hv
      simp [testLT,show ¬p x < q y by omega]
    exact ⟨0,0,by simp,by simp,by simp [ht,score]⟩
  | succ k ih =>
    have hp' (x : ℕ) : p x / 2 < 2^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2),← pow_succ]
      exact hp x
    have hq' (x : ℕ) : q x / 2 < 2^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2),← pow_succ]
      exact hq x
    obtain ⟨a,b,ha,hb,h₁⟩ := ih (fun x => p x/2) (fun y => q y/2) hp' hq'
    let P (x : ℕ) : Fin (2^k) := ⟨p x/2,hp' x⟩
    let Q (y : ℕ) : Fin (2^k) := ⟨q y/2,hq' y⟩
    let A (x : ℕ) : ℂ := if p x % 2 = 0 then 1 else 0
    let B (y : ℕ) : ℂ := if q y % 2 = 1 then 1 else 0
    let G : Kernel := fun x y => if P x = Q y then A x * B y else 0
    have he : testLT p q = testLT (fun x => p x/2) (fun y => q y/2) + G := by
      funext x y
      simp only [testLT,Pi.add_apply,G,A,B,P,Q,Fin.mk.injEq]
      split_ifs <;> first | omega | norm_num
    obtain ⟨σ,h₂⟩ := sign_select s L P Q A B
    rw [he]
    have h₀ := score_add s L (testLT (fun x => p x/2) (fun y => q y/2)) G
    rcases better k _ _ _ _ h₁ h₂ with h|h
    · exact ⟨a,b,ha,hb,h₀.trans h⟩
    · refine ⟨_,_,?_,?_,h₀.trans h⟩
      · intro x
        rw [norm_mul,sign_norm,mul_one]
        unfold A
        split <;> simp
      · intro y
        rw [norm_mul,sign_norm,mul_one]
        unfold B
        split <;> simp

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

abbrev Cell := ℕ × Finset ℕ

def value (c : Cell) : ℕ := (c.1+1) * ∏ p ∈ c.2, p

def cells (U V : ℕ) : Finset Cell :=
  ((range V) ×ˢ (primesTo V).powerset).filter fun c =>
    (c.1+1).Prime ∧ c.2 ⊆ abovePrimes V (c.1+1) ∧
    (∏ p ∈ c.2, p) ≤ U ∧ U < value c

variable {U V : ℕ} {c : Cell}

theorem cell_range (h : c ∈ cells U V) : c.1 < V ∧ U < value c ∧ value c ≤ U*V := by
  obtain ⟨hp,_,_,hu,hc⟩ := mem_filter.mp h
  have hv := mem_range.mp (mem_product.mp hp).1
  exact ⟨hv,hc,(Nat.mul_le_mul hv hu).trans (mul_comm ..).le⟩

theorem cell_factors (h : c ∈ cells U V) :
    (value c).primeFactors = insert (c.1+1) c.2 := by
  obtain ⟨_,hp,ht,_⟩ := mem_filter.mp h
  have hm : c.1+1 ∉ c.2 := fun hf => (lt_irrefl _) (mem_filter.mp (ht hf)).2
  unfold value
  rw [← prod_insert hm (f := fun p : ℕ => p)]
  apply Nat.primeFactors_prod
  intro p h
  rcases mem_insert.mp h with h|h
  · exact h.symm ▸ hp
  · exact (mem_filter.mp (mem_filter.mp (ht h)).1).2

theorem cell_prime (h : c ∈ cells U V) {p : ℕ} (hp : p ∈ (value c).primeFactors) :
    c.1 < p ∧ p ≤ V := by
  rw [cell_factors h] at hp
  rcases mem_insert.mp hp with rfl|hp
  · exact ⟨Nat.lt_succ_self _,(cell_range h).1⟩
  · have h₀ := mem_filter.mp ((mem_filter.mp h).2.2.1 hp)
    exact ⟨(Nat.lt_succ_self _).trans h₀.2,(mem_Icc.mp (mem_filter.mp h₀.1).1).2⟩

theorem cells_inj (U V : ℕ) : Set.InjOn value (↑(cells U V) : Set Cell) := by
  intro c hc d hd he
  have h₁ : c.1 < d.1+1 :=
    (cell_prime hc (by rw [he,cell_factors hd]; exact mem_insert_self ..)).1
  have h₂ : d.1 < c.1+1 :=
    (cell_prime hd (by rw [← he,cell_factors hc]; exact mem_insert_self ..)).1
  have ht : c.1 = d.1 := by omega
  refine Prod.ext ht ?_
  have eq := congrArg Nat.primeFactors he
  rw [cell_factors hc,cell_factors hd,ht] at eq
  have hu : d.1+1 ∉ d.2 :=
    fun h => (lt_irrefl _) (mem_filter.mp ((mem_filter.mp hd).2.2.1 h)).2
  have hv : d.1+1 ∉ c.2 := by
    rw [← ht]
    exact fun h => (lt_irrefl _) (mem_filter.mp ((mem_filter.mp hc).2.2.1 h)).2
  simpa only [erase_insert hv,erase_insert hu] using
    congrArg (fun S => S.erase (d.1+1)) eq

noncomputable def rawStop (U V n : ℕ) : ℝ := ∑ t ∈ range V, sieveStop U V t n

theorem rawStop_cells (U V n : ℕ) :
    rawStop U V n = ∑ c ∈ cells U V,
      if value c ∣ n then (-1:ℝ)^c.2.card * noSmall c.1 n else 0 := by
  unfold rawStop cells
  rw [sum_filter,sum_product]
  refine sum_congr rfl ?_
  intro t _
  by_cases hp : (t+1).Prime
  · have he : (abovePrimes V (t+1)).powerset =
        (primesTo V).powerset.filter fun T => T ⊆ abovePrimes V (t+1) := by
      ext T
      simp only [mem_filter,mem_powerset]
      exact (and_iff_right_of_imp (fun h : T ⊆ abovePrimes V (t+1) =>
        h.trans (filter_subset ..))).symm
    rw [sieveStop,ite_eq_left hp,he,sum_filter,mul_sum]
    refine sum_congr rfl ?_
    intro T _
    simp only [hp,true_and,value]
    by_cases hd : (t+1)*(∏ p ∈ T, p) ∣ n
    · simp only [hd,and_true,ite_true]
      split_ifs <;> first | solve | ring | tauto
    · simp [hd]
  · simp [sieveStop,hp]

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def least (V m : ℕ) := if m = 1 then V else min V m.minFac

theorem least_le (V m : ℕ) : least V m ≤ V := by
  unfold least
  split
  · exact le_rfl
  · exact min_le_left .. 

theorem least_spec (V t m : ℕ) (ht : t < V) :
    noSmall t m = if t < least V m then 1 else 0 := by
  have h : (∀ p ∈ primesTo t, ¬ p ∣ m) ↔ t < least V m := by
    unfold least
    by_cases hm : m = 1
    · rw [ite_eq_left hm]
      refine iff_of_true ?_ ht
      intro p hp hd
      exact (mem_filter.mp hp).2.not_dvd_one (hm ▸ hd)
    rw [ite_eq_right hm,lt_min_iff,and_iff_right ht]
    constructor
    · intro hn
      by_contra! hle
      have hp := Nat.minFac_prime hm
      exact hn _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩) (Nat.minFac_dvd m)
    · intro hn p hp hd
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
      exact hn.not_ge ((Nat.minFac_le_of_dvd h₁ hd).trans h₂)
  exact if_congr h rfl rfl

theorem noSmall_cell {c : Cell} {U V : ℕ} (hc : c ∈ cells U V) (m : ℕ) :
    noSmall c.1 (value c*m) = if c.1 < least V m then 1 else 0 := by
  rw [← least_spec V c.1 m (cell_range hc).1]
  have hv : value c ≠ 0 :=
    ((Nat.zero_le U).trans_lt (cell_range hc).2.1).ne'
  unfold noSmall
  refine if_congr (forall_congr' fun p => forall_congr' fun hp => ?_) rfl rfl
  have h₁ := (mem_Icc.mp (mem_filter.mp hp).1).2
  have h₂ := (mem_filter.mp hp).2
  have h₃ : ¬ p ∣ value c := fun hd =>
    (cell_prime hc (Nat.mem_primeFactors.mpr ⟨h₂,hd,hv⟩)).1.not_ge h₁
  rw [h₂.dvd_mul,or_iff_right h₃]

theorem count_cell {c : Cell} {U V : ℕ} (hc : c ∈ cells U V)
    (m L R : ℕ) (hv : V ≤ L) :
    specCount (value c * m) L R = specCount m L R := by
  by_cases hm : m = 0
  · rw [hm,mul_zero]
  have hp : value c ≠ 0 :=
    ((Nat.zero_le U).trans_lt (cell_range hc).2.1).ne'
  unfold specCount
  rw [Nat.primeFactors_mul hp hm]
  congr 1
  ext p
  simp only [mem_filter,mem_union]
  exact ⟨fun ⟨h,h₁,h₂⟩ => ⟨h.resolve_left (fun hu => h₁.not_ge ((cell_prime hc hu).2.trans hv)),
    h₁,h₂⟩, fun ⟨h,h₁,h₂⟩ => ⟨Or.inr h,h₁,h₂⟩⟩

theorem factor_cell (N U m : ℕ) (c : Cell) (hc : c ∈ cells U (specV N)) :
    specSignedFactor N (value c*m) = specSignedFactor N m := by
  have h : specV N ≤ specU N := by
    by_cases hn : N = 0
    · simp [hn,specV,specU,Real.zero_rpow (by norm_num : (99:ℝ)/1000 ≠ 0),
        Real.zero_rpow (by norm_num : (137:ℝ)/1000 ≠ 0)]
    have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
  unfold specSignedFactor
  rw [count_cell hc m (specV N) (specU N) le_rfl,count_cell hc m _ _ h]

noncomputable def signedStop (N U n : ℕ) : ℝ := specSignedFactor N n * rawStop U (specV N) n

noncomputable def signedSmall (N U n : ℕ) : ℝ := specSignedFactor N n * cutState U (specV N) 0 n

theorem signed_cut (N U n : ℕ) (hu : 1 ≤ U) (hn : 0 < n) :
    specSigned N n = Real.log N * (signedSmall N U n - signedStop N U n) := by
  have he : (∀ p ∈ n.primeFactors, specV N < p) ↔ ∀ p ∈ primesTo (specV N), ¬p ∣ n := by
    constructor
    · intro h p hp hd
      exact (h p (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hn.ne'⟩)).not_ge
        (mem_Icc.mp (mem_filter.mp hp).1).2
    · intro h p hp
      by_contra! hle
      have hpp := (Nat.mem_primeFactors.mp hp).1
      exact h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le,hle⟩,hpp⟩)
        (Nat.mem_primeFactors.mp hp).2.1
  unfold specSigned signedSmall signedStop rawStop
  rw [cut_identity _ _ _ hu,noSmall]
  simp only [he]
  split <;> ring

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

noncomputable def pick (U V d : ℕ) : Cell :=
  if h : d ∈ (cells U V).image value then (mem_image.mp h).choose else (0,∅)

noncomputable def stopSign (U V d : ℕ) : ℝ :=
  if d ∈ (cells U V).image value then (-1:ℝ)^(pick U V d).2.card else 0

theorem stopSign_le (U V d : ℕ) : |stopSign U V d| ≤ 1 := by
  unfold stopSign
  split <;> simp

theorem pick_value {c : Cell} {U V : ℕ} (hc : c ∈ cells U V) :
    pick U V (value c) = c := by
  have h := mem_image_of_mem value hc
  unfold pick
  rw [dite_eq_left h]
  exact cells_inj U V (mem_image.mp h).choose_spec.1 hc (mem_image.mp h).choose_spec.2

theorem pick_le (U V d : ℕ) : (pick U V d).1 ≤ V := by
  by_cases h : d ∈ (cells U V).image value
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    rw [pick_value hc]
    exact (cell_range hc).1.le
  · simp [pick,h]

noncomputable def mask (N U d l : ℕ) : ℝ :=
  if (pick U (specV N) d).1 < least (specV N) l then
    stopSign U (specV N) d * specSignedFactor N l else 0

theorem stop_mask (N U n : ℕ) :
    signedStop N U n = ∑ d ∈ Ioc U (U*specV N), if d ∣ n then mask N U d (n/d) else 0 := by
  have hs : (cells U (specV N)).image value ⊆ Ioc U (U*specV N) := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    exact mem_Ioc.mpr (cell_range hc).2
  unfold signedStop
  rw [rawStop_cells,mul_sum,← sum_subset hs, sum_image (cells_inj ..)]
  · refine sum_congr rfl ?_
    intro c hc
    by_cases hd : value c ∣ n
    · rw [ite_eq_left hd,ite_eq_left hd,mask,pick_value hc,stopSign,
        ite_eq_left (mem_image_of_mem value hc),pick_value hc]
      have h₁ : noSmall c.1 n = if c.1 < least (specV N) (n/value c) then 1 else 0 := by
        simpa only [Nat.mul_div_cancel' hd] using noSmall_cell hc (n/value c)
      have h₂ : specSignedFactor N n = specSignedFactor N (n/value c) := by
        simpa only [Nat.mul_div_cancel' hd] using factor_cell N U (n/value c) c hc
      rw [h₁,h₂]
      split <;> ring
    · rw [ite_eq_right hd,ite_eq_right hd,mul_zero]
  · intro d _ h
    simp [mask,stopSign,h]

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

theorem spec_count_le (N m L R : ℕ) (hm : m ≤ N) :
    (specCount m L R:ℝ) ≤ 2*Real.log N := by
  have hc : specCount m L R ≤ m.primeFactors.card := card_le_card (filter_subset ..)
  refine (Nat.cast_le.mpr hc).trans ?_
  by_cases h : m = 0
  · rw [h,Nat.primeFactors_zero,card_empty,Nat.cast_zero]
    exact mul_nonneg zero_le_two (Real.log_natCast_nonneg _)
  have ht : 2^m.primeFactors.card ≤ N := by
    rw [← prod_const]
    exact (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd m)).trans hm)
  have hr : (2:ℝ)^m.primeFactors.card ≤ N := by exact_mod_cast ht
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have h₂ : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hh,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m.primeFactors.card)]

theorem signed_factor_bound (N m : ℕ) (hm : m ≤ N) :
    |specSignedFactor N m| ≤ (1+2*Real.log N)^2 := by
  let a := specCount m (specV N) (specU N)
  let b := specCount m (specU N) (specW N)
  have ha : (a:ℝ) ≤ 2*Real.log N := spec_count_le _ _ _ _ hm
  have hb : (b:ℝ) ≤ 2*Real.log N := spec_count_le _ _ _ _ hm
  change |Cost.signedWeight a b| ≤ _
  unfold Cost.signedWeight
  rw [abs_le]
  constructor <;> nlinarith only [ha,hb,sq_nonneg (a:ℝ),sq_nonneg (Real.log N),
    Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b,Real.log_natCast_nonneg N,
    pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2]

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

noncomputable def intervalSum (I : Finset ℕ) (θ : ℝ) (g : ℕ → ℝ) :=
  ∑ n ∈ I, (g n:ℂ)*wave (n*θ)

noncomputable def convolution (I : Finset ℕ) (θ : ℝ) (D : Finset ℕ)
    (a b : ℕ → ℂ) : ℂ :=
  ∑ d ∈ D, ∑ n ∈ I with d ∣ n, a d * b (n/d) * wave (n*θ)

noncomputable def stopTest (N U : ℕ) (I : Finset ℕ) (θ : ℝ) : Test where
  toFun F := ∑ d ∈ Ioc U (U*specV N), ∑ n ∈ I with d ∣ n,
    (stopSign U (specV N) d:ℂ) * (specSignedFactor N (n/d):ℂ) *
      wave (n*θ) * F d (n/d)
  map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c F := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun d _ => sum_congr rfl fun n _ => by ring

theorem stop_test_eq (N U : ℕ) (I : Finset ℕ) (θ : ℝ) :
    stopTest N U I θ (testLT (fun d => (pick U (specV N) d).1) (least (specV N))) =
      intervalSum I θ (signedStop N U) := by
  unfold intervalSum
  simp only [stop_mask,Complex.ofReal_sum,sum_mul]
  rw [sum_comm (s := I)]
  simp only [stopTest,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl ?_
  intro d _
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro n _
  unfold testLT mask
  split_ifs <;> simp

theorem stop_test_pure (N U : ℕ) (I : Finset ℕ) (θ : ℝ) (a b : ℕ → ℂ) :
    stopTest N U I θ (pure a b) = convolution I θ (Ioc U (U*specV N))
      (fun d => (stopSign U (specV N) d:ℂ)*a d)
      (fun l => (specSignedFactor N l:ℂ)*b l) := by
  unfold convolution
  simp only [stopTest,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl fun d _ => sum_congr rfl fun n _ => ?_
  unfold pure
  ring

variable {ι : Type*}

theorem stop_separate (N U k : ℕ) (hk : specV N < 2^k) (s : Finset ι)
    (I : ι → Finset ℕ) (α : ι → ℝ) :
    ∃ a b : ℕ → ℂ, (∀ d, ‖a d‖ ≤ 1) ∧
      (∀ l ≤ N, ‖b l‖ ≤ (1+2*Real.log N)^2) ∧
      (∑ j ∈ s, ‖intervalSum (I j) (α j) (signedStop N U)‖) ≤
        k * ∑ j ∈ s, ‖convolution (I j) (α j) (Ioc U (U*specV N)) a b‖ := by
  obtain ⟨a,b,ha,hb,h⟩ := binary_select s (fun j => stopTest N U (I j) (α j)) k
    (fun d => (pick U (specV N) d).1) (least (specV N))
    (fun d => (pick_le _ _ d).trans_lt hk) (fun l => (least_le _ l).trans_lt hk)
  simp only [score,stop_test_eq,stop_test_pure] at h
  refine ⟨_,_,?_,?_,h⟩
  · intro d
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ha d)).trans (stopSign_le ..)
  · intro l hl
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb l)).trans (signed_factor_bound N l hl)

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def digits (N : ℕ) := Nat.log 2 N + 1

theorem digits_power (N : ℕ) : N < 2^digits N :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem digits_bound (N : ℕ) (hn : 0 < N) : (digits N:ℝ) ≤ 1 + 2*Real.log N := by
  have hp : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hh := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hh
  have h₂ : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold digits
  push_cast
  linarith only [hh,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]

def bucket (D : Finset ℕ) (i : ℕ) := D.filter fun d => Nat.log 2 d = i

theorem bucket_band (D : Finset ℕ) (i : ℕ) (h : ∀ d ∈ D, 0 < d) :
    bucket D i ⊆ band (2^i) := by
  intro d hd
  obtain ⟨h₁,rfl⟩ := mem_filter.mp hd
  rw [band,mem_Ico,← pow_succ']
  exact ⟨Nat.pow_log_le_self 2 (h d h₁).ne',Nat.lt_pow_succ_log_self (by decide) _⟩

def cutoff (D : Finset ℕ) (a : ℕ → ℂ) : ℕ → ℂ :=
  fun m => if m ∈ D then a m else 0

variable {ι : Type*}

theorem convolution_peak (N M : ℕ) (I : ι → Finset ℕ) (α : ι → ℝ)
    (j : ι) (D : Finset ℕ) (a b : ℕ → ℂ) (hd : D ⊆ band M) (hm : 0 < M)
    (hi : I j ⊆ range (N+1)) :
    convolution (I j) (α j) D a b = shortPeak M (N/M+1) I α (cutoff D a) b j := by
  unfold convolution shortPeak
  rw [← sum_subset hd (f := fun m =>
    ∑ l ∈ slice (N/M+1) m (I j), cutoff D a m * b l * wave (l*(m*α j)))]
  · refine sum_congr rfl ?_
    intro m hmd
    have hp := hm.trans_le (mem_Ico.mp (hd hmd)).1
    refine sum_bij' (fun n _ => n/m) (fun l _ => m*l) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      have hn' := Nat.le_of_lt_succ (mem_range.mp (hi h₁))
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.div_le_div_right hn').trans (Nat.div_le_div_left (mem_Ico.mp (hd hmd)).1 hm))),
          by rw [Nat.mul_div_cancel' h₂]; exact h₁⟩
    · exact fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).2,dvd_mul_right ..⟩
    · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
    · exact fun l _ => Nat.mul_div_cancel_left _ hp
    · intro n hn
      have he : (n:ℝ) = (m:ℝ)*((n/m:ℕ):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
      rw [cutoff,ite_eq_left hmd,he,mul_comm (m:ℝ),mul_assoc ((n/m:ℕ):ℝ)]
  · intro m _ h
    simp [cutoff,h]

theorem dyadic_select (N : ℕ) (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ)
    (D : Finset ℕ) (a b : ℕ → ℂ) (hD : D.Nonempty) (hd : ∀ d ∈ D, 0 < d ∧ d ≤ N)
    (hi : ∀ j ∈ s, I j ⊆ range (N+1)) :
    ∃ i : ℕ, (bucket D i).Nonempty ∧
      (∑ j ∈ s, ‖convolution (I j) (α j) D a b‖) ≤
        digits N * ∑ j ∈ s, ‖shortPeak (2^i) (N/2^i+1) I α (cutoff (bucket D i) a) b j‖ := by
  let R := D.image (Nat.log 2)
  let f (i : ℕ) := ∑ j ∈ s, ‖convolution (I j) (α j) (bucket D i) a b‖
  have hr : R.card ≤ digits N := by
    rw [← card_range (digits N)]
    refine card_le_card ?_
    intro i hi'
    obtain ⟨d,hmd,rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hd _ hmd).2))
  obtain ⟨i,hri,hmax⟩ := exists_max_image R f (hD.image _)
  have hb : (bucket D i).Nonempty := by
    obtain ⟨d,hmd,he⟩ := mem_image.mp hri
    exact ⟨d,mem_filter.mpr ⟨hmd,he⟩⟩
  refine ⟨i,hb,?_⟩
  calc
    _ ≤ ∑ i ∈ R, f i := by
      unfold f
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      unfold convolution bucket
      rw [← sum_fiberwise_of_maps_to (s := D) (t := R) (g := Nat.log 2)
        (fun _ h => mem_image_of_mem _ h)]
      exact norm_sum_le _ _
    _ ≤ ∑ _ ∈ R, f i := sum_le_sum hmax
    _ ≤ (digits N:ℝ)*f i := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by unfold f; positivity)
    _ = _ := by
      apply congrArg (fun z : ℝ => (digits N:ℝ)*z)
      exact sum_congr rfl fun j hj => congrArg norm (convolution_peak N _ I α j _ a b
        (bucket_band D i (fun d h => (hd d h).1)) (by positivity) (hi j hj))

end BilateralAnchor.Linear

open Filter

namespace BilateralAnchor.Linear

noncomputable def threshold (N : ℕ) := ⌊(N:ℝ)^(1/2000:ℝ)⌋₊

theorem branch_threshold (N : ℕ) : branchLimit N = threshold N := by
  have he : arcScale N = ((N:ℝ)^(1/2000:ℝ))^2 := by
    unfold arcScale
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h (m : ℕ) : m ≤ branchLimit N ↔ m ≤ threshold N := by
    unfold branchLimit bilinearCut threshold
    rw [Nat.le_sqrt',he,Nat.le_floor_iff (by positivity),Nat.le_floor_iff (by positivity),
      Nat.cast_pow]
    exact sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

structure Thresholds (N U : ℕ) : Prop where
  pos : 1 ≤ U
  sieve : 2 ≤ specV N
  below : specV N ≤ N
  size : U * specV N ≤ N
  lo : (N:ℝ)^(1/2000:ℝ) ≤ ((U+1:ℕ):ℝ)
  hi : ((U * specV N:ℕ):ℝ) ≤ 2*(N:ℝ)^(199/2000:ℝ)

theorem thresholds : ∀ᶠ N : ℕ in atTop, Thresholds N (threshold N) := by
  have ht : Tendsto specV atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
      (by norm_num : (0:ℝ) < 99/1000)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 2] with N hn hs
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hm : 1 ≤ threshold N := by
    unfold threshold
    rw [Nat.le_floor_iff (by positivity),Nat.cast_one]
    exact Real.one_le_rpow hn₁ (by norm_num)
  have hp : ((threshold N * specV N:ℕ):ℝ) ≤ (N:ℝ)^(199/2000:ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (N:ℝ)^(1/2000:ℝ)*(N:ℝ)^(99/1000:ℝ) :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hN : threshold N * specV N ≤ N := by
    have hx := hp.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (199:ℝ)/2000 ≤ 1))
    rw [Real.rpow_one] at hx
    exact_mod_cast hx
  refine ⟨hm,hs,(Nat.le_mul_of_pos_left _ hm).trans hN,hN,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · exact hp.trans (le_mul_of_one_le_left (by positivity) one_le_two)

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

variable {ι : Type*}

theorem pick_peak (N U : ℕ) (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ)
    (h : Thresholds N U) (hi : ∀ j ∈ s, I j ⊆ range (N+1)) :
    ∃ (M : ℕ) (a b : ℕ → ℂ), 0 < M ∧ M ≤ N ∧
      (N:ℝ)^(1/2000:ℝ)/2 ≤ M ∧ (M:ℝ) ≤ 2*(N:ℝ)^(199/2000:ℝ) ∧
      (∀ m, ‖a m‖ ≤ 1) ∧ (∀ l ≤ N, ‖b l‖ ≤ (1+2*Real.log N)^2) ∧
      (∑ j ∈ s, ‖intervalSum (I j) (α j) (signedStop N U)‖) ≤
        (digits N:ℝ)^2 * ∑ j ∈ s, ‖shortPeak M (N/M+1) I α a b j‖ := by
  let D := Ioc U (U*specV N)
  have hn : D.Nonempty := by
    have hp := h.pos
    have h₂ := h.sieve
    exact nonempty_Ioc.mpr (by nlinarith)
  have hd (d : ℕ) (hd : d ∈ D) : 0 < d ∧ d ≤ N :=
    ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans h.size⟩
  obtain ⟨a,b,ha,hb,hc⟩ := stop_separate N U (digits N) (h.below.trans_lt (digits_power N))
    s I α
  obtain ⟨i,hi',hs⟩ := dyadic_select N s I α D a b hn hd hi
  let M := 2^i
  obtain ⟨d,h₁⟩ := hi'
  have hd' := (mem_filter.mp h₁).1
  obtain ⟨h₂,h₃⟩ := mem_Ico.mp (bucket_band D i (fun d h' => (hd _ h').1) h₁)
  refine ⟨M,cutoff (bucket D i) a,b,by unfold M; positivity,h₂.trans (hd _ hd').2,
    ?_,?_,?_,hb,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    refine h.lo.trans ?_
    have hl : U+1 ≤ M*2 := (mem_Ioc.mp hd').1.trans (h₃.trans_eq (mul_comm ..))
    exact_mod_cast hl
  · exact (Nat.cast_le.mpr (h₂.trans (mem_Ioc.mp hd').2)).trans h.hi
  · intro m
    unfold cutoff
    split
    · exact ha _
    · simp
  · rw [sq,mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

end BilateralAnchor.Linear

open Finset Filter

namespace BilateralAnchor.Linear

universe u

def StopFamily (N U A : ℕ) {ι : Type u} (s : Finset ι) (I : ι → Finset ℕ)
    (α : ι → ℝ) : Prop :=
  let L := (Real.log N)^A
  let X := ((N+1:ℕ):ℝ)
  Windows s I ∧ (∀ j ∈ s, I j ⊆ range (N+1)) ∧
    (s.card:ℝ)*height N ≤ L*X ∧
    (∀ j ∈ s, ∀ x ∈ I j, X ≤ L*x) ∧
    (∀ j ∈ s, ∀ x ∈ I j, ∀ z ∈ I j, (x:ℝ) ≤ z+L*height N) ∧
    X ≤ L * ∑ j ∈ s, ‖intervalSum (I j) (α j) (signedStop N U)‖

theorem stop_peak (N U A : ℕ) (hn : 0 < N) (hl : 4 ≤ Real.log N) (h : Thresholds N U)
    {ι : Type u} (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ)
    (hf : StopFamily N U A s I α) :
    ∃ M Y : ℕ, (N:ℝ)^(1/2000:ℝ)/2 ≤ M ∧ (M:ℝ) ≤ 2*(N:ℝ)^(199/2000:ℝ) ∧
      ∃ a b : ℕ → ℂ, PeakFamily N M Y (A+4) s I α a b := by
  obtain ⟨hw,hI,hs,hx,hz,hp⟩ := hf
  obtain ⟨M,a,b,hm,hm',h₁,h₂,ha,hb,ht⟩ := pick_peak N U s I α h hI
  have h₀ : 1 ≤ Real.log N := by linarith
  have hv : (1+2*Real.log N)^2 ≤ (Real.log N)^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hd : (digits N:ℝ)^2 ≤ (Real.log N)^4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (digits_bound N hn) 2).trans hv
  have hv' : (Real.log N)^4 ≤ (Real.log N)^(A+4) :=
    pow_le_pow_right₀ h₀ (by omega)
  have hA : (Real.log N)^A ≤ (Real.log N)^(A+4) :=
    pow_le_pow_right₀ h₀ (by omega)
  have he : 2 ≤ (Real.log N)^(A+4) :=
    (show 2 ≤ Real.log N by linarith).trans (le_self_pow₀ h₀ (by omega))
  refine ⟨M,N/M+1,h₁,h₂,a,b,?_,hw,hI,
    hs.trans (mul_le_mul_of_nonneg_right hA (by positivity)),?_,?_,?_,?_,?_⟩
  · have hY : (N/M+1)*M ≤ 2*(N+1) := by
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self N M
      omega
    exact (show ((N/M+1:ℕ):ℝ)*M ≤ 2*((N+1:ℕ):ℝ) by exact_mod_cast hY).trans
      (mul_le_mul_of_nonneg_right he (by positivity))
  · exact fun j hj x hxi =>
      (hx j hj x hxi).trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  · exact fun j hj x hxi z hzi =>
      (hz j hj x hxi z hzi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA
        (Nat.cast_nonneg _)))
  · exact fun m _ => (ha m).trans (one_le_two.trans he)
  · intro l hl'
    exact (hb l ((Nat.le_of_lt_succ (mem_range.mp hl')).trans (Nat.div_le_self _ _))).trans
      (hv.trans hv')
  · refine hp.trans ?_
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_mul_of_nonneg_right hd (by positivity))) (pow_nonneg (zero_le_one.trans h₀) _)

/-- The signed first-crossing term has the same logarithmic inverse
property as a single short factor convolution. -/
theorem stop_inverse (A : ℕ) :
    ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ U : ℕ, Thresholds N U →
      ∀ {ι : Type u} (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ),
        StopFamily N U A s I α → Common N B s I α := by
  obtain ⟨B,hB⟩ := inverse_asymptotic.{u} (A+4)
  refine ⟨B,?_⟩
  filter_upwards [hB,eventually_ge_atTop 1,log_grows.eventually_ge_atTop 4] with N hN hn hl
  intro U h ι s I α hf
  obtain ⟨M,Y,h₁,h₂,a,b,hf'⟩ := stop_peak N U A hn hl h s I α hf
  exact hN M Y h₁ h₂ s I α a b hf'

end BilateralAnchor.Linear
