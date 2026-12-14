import Conjectures.Goldbach.Ogp12ErdosDistinct.EkScales
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkSieve

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Real Finset
noncomputable section

def present (P : Finset ℕ) (m : ℕ) := P.filter (fun p => p ∣ m)
def mass (h : ℤ) (X : ℕ) (D : ℝ) (F : ℕ → ℝ) :=
  ∑ p ∈ sample h X, D⁻¹ * F (shift h p)

variable {X c : ℕ} {h : ℤ} {D u : ℝ} {P : Finset ℕ}

lemma mass_dvd (h : ℤ) (X : ℕ) (D : ℝ) (q : ℕ) :
    mass h X D (fun m => if q ∣ m then 1 else 0) = observed h X D q := by
  rw [mass,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,observed,mul_one,div_eq_mul_inv,mul_comm]

lemma mass_mono (hd : 0 < D) {F G : ℕ → ℝ} (hh : ∀ p ∈ sample h X, F (shift h p) ≤ G (shift h p)) :
    mass h X D F ≤ mass h X D G :=
  sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hh p hp) (by positivity)

lemma mass_add (h : ℤ) (X : ℕ) (D : ℝ) (F G : ℕ → ℝ) :
    mass h X D (fun n => F n + G n) = mass h X D F + mass h X D G := by
  simp only [mass,mul_add,sum_add_distrib]

lemma inj_cost {α : Type*} (h : ℤ) (X c : ℕ) (D : ℝ) {S : Finset α} (f : α → ℕ)
    (hm : ∀ t ∈ S, f t ∈ mods X) (hi : Set.InjOn f (S : Set α)) :
    (∑ t ∈ S, |observed h X D (f t) - law c (f t)|) ≤ errorSum h X D c := by
  rw [← sum_image (f:=fun q => |observed h X D q - law c q|) hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) fun _ _ _ => abs_nonneg _

lemma present_incl (h : ℤ) (X : ℕ) (D : ℝ) (hp : ∀ p ∈ P, p.Prime) {T : Finset ℕ} (ht : T ⊆ P) :
    incl (sample h X) (fun _ => D⁻¹) (fun i => present P (shift h i)) T =
      observed h X D (∏ p ∈ T, p) := by
  rw [← mass_dvd]
  have he (m : ℕ) : T ⊆ present P m ↔ (∏ p ∈ T, p) ∣ m := by
    constructor
    · exact fun hh => prod_primes_dvd m (fun p hq => (hp p (ht hq)).prime)
        (fun p hq => (mem_filter.mp (hh hq)).2)
    · exact fun hh p hq => mem_filter.mpr ⟨ht hq,dvd_trans (dvd_prod_of_mem id hq) hh⟩
  simp only [incl,mass,he]

lemma mod_pow (hr : Regime X h) (hu : 1 ≤ u) {n : ℕ} (hn : 0 < n)
    (hh : (n:ℝ) ≤ cutoff X u ^ depth u) : n^2 ∈ mods X := by
  rw [mods,mem_Icc,Nat.le_floor_iff (by positivity),Nat.cast_pow]
  exact ⟨by exact pow_pos hn _,(pow_le_pow_left₀ (by positivity) hh 2).trans (cutoff_pow hr.big.le hu)⟩

lemma budget_bound (hr : Regime X h) (hu : 1 ≤ u)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ cutoff X u) :
    budget P (depth u) (incl (sample h X) (fun _ => D⁻¹) (fun i => present P (shift h i)))
      (joint (law c)) ≤ errorSum h X D c := by
  let S := P.powerset.filter (fun T => T.card ≤ depth u)
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  have ht {T : Finset ℕ} (hT : T ∈ S) : T ⊆ P := mem_powerset.mp (mem_filter.mp hT).1
  have hpr {T : Finset ℕ} (hT : T ∈ S) : ∀ p ∈ T, p.Prime := fun p hq => (hp p (ht hT hq)).1
  have hm (T : Finset ℕ) (hT : T ∈ S) : f T ∈ mods X := by
    have hn : 0 < f T := prod_pos fun p hq => (hpr hT p hq).pos
    have he : (f T:ℝ) ≤ cutoff X u ^ depth u := by
      unfold f
      rw [Nat.cast_prod]
      refine le_trans (b := ∏ _p ∈ T, cutoff X u) (prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hq => (hp p (ht hT hq)).2)) ?_
      rw [prod_const]
      have hu0 : 0 < u := by linarith
      exact pow_le_pow_right₀ (Real.one_le_rpow hr.big.le (by positivity))
        (mem_filter.mp hT).2
    have hh := (mem_Icc.mp (mod_pow hr hu hn he)).2
    exact mem_Icc.mpr ⟨hn,(Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (f T)).trans hh⟩
  have hi : Set.InjOn f (S : Set (Finset ℕ)) := by
    intro T hT U hU he
    exact (Nat.primeFactors_prod (hpr hT)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hpr hU)))
  rw [budget,← sum_filter]
  refine le_trans (le_of_eq ?_) (inj_cost h X c D f hm hi)
  refine sum_congr rfl fun T hT => ?_
  rw [present_incl h X D (fun p hq => (hp p hq).1) (ht hT),joint]
  unfold f; rw [law_prod (hpr hT)]

lemma exp_small (hr : Regime X h) {r : ℝ} (he : r ≤ -slow X) : exp r ≤ 1 / level X := by
  have hl := zero_lt_one.trans_le hr.large
  exact (exp_le_exp.mpr he).trans_eq (by rw [slow,exp_neg,exp_log hl,one_div])

lemma risk (hr : Regime X h) (he : errorSum h X D c ≤ exp (-200*level X)) :
    errorSum h X D c ≤ 1 / level X :=
  he.trans (exp_small hr (by linarith [hr.size,hr.one]))

lemma model_tail (hr : Regime X h) (hl : slow X ≤ u) {m : ℝ} (hm : m ≤ 4*u) :
    exp (4*m) / 2^depth u ≤ 1 / level X := by
  refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (depth_pow (hr.one.trans hl)).1).trans ?_
  rw [← exp_sub]
  exact exp_small hr (by linarith [hr.one])

theorem sieve_transfer (hr : Regime X h) (hd : 0 < D) (he : errorSum h X D c ≤ exp (-200*level X))
    (hl : slow X ≤ u) (hu : u ≤ level X) (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ cutoff X u)
    (hw : good P (law c)) (hm : mu P (law c) ≤ 4*u) {F : ℕ → ℝ} (hf : ∀ n, |F n| ≤ 1) :
    |mass h X D (fun n => F (present P n).card) - avg P (law c) F| ≤ 4/level X := by
  have hu' := hr.one.trans hl
  have hb := budget_bound (D:=D) (c:=c) hr hu' hp
  have hc := compare (S:=sample h X) (A:=fun p => present P (shift h p)) (a:=fun _ => D⁻¹)
    (fun p _ => filter_subset ..) (fun _ _ => by positivity) hw hf (depth u)
  refine hc.trans ?_
  have h₁ := (mul_le_mul_of_nonneg_left (hb.trans he) (by positivity : (0:ℝ) ≤ 2^depth u)).trans
    (mul_le_mul_of_nonneg_right (depth_pow hu').2 (exp_pos _).le)
  rw [← exp_add] at h₁
  have h₂ := h₁.trans (exp_small hr (by linarith [hr.one]))
  have h₃ := model_tail hr hl hm
  exact (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def frequent (h : ℤ) (X : ℕ) (n : ℕ) : ℝ :=
  if depth (slow X) ≤ (present (midPrimes h X) n).card then 1 else 0

theorem frequent_mass (hr : Regime X h) (hd : 0 < D) (he : errorSum h X D c ≤ exp (-200*level X))
    (hw : good (midPrimes h X) (law c)) (hm : mu (midPrimes h X) (law c) ≤ 4*slow X) :
    mass h X D (frequent h X) ≤ 5/level X := by
  have hp (p : ℕ) (hq : p ∈ midPrimes h X) : p.Prime ∧ (p:ℝ) ≤ cutoff X (slow X) := by
    have hh := (mem_band (by unfold cutoff; positivity)).mp (mem_sdiff.mp hq).1
    exact ⟨hh.1,hh.2.2⟩
  let F (n : ℕ) : ℝ := if depth (slow X) ≤ n then 1 else 0
  have hf (n : ℕ) : |F n| ≤ 1 := by unfold F; split <;> simp
  have ht := (abs_le.mp (sieve_transfer hr hd he le_rfl (by linarith [hr.size,hr.one]) hp hw hm hf)).2
  have hg : avg (midPrimes h X) (law c) F ≤ 1 / level X := by
    refine (avg_tail hw _).trans ?_
    have ha := model_tail hr le_rfl (m:=mu (midPrimes h X) (law c)/4) (by linarith [hr.one])
    rwa [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at ha
  change mass h X D (frequent h X) - avg (midPrimes h X) (law c) F ≤ _ at ht
  refine (sub_le_iff_le_add.mp ht).trans ?_
  exact (add_le_add_right hg _).trans_eq (by ring)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
