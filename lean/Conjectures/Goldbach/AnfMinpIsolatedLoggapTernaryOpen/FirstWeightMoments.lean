import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PrimeCollisionAverage

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators Classical

noncomputable def sieveDensity (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1 / (p : ℝ))

abbrev ResidueChoices (P : Finset ℕ) := (p : P) → ZMod (p : ℕ)

def survives (P : Finset ℕ) (a : ResidueChoices P) (n : ℤ) : Prop :=
  ∀ p : P, a p ≠ (n : ZMod (p : ℕ))

noncomputable def weight (P : Finset ℕ) (a : ResidueChoices P) (T : Finset ℤ) : ℝ :=
  (if ∀ n ∈ T, survives P a n then 1 else 0) / sieveDensity P ^ T.card

noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

private theorem sum_local_survival (p : ℕ) [NeZero p] (T : Finset ℤ) :
    (∑ a : ZMod p, if ∀ n ∈ T, a ≠ (n : ZMod p) then (1 : ℝ) else 0) =
      (p : ℝ) - ((T.image (fun n : ℤ => (n : ZMod p))).card : ℝ) := by
  classical
  let occupied := T.image (fun n : ℤ => (n : ZMod p))
  have hiff (a : ZMod p) : (∀ n ∈ T, a ≠ (n : ZMod p)) ↔ a ∉ occupied := by
    simp only [occupied, mem_image, not_exists, not_and]
    exact ⟨fun h n hn he => h n hn he.symm, fun h n hn he => h n hn he.symm⟩
  simp_rw [hiff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ({a | a ∉ occupied} : Finset (ZMod p)) = occupiedᶜ := by ext a; simp
  rw [hc, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), ZMod.card]


theorem mean_weight_eq_product (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)] (T : Finset ℤ) :
    mean (fun a : ResidueChoices P => weight P a T) =
      (∏ p ∈ P, (1 - ((T.image (fun n : ℤ => (n : ZMod p))).card : ℝ) / (p : ℝ))) /
        sieveDensity P ^ T.card := by
  classical
  unfold mean weight
  have hsum :
      (∑ a : ResidueChoices P, if ∀ n ∈ T, survives P a n then (1 : ℝ) else 0) =
        ∏ p : P, ((p : ℝ) - ((T.image (fun n : ℤ => (n : ZMod (p : ℕ)))).card : ℝ)) := by
    simp_rw [← sum_local_survival _ T]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, forall_true_left]
    have he : (∀ n ∈ T, survives P a n) ↔
        ∀ p : P, ∀ n ∈ T, a p ≠ (n : ZMod (p : ℕ)) := by
      simp only [survives]
      tauto
    by_cases hh : ∀ n ∈ T, survives P a n
    · simp only [ite_eq_left hh, ite_eq_left (he.mp hh)]
    · simp only [ite_eq_right hh, ite_eq_right (he.not.mp hh)]
  simp_rw [← Finset.sum_div, hsum, Fintype.card_pi, Nat.cast_prod, ZMod.card]
  rw [div_right_comm, ← Finset.prod_div_distrib]
  rw [← Finset.prod_attach P (fun p => 1 - ((T.image (fun n : ℤ => (n : ZMod p))).card : ℝ) /
    (p : ℝ))]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  rw [sub_div, div_self (by exact_mod_cast (NeZero.ne (p : ℕ)))]

private theorem pow_sub_linear_bounds (k : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    1 - (k : ℝ)*v ≤ (1-v)^k ∧ (1-v)^k ≤ 1 - (k : ℝ)*v + (k : ℝ)^2*v^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hn : 0 ≤ 1-v := sub_nonneg.mpr hv1
    have hkv : 0 ≤ (k : ℝ)*v^2 := by positivity
    have htriple : 0 ≤ (k : ℝ)^2*v^2*v := by positivity
    simp only [pow_succ (1-v), Nat.cast_succ]
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right ih.1 hn, hkv],
      by nlinarith only [mul_le_mul_of_nonneg_right ih.2 hn, htriple, hkv, sq_nonneg v]⟩

private theorem one_sub_prod_le_sum {P : Finset ℕ} (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∏ p ∈ P, f p ≤ ∑ p ∈ P, (1-f p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [prod_insert hp, sum_insert hp]
    have hp' := hf p (mem_insert_self p P)
    have htail : ∀ q ∈ P, 0 ≤ f q ∧ f q ≤ 1 := fun q hq => hf q (mem_insert_of_mem hq)
    have hle : ∏ q ∈ P, f q ≤ 1 := Finset.prod_le_one₀ (fun q hq => (htail q hq).1)
      (fun q hq => (htail q hq).2)
    nlinarith only [ih htail, mul_nonneg (sub_nonneg.mpr hp'.2) (sub_nonneg.mpr hle)]

theorem collision_free_normalization (P : Finset ℕ) (k B : ℕ)
    (hB : 0 < B) (hk : 2*k ≤ B) (hP : ∀ p ∈ P, B < p) :
    let z := (∏ p ∈ P, (1 - (k : ℝ)/(p : ℝ))) / sieveDensity P ^ k
    1 - 2*(k : ℝ)^2/(B : ℝ) ≤ z ∧ z ≤ 1 := by
  classical
  dsimp only
  let f (p : ℕ) : ℝ := (1 - (k : ℝ)/(p : ℝ))/(1-1/(p : ℝ))^k
  have hfactors (p : ℕ) (hp : p ∈ P) :
      0 ≤ f p ∧ f p ≤ 1 ∧ 1 - f p ≤ 2*(k : ℝ)^2*(1/(p : ℝ)^2) := by
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (hB.trans (hP p hp))
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (hB.trans (hP p hp))
    have hkp : 2*(k : ℝ) ≤ p := by exact_mod_cast hk.trans (hP p hp).le
    let v := 1/(p : ℝ)
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hv1 : v ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
    have hkv : (k : ℝ)*v ≤ 1/2 := by
      dsimp [v]
      rw [mul_one_div]
      exact (div_le_iff₀ hp0).mpr (by linarith)
    obtain ⟨hlo,hhi⟩ := pow_sub_linear_bounds k hv hv1
    have hhalf : (1:ℝ)/2 ≤ (1-v)^k := (by linarith : (1:ℝ)/2 ≤ 1-(k : ℝ)*v).trans hlo
    have hpow : 0 < (1-v)^k := by linarith
    have hfv : f p = (1-(k:ℝ)*v)/(1-v)^k := by dsimp [f,v]; rw [mul_one_div]
    rw [hfv]
    refine ⟨div_nonneg (by linarith) hpow.le, (div_le_iff₀ hpow).2 (by simpa using hlo), ?_⟩
    rw [show 1-(1-(k:ℝ)*v)/(1-v)^k =
      ((1-v)^k-(1-(k:ℝ)*v))/(1-v)^k by field_simp [hpow.ne']]
    apply (div_le_iff₀ hpow).2
    have heq : 1/(p : ℝ)^2 = v^2 := by dsimp [v]; rw [div_pow, one_pow]
    rw [heq]
    nlinarith only [hhi, mul_le_mul_of_nonneg_left hhalf
      (show 0 ≤ 2*(k : ℝ)^2*v^2 by positivity)]
  have hsquare : (∑ p ∈ P, 1/(p : ℝ)^2) ≤ 1/(B : ℝ) := by
    refine (Finset.sum_le_sum ?_).trans (sum_inverse_mul_pred_le hB hP)
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hP p hp; omega)
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity) (show 0 ≤ (1:ℝ) by norm_num)]
  have hsum : (∑ p ∈ P, (1-f p)) ≤ 2*(k : ℝ)^2/(B : ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, 2*(k : ℝ)^2*(1/(p : ℝ)^2) :=
        Finset.sum_le_sum (fun p hp => (hfactors p hp).2.2)
      _ = 2*(k : ℝ)^2*(∑ p ∈ P, 1/(p : ℝ)^2) := by rw [Finset.mul_sum]
      _ ≤ _ := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hsquare (by positivity)
  have hprod : (∏ p ∈ P, f p) =
      (∏ p ∈ P, (1 - (k : ℝ)/(p : ℝ))) / sieveDensity P ^ k := by
    unfold f sieveDensity
    rw [Finset.prod_div_distrib, Finset.prod_pow]
  rw [← hprod]
  have hlower := (one_sub_prod_le_sum f fun p hp => ⟨(hfactors p hp).1,(hfactors p hp).2.1⟩).trans hsum
  exact ⟨by linarith, Finset.prod_le_one₀ (fun p hp => (hfactors p hp).1)
    (fun p hp => (hfactors p hp).2.1)⟩

def progression (q : ℕ) (n : ℤ) (J : ℕ) : Finset ℤ :=
  (Icc 1 J).image (fun j : ℕ => n + (q : ℤ)*j)

theorem progression_card_le (q : ℕ) (n : ℤ) (J : ℕ) :
    (progression q n J).card ≤ J :=
  Finset.card_image_le.trans (by simp [Nat.card_Icc])

theorem progression_cast_injOn {p q J : ℕ} {n : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpJ : J < p) :
    Set.InjOn (fun t : ℤ => (t : ZMod p)) (progression q n J) := by
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hab
  have heq : (n+(q : ℤ)*j)-(n+(q : ℤ)*i) = (q : ℤ)*((j : ℤ)-i) := by ring
  rw [heq, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  have hdiv : p ∣ ((j : ℤ)-i).natAbs := (hp.dvd_mul.mp hdvd).resolve_left
    (fun h => (ne_of_lt hpq) ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one))
  have hijlt : ((j : ℤ)-i).natAbs < p := by
    have hi' := (mem_Icc.mp hi).2
    have hj' := (mem_Icc.mp hj).2
    omega
  have hz := (Nat.eq_zero_of_dvd_of_lt hdiv hijlt)
  have hij : i = j := by omega
  simp [hij]



theorem mean_weight_short_progression (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (T : Finset ℤ) {q J B : ℕ} {n : ℤ} (hq : q.Prime) (hB : 0 < B)
    (hJ : 2*J ≤ B) (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧ p < q)
    (hT : T ⊆ progression q n J) :
    |mean (fun a : ResidueChoices P => weight P a T)-1| ≤ 2*(J : ℝ)^2/(B : ℝ) := by
  have hcard := (card_le_card hT).trans (progression_card_le q n J)
  have hc : ∀ p ∈ P, (T.image (fun t : ℤ => (t : ZMod p))).card = T.card := by
    intro p hp
    obtain ⟨hp', hBp, hpq⟩ := hP p hp
    exact Finset.card_image_of_injOn (fun _ ha _ hb hab =>
      progression_cast_injOn hp' hq hpq (by omega) (hT ha) (hT hb) hab)
  rw [mean_weight_eq_product, Finset.prod_congr rfl (fun p hp => by rw [hc p hp])]
  obtain ⟨hl,hu⟩ := collision_free_normalization P T.card B hB (by omega)
    (fun p hp => (hP p hp).2.1)
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have hle : 2*(T.card : ℝ)^2/(B : ℝ) ≤ 2*(J : ℝ)^2/(B : ℝ) := by
    gcongr
  linarith

theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem mean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib, sub_div]

theorem mean_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem abs_mean_le {α : Type*} [Fintype α] (f : α → ℝ) :
    |mean f| ≤ mean (fun x => |f x|) := by
  unfold mean
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card α)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_sum {α ι : Type*} [Fintype α] (S : Finset ι) (f : α → ι → ℝ) :
    mean (fun a => ∑ i ∈ S, f a i) = ∑ i ∈ S, mean (fun a => f a i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem abs_double_sum_sub_le (N : Finset ℤ) (Q : Finset ℕ)
    (f : ℤ → ℕ → ℝ) (c e : ℝ) (h : ∀ n ∈ N, ∀ q ∈ Q, |f n q-c| ≤ e) :
    |(∑ n ∈ N, ∑ q ∈ Q, f n q) - (N.card : ℝ)*Q.card*c| ≤ e*N.card*Q.card := by
  have hc : (∑ n ∈ N, ∑ q ∈ Q, c) = (N.card : ℝ)*Q.card*c := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [← hc, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ N, |∑ q ∈ Q, (f n q-c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ N, ∑ q ∈ Q, e := by
      apply Finset.sum_le_sum
      intro n hn
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h n hn))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

noncomputable def retained (P : Finset ℕ) (a : ResidueChoices P) (q : ℕ) (n : ℤ) (J : ℕ) : Finset ℤ :=
  (progression q n J).filter (survives P a)

theorem mean_survival (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, p.Prime) (n : ℤ) :
    mean (fun a : ResidueChoices P => if survives P a n then (1 : ℝ) else 0) =
      sieveDensity P := by
  let σ := sieveDensity P
  have hs : 0 < σ := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    apply sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 _)
    linarith
  have h := mean_weight_eq_product P ({n} : Finset ℤ)
  simp only [Finset.image_singleton, Finset.card_singleton, Nat.cast_one, pow_one] at h
  change mean (fun a : ResidueChoices P => weight P a {n}) = σ/σ at h
  rw [div_self hs.ne'] at h
  have he : mean (fun a : ResidueChoices P => (if survives P a n then (1 : ℝ) else 0)/σ) = 1 := by
    simpa only [weight, Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] using h
  have hm := mean_mul σ (fun a : ResidueChoices P => (if survives P a n then (1 : ℝ) else 0)/σ)
  have hpoint (a : ResidueChoices P) : σ * ((if survives P a n then (1 : ℝ) else 0)/σ) =
      (if survives P a n then 1 else 0) := by field_simp [hs.ne']
  simp only [hpoint, he, mul_one] at hm
  exact hm

private theorem mean_short_progression_sub_one (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    {q J B : ℕ} {n : ℤ} (hq : q.Prime) (hB : 0 < B) (hJ : 2*J ≤ B)
    (hP₂ : ∀ p ∈ P₂, p.Prime ∧ B < p ∧ p < q) :
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      weight P₂ a₂ (retained P₁ a₁ q n J)))-1| ≤ 2*(J : ℝ)^2/(B : ℝ) := by
  rw [← mean_const (α := ResidueChoices P₁) (c := 1), ← mean_sub]
  refine (abs_mean_le _).trans ?_
  have h := mean_mono (f := fun a₁ : ResidueChoices P₁ => |mean
      (fun a₂ : ResidueChoices P₂ => weight P₂ a₂ (retained P₁ a₁ q n J))-1|)
      (g := fun _ => 2*(J : ℝ)^2/(B : ℝ)) (fun a₁ =>
        mean_weight_short_progression P₂ _ hq hB hJ hP₂ (Finset.filter_subset _ _))
  simpa only [mean_const] using h



theorem first_weight_moment (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Q : Finset ℕ) (J B : ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (hq : ∀ q ∈ Q, q.Prime) (hB : 0 < B) (hJ : 2*J ≤ B)
    (hP₂ : ∀ q ∈ Q, ∀ p ∈ P₂, p.Prime ∧ B < p ∧ p < q) :
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      ∑ n ∈ N, ∑ q ∈ Q, weight P₂ a₂ (retained P₁ a₁ q n J))) - (N.card : ℝ)*Q.card| ≤
      (2*(J : ℝ)^2/(B : ℝ)) * N.card * Q.card := by
  simp_rw [mean_sum]
  simpa only [mul_one] using abs_double_sum_sub_le N Q
    (fun n q => mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      weight P₂ a₂ (retained P₁ a₁ q n J)))) 1 _ (fun n _ q hqQ =>
      mean_short_progression_sub_one P₁ P₂ (n := n) (hq q hqQ) hB hJ (hP₂ q hqQ))

noncomputable def anchoredWeight (P₁ P₂ : Finset ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂)
    (q : ℕ) (n : ℤ) (J h : ℕ) : ℝ :=
  if survives P₁ a₁ n ∧ survives P₂ a₂ n then
    weight P₂ a₂ (retained P₁ a₁ q (n-(q : ℤ)*h) J)
  else 0

theorem anchoredWeight_eq (P₁ P₂ : Finset ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ) (n : ℤ)
    (J h : ℕ) (hh : h ∈ Icc 1 J) :
    anchoredWeight P₁ P₂ a₁ a₂ q n J h =
      if survives P₁ a₁ n then weight P₂ a₂ (retained P₁ a₁ q (n-(q : ℤ)*h) J)
      else 0 := by
  by_cases h₁ : survives P₁ a₁ n
  · by_cases h₂ : survives P₂ a₂ n
    · simp [anchoredWeight,h₁,h₂]
    · have hn : n ∈ retained P₁ a₁ q (n-(q : ℤ)*h) J := by
        exact mem_filter.mpr ⟨mem_image.mpr ⟨h,hh,by ring⟩,h₁⟩
      have hnot : ¬ ∀ t ∈ retained P₁ a₁ q (n-(q : ℤ)*h) J, survives P₂ a₂ t :=
        fun ht => h₂ (ht n hn)
      simp [anchoredWeight,h₁,h₂,weight,hnot]
  · simp [anchoredWeight,h₁]



private theorem mean_anchored (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    {q J B h : ℕ} (n : ℤ) (hh : h ∈ Icc 1 J) (hq : q.Prime) (hB : 0 < B)
    (hJ : 2*J ≤ B) (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ p ∈ P₂, p.Prime ∧ B < p ∧ p < q) :
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      anchoredWeight P₁ P₂ a₁ a₂ q n J h))-sieveDensity P₁| ≤
      (2*(J : ℝ)^2/(B : ℝ))*sieveDensity P₁ := by
  let event (a₁ : ResidueChoices P₁) : ℝ := if survives P₁ a₁ n then 1 else 0
  let g (a₁ : ResidueChoices P₁) : ℝ :=
    mean (fun a₂ : ResidueChoices P₂ => anchoredWeight P₁ P₂ a₁ a₂ q n J h)
  have hpoint (a₁ : ResidueChoices P₁) :
      |g a₁-event a₁| ≤ (2*(J : ℝ)^2/(B : ℝ))*event a₁ := by
    unfold g event
    simp_rw [anchoredWeight_eq P₁ P₂ a₁ _ q n J h hh]
    by_cases hs : survives P₁ a₁ n
    · simpa [hs] using mean_weight_short_progression P₂
        (retained P₁ a₁ q (n-(q : ℤ)*h) J) hq hB hJ hP₂ (Finset.filter_subset _ _)
    · simp [hs, mean_const]
  have hm : mean event = sieveDensity P₁ := mean_survival P₁ hP₁ n
  change |mean g-sieveDensity P₁| ≤ _
  rw [← hm, ← mean_sub]
  exact (abs_mean_le _).trans ((mean_mono hpoint).trans_eq (mean_mul _ _))



theorem first_anchored_weight_moment (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Q : Finset ℕ)
    (J B h : ℕ) [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (hq : ∀ q ∈ Q, q.Prime) (hB : 0 < B) (hJ : 2*J ≤ B) (hh : h ∈ Icc 1 J)
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ q ∈ Q, ∀ p ∈ P₂, p.Prime ∧ B < p ∧ p < q) :
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      ∑ n ∈ N, ∑ q ∈ Q, anchoredWeight P₁ P₂ a₁ a₂ q n J h)) -
        (N.card : ℝ)*Q.card*sieveDensity P₁| ≤
      (2*(J : ℝ)^2/(B : ℝ))*sieveDensity P₁*N.card*Q.card := by
  simp_rw [mean_sum]
  exact abs_double_sum_sub_le N Q
    (fun n q => mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      anchoredWeight P₁ P₂ a₁ a₂ q n J h))) _ _
    (fun n _ q hqQ => mean_anchored P₁ P₂ n hh (hq q hqQ) hB hJ hP₁ (hP₂ q hqQ))

end Goldbach.IsolatedLoggap
