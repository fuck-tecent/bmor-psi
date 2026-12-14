import Mathlib
namespace T755
open Finset ArithmeticFunction
lemma inj {d : ℕ} (hd : Squarefree d) :
    Set.InjOn Nat.primeFactors ↑d.divisors := by
  intro a ha b hb he
  have h1 := Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have h2 := Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  rw [he] at h1
  exact h1.symm.trans h2
lemma sub {d : ℕ} (hd : Squarefree d) :
    d.divisors.image Nat.primeFactors ⊆ d.primeFactors.powerset := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hd.ne_zero)
lemma first (v : ℕ) (Z : ℝ) (b : ℕ) (hb : b ∣ v) (hv : Squarefree v) (hZ : 1 < Z) :
    let m := fun d : ℕ => ArithmeticFunction.moebius d
    let K := fun j : ℕ => (if j = 1 then (1 : ℤ) else 0) +
      (if j^2 < v then (∑ a ∈ j.divisors.filter (fun a => Z ≤ ((j/a : ℕ) : ℝ)), m a)
       else 0)
    let C := fun d : ℕ => ∑ j ∈ d.divisors, m (d/j) * K j
    ∀ d ∈ b.divisors, (∑ j ∈ d.divisors, C j) = K d ∧
       |C d| ≤ (3 : ℤ)^d.primeFactors.card := by
  intro m K C d hd
  constructor
  · apply (sum_eq_iff_sum_mul_moebius_eq (f:=C) (g:=K)).mpr _ d (Nat.pos_of_mem_divisors hd)
    intro n hn
    simpa only [Int.cast_id] using (Nat.sum_divisorsAntidiagonal' (n:=n) (fun a j => m a * K j))
  have sd := (hv.squarefree_of_dvd hb).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ j ∈ d.divisors, (2:ℤ)^j.primeFactors.card := by
      apply sum_le_sum
      intro j hj
      have sj := sd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hj)
      rw [abs_mul]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one (n:=d/j))) ?_
      by_cases h : j = 1
      · subst j
        have h0 : ((1:ℕ).divisors.filter (fun a => Z ≤ (((1:ℕ)/a : ℕ):ℝ))) = ∅ := by
          ext a
          by_cases a1 : a=1
          · subst a; simp [not_le.mpr hZ]
          · simp [a1]
        simp only [K, h0, sum_empty, ite_self]
        simp
      simp only [K, ite_eq_right h, zero_add]
      split_ifs
      · apply le_trans (abs_sum_le_sum_abs _ _)
        apply le_trans (b:=∑ _ ∈ j.divisors.filter (fun a => Z ≤ ((j/a : ℕ):ℝ)), (1:ℤ))
        · exact sum_le_sum (fun a _ => abs_moebius_le_one)
        rw [sum_const, nsmul_eq_mul, mul_one]
        have hh := card_le_card (sub sj)
        rw [card_image_of_injOn (inj sj),card_powerset] at hh
        exact_mod_cast (card_filter_le _ _).trans hh
      · rw [abs_zero]; positivity
    _ = ∑ s ∈ d.divisors.image Nat.primeFactors, (2:ℤ)^s.card := (sum_image (f:=fun s : Finset ℕ => (2:ℤ)^s.card) (inj sd)).symm
    _ ≤ ∑ s ∈ d.primeFactors.powerset, (2:ℤ)^s.card := sum_le_sum_of_subset_of_nonneg (sub sd) (by intros; positivity)
    _ = _ := by simpa only [prod_const,show (2:ℤ)+1 = 3 by rfl] using (prod_add_one (f:=fun _ : ℕ => (2:ℤ)) d.primeFactors).symm
end T755




open Finset ArithmeticFunction

namespace T755

lemma classify (T : Finset ℕ) (Z : ℝ) (hZ : 1 < Z)
    (hz : ∀ p ∈ T, Z ≤ (p : ℝ))
    (hne : T.Nonempty) (hv : (∏ p ∈ T, p) ≠ 0)
    (hs : ((∏ p ∈ T, p : ℕ) : ℝ) < Z^3) :
    (∃ p, T = {p}) ∨ ∃ p q, T = {p,q} ∧ q < p := by
  have hcard : T.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
    have hsub : ({a,b,c} : Finset ℕ) ⊆ T := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) hsub
    simp [hab,hac,hbc] at hd
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd
    apply hs.not_ge
    calc
      Z ^ 3 = Z * (Z * Z) := by ring
      _ ≤ (a : ℝ) * (b * (c : ℝ)) := by
        have hz' : 0 < Z := by linarith
        gcongr
        · exact hz a ha
        · exact hz b hb
        · exact hz c hc
      _ ≤ _ := by exact_mod_cast hh
  have hp := Finset.card_pos.mpr hne
  rcases (show T.card = 1 ∨ T.card = 2 by omega) with h|h
  · exact Or.inl (Finset.card_eq_one.mp h)
  obtain ⟨p,q,hpq,ht⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne hpq with h|h
  · exact Or.inr ⟨q,p,ht.trans (Finset.pair_comm _ _),h⟩
  exact Or.inr ⟨p,q,ht,h⟩

lemma sumM (b : ℕ) : (∑ d ∈ b.divisors, moebius d) = if b = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

lemma Ksmall (b : ℕ) (Z : ℝ) (hb : (b : ℝ) < Z) :
    (∑ a ∈ b.divisors.filter (fun a => Z ≤ ((b/a : ℕ) : ℝ)), moebius a) = (0 : ℤ) := by
  have hf : b.divisors.filter (fun a => Z ≤ ((b/a : ℕ) : ℝ)) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => h.2.not_gt (lt_of_le_of_lt (by exact_mod_cast Nat.div_le_self b a) hb)
  rw [hf,Finset.sum_empty]

lemma shift (v b p : ℕ) (Z : ℝ) (hZ : 1 < Z) (hp : p.Prime) (he : v = b*p) :
    b.divisors.filter (fun d => ((p*d : ℕ) : ℝ) ≤ (v : ℝ)/Z) =
      b.divisors.filter (fun d => Z ≤ ((b/d : ℕ) : ℝ)) := by
  ext d
  rw [Finset.mem_filter, Finset.mem_filter, and_congr_right_iff]
  intro hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [le_div_iff₀ (by linarith : 0 < Z), he, Nat.cast_mul, Nat.cast_mul]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (mul_pos hp' hd')]
  have hh : ((b / d : ℕ) : ℝ) * d = (b : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  rw [show (p : ℝ) * d * ((b / d : ℕ) : ℝ) = b * (p : ℝ) by
    calc _ = ((b / d : ℕ) : ℝ) * d * p := by ring
         _ = _ := by rw [hh]]


set_option maxHeartbeats 1200000 in
lemma cancel (v b : ℕ) (Z : ℝ) (hv : 0 < v) (hZ : 1 < Z)
    (h2 : Z^2 < (v : ℝ)) (h3 : (v : ℝ) < Z^3)
    (T : Finset ℕ) (hT : T = v.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < Z))
    (he : b * (∏ p ∈ T, p) = v) (hne : T.Nonempty) :
    (if b = 1 then (1 : ℤ) else 0) +
      (if b^2 < v then (∑ a ∈ b.divisors.filter (fun a => Z ≤ ((b/a : ℕ) : ℝ)), moebius a)
       else 0) -
      (∑ p ∈ v.primeFactors.filter (fun p => v < p^2),
        ∑ d ∈ b.divisors.filter (fun d => ((p*d : ℕ) : ℝ) ≤ (v : ℝ) / Z), moebius d) =
      (if v.Prime then 1 else 0) := by
  have hz : ∀ p ∈ T, Z ≤ (p : ℝ) := by
    rw [hT]
    intro p h
    exact le_of_not_gt (Finset.mem_filter.mp h).2
  have hpr : ∀ p ∈ T, Nat.Prime p := by
    rw [hT]
    exact fun p h => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at he; omega)
  have hp0 : (∏ p ∈ T, p) ≠ 0 := fun h => by rw [h,mul_zero] at he; omega
  have hm := Nat.le_of_dvd hv (show (∏ p ∈ T, p) ∣ v from ⟨b,by rw [mul_comm];exact he.symm⟩)
  have hf : v.primeFactors.filter (fun p => v < p^2) = T.filter (fun p => v < p^2) := by
    rw [hT]
    ext p
    simp only [Finset.mem_filter]
    have hi : v < p ^ 2 → ¬ (p : ℝ) < Z := by
      intro hy hz'
      have hw : (v : ℝ) < (p : ℝ)^2 := by exact_mod_cast hy
      exact (lt_trans h2 hw).not_ge (by gcongr)
    tauto
  rw [hf]
  rcases classify T Z hZ hz hne hp0 ((show (((∏ p ∈ T, p : ℕ) : ℝ)) ≤ v by exact_mod_cast hm).trans_lt h3) with
    ⟨p,ht⟩|⟨p,q,ht,hqp⟩
  · have hp := hpr p (by simp [ht])
    rw [ht,Finset.prod_singleton] at he
    have hprime : v.Prime ↔ b = 1 := by
      constructor
      · intro h
        have eq := (h.dvd_iff_eq hp.ne_one).mp (show p ∣ v from ⟨b,by rw [mul_comm]; exact he.symm⟩)
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [he, one_mul,eq])
      · intro h
        rwa [← he,h,one_mul]
    have hsq : b^2 < v ↔ v < p^2 := by
      rw [← he,pow_two,pow_two,Nat.mul_lt_mul_left hb,Nat.mul_lt_mul_right hp.pos]
    simp only [ht,hprime,hsq]
    by_cases hvp : v < p^2
    · simp only [ite_eq_left hvp,Finset.filter_singleton,Finset.sum_singleton,shift v b p Z hZ hp he.symm]
      ring
    simp [Finset.filter_singleton,hvp]
  have hp := hpr p (by simp [ht])
  have hq := hpr q (by simp [ht])
  have hpz := hz p (by simp [ht])
  have hqz := hz q (by simp [ht])
  rw [ht,Finset.prod_insert (by simpa using hqp.ne'),Finset.prod_singleton] at he
  have her : (b : ℝ) * (p * (q : ℝ)) = v := by exact_mod_cast he
  have hbz : (b : ℝ) < Z := by
    by_contra! h
    apply h3.not_ge
    rw [← her,show Z^3 = Z*(Z*Z) by ring]
    have hz' : 0 < Z := by linarith
    gcongr
  have hvq : ¬ v < q^2 := by
    have hl : p * q ≤ v := Nat.le_of_dvd hv ⟨b, by rw [mul_comm];exact he.symm⟩
    rw [pow_two]
    exact not_lt_of_ge ((Nat.mul_le_mul_right _ hqp.le).trans hl)
  have hprime : ¬ v.Prime := by
    intro hh
    have hd : p ∣ v := ⟨b*q,by rw [← he]; ring⟩
    have hd' : q ∣ v := ⟨b*p,by rw [← he]; ring⟩
    exact hqp.ne ((hh.dvd_iff_eq hq.ne_one).mp hd' |>.symm.trans ((hh.dvd_iff_eq hp.ne_one).mp hd))
  have hs : b.divisors.filter (fun d => ((p*d : ℕ) : ℝ) ≤ (v : ℝ) / Z) = b.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd
    have hl : (d : ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hd)
    rw [le_div_iff₀ (by linarith : 0 < Z), Nat.cast_mul, ← her]
    calc
      _ ≤ p * (b : ℝ) * q := by
        have hz' : 0 < Z := by linarith
        gcongr
      _ = _ := by ring
  rw [ht,Ksmall b Z hbz, ite_eq_right hprime]
  by_cases hvp : v < p^2
  · simp only [Finset.filter_insert,Finset.filter_singleton,hvp,hvq,↓reduceIte,ite_self,add_zero]
    rw [Finset.sum_insert (by simp), Finset.sum_empty, add_zero, hs, sumM, sub_self]
  have hb' : b ≠ 1 := by
    intro h
    apply hvp
    rw [← he,h,one_mul,pow_two]
    exact (Nat.mul_lt_mul_left hp.pos).mpr hqp
  simp [Finset.filter_insert,Finset.filter_singleton,hvp,hvq,hb']

end T755

theorem Conjectures.Goldbach.FixedEvenAsymmetricDivisorKernelLargePrimeCancellation : (by
  classical
  exact ∀ (v : ℕ) (Z : ℝ), Squarefree v → 1 < Z → Z^2 < (v : ℝ) → (v : ℝ) < Z^3 →
    let Y := (v : ℝ)/Z
    let b : ℕ := ∏ p ∈ v.primeFactors.filter (fun p : ℕ => (p : ℝ) < Z), p
    let m := fun d : ℕ => ArithmeticFunction.moebius d
    let K := fun j : ℕ => (if j = 1 then (1 : ℤ) else 0) +
      (if j^2 < v then (∑ a ∈ j.divisors.filter (fun a => Z ≤ ((j/a : ℕ) : ℝ)), m a)
       else 0)
    let C := fun d : ℕ => ∑ j ∈ d.divisors, m (d/j) * K j
    (∀ d ∈ b.divisors, (∑ j ∈ d.divisors, C j) = K d ∧
       |C d| ≤ (3 : ℤ)^d.primeFactors.card) ∧
    ((∃ p : ℕ, p ∈ v.primeFactors ∧ Z ≤ (p : ℝ)) →
      (∑ d ∈ b.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y), C d) -
      (∑ p ∈ v.primeFactors.filter (fun p => v < p^2),
        ∑ d ∈ b.divisors.filter (fun d => ((p*d : ℕ) : ℝ) ≤ Y), m d) =
      (if v.Prime then 1 else 0))) := by
  classical
  intro v Z hv hZ h2 h3
  intro Y b m K C
  let T := v.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < Z)
  have he : b * (∏ p ∈ T, p) = v := by
    exact (Finset.prod_filter_mul_prod_filter_not v.primeFactors (fun p : ℕ => (p : ℝ) < Z)
      (fun p => p)).trans (Nat.prod_primeFactors_of_squarefree hv)
  have hb : b ∣ v := ⟨_,he.symm⟩
  have hv0 := Nat.pos_of_ne_zero hv.ne_zero
  have hb0 := Nat.pos_of_ne_zero (show b ≠ 0 from fun h => by rw [h,zero_mul] at he; omega)
  have hh := T755.first v Z b hb hv hZ
  refine ⟨hh,?_⟩
  rintro ⟨p,hp,hpZ⟩
  have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hp,not_lt.mpr hpZ⟩
  have hpD := Finset.dvd_prod_of_mem (fun i : ℕ => i) hpT
  have hpb : b*p ≤ v := by
    apply Nat.le_of_dvd hv0
    nth_rw 1 [← he]
    exact Nat.mul_dvd_mul_left _ hpD
  have hy : b.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y) = b.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd
    have hdb : (d : ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb0 (Nat.dvd_of_mem_divisors hd)
    apply hdb.trans
    apply (le_div_iff₀ (show 0 < Z by linarith)).mpr
    exact (mul_le_mul_of_nonneg_left hpZ (Nat.cast_nonneg b)).trans (by exact_mod_cast hpb)
  rw [hy, (hh b (Nat.mem_divisors.mpr ⟨dvd_refl b,hb0.ne'⟩)).1]
  exact T755.cancel v b Z hv0 hZ h2 h3 T rfl he ⟨p,hpT⟩
