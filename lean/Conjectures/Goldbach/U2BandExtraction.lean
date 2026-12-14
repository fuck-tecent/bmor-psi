import Mathlib
import Conjectures.Goldbach.U2BandSieve

namespace WindowRamare
open Finset
noncomputable section
/- The next three lemmas are adapted from Ms02AdaptiveBandBonferroniAndRamareSplit
   (goldbach-proofs aafb9bb2411d68bac9e21fcb8615502cd814373e, Apache-2.0).
   We use an arbitrary upper endpoint for the window. -/
private lemma ms02_card_Ioc_zero_filter_dvd (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 N).filter (fun n => d ∣ n)).card = N / d := by
  have heq : (Finset.Ioc 0 N).filter (fun n => d ∣ n) =
      (Finset.Ioc 0 (N / d)).image (fun k => d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp at hn0
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hnN)
    · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hk0, ?_⟩, dvd_mul_right d k⟩
      exact le_trans (Nat.mul_le_mul_left d hkN) (Nat.mul_div_le N d)
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ioc,
    Nat.sub_zero]

private lemma ms02_ramare_pointwise (P_band : Finset ℕ) (hP : ∀ p ∈ P_band, p.Prime)
    (u F : ℕ → ℂ)
    (hu_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → u (a * b) = u a * u b)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1 ∧ ‖F n‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    let k_hit : ℕ → ℕ := fun m => (P_band.filter (fun p => p ∣ m)).card
    let ramare : ℕ → ℂ := fun m =>
      (P_band.filter (fun p => p ∣ m)).sum
        (fun p => u p * (u (m / p) / (((1 + k_hit (m / p) : ℕ) : ℂ))))
    ‖(u n - ramare n) * F n‖ ≤
      (if k_hit n = 0 then (1 : ℝ) else 0) +
        2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by
  intro k_hit ramare
  have hu_le : ‖u n‖ ≤ 1 := (hbound n hn).1
  have hF_le : ‖F n‖ ≤ 1 := (hbound n hn).2
  have hmulF : ‖(u n - ramare n) * F n‖ ≤ ‖u n - ramare n‖ := by
    rw [norm_mul]
    calc ‖u n - ramare n‖ * ‖F n‖ ≤ ‖u n - ramare n‖ * 1 :=
          mul_le_mul_of_nonneg_left hF_le (norm_nonneg _)
      _ = ‖u n - ramare n‖ := mul_one _
  have herase_sub : ∀ p ∈ P_band.filter (fun p => p ∣ n),
      (P_band.filter (fun q => q ∣ n)).erase p ⊆ P_band.filter (fun q => q ∣ n / p) := by
    intro p hp q hq
    rw [Finset.mem_erase, Finset.mem_filter] at hq
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hq.2.1, ?_⟩
    have hcop : Nat.Coprime q p := (Nat.coprime_primes (hP q hq.2.1) (hP p hp.1)).mpr hq.1
    have hq_dvd : q ∣ p * (n / p) := by
      rw [Nat.mul_div_cancel' hp.2]
      exact hq.2.2
    exact hcop.dvd_of_dvd_mul_left hq_dvd
  have hk_le : ∀ p ∈ P_band.filter (fun p => p ∣ n), k_hit n ≤ 1 + k_hit (n / p) := by
    intro p hp
    have hcard := Finset.card_le_card (herase_sub p hp)
    rw [Finset.card_erase_of_mem hp] at hcard
    change (P_band.filter (fun q => q ∣ n)).card ≤ 1 + (P_band.filter (fun q => q ∣ n / p)).card
    omega
  by_cases hk0 : k_hit n = 0
  · have hempty : P_band.filter (fun p => p ∣ n) = ∅ := Finset.card_eq_zero.mp hk0
    have hram0 : ramare n = 0 := by simp [ramare, hempty]
    simp only [hk0, ↓reduceIte]
    have hsq_nonneg : (0 : ℝ) ≤ ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) :=
      Nat.cast_nonneg _
    calc ‖(u n - ramare n) * F n‖ ≤ ‖u n - ramare n‖ := hmulF
      _ = ‖u n‖ := by simp [hram0]
      _ ≤ 1 := hu_le
      _ ≤ 1 + 2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by linarith
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hsq0 : (P_band.filter (fun p => p ^ 2 ∣ n)).card = 0
    · have hno_sq : ∀ p ∈ P_band, ¬ p ^ 2 ∣ n := by
        intro p hp hdvd
        have hmem : p ∈ P_band.filter (fun p => p ^ 2 ∣ n) := Finset.mem_filter.mpr ⟨hp, hdvd⟩
        have hpos : 0 < (P_band.filter (fun p => p ^ 2 ∣ n)).card :=
          Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      have hram_eq : ramare n = u n := by
        have hterm : ∀ p ∈ P_band.filter (fun p => p ∣ n),
            u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ))) = u n / ((k_hit n : ℕ) : ℂ) := by
          intro p hp
          have hpP : p ∈ P_band := (Finset.mem_filter.mp hp).1
          have hpdvd : p ∣ n := (Finset.mem_filter.mp hp).2
          have hp_prime : p.Prime := hP p hpP
          have hnot_dvd : ¬ p ∣ n / p := by
            intro h
            apply hno_sq p hpP
            rw [sq]
            have h1 : p * p ∣ p * (n / p) := mul_dvd_mul_left p h
            rwa [Nat.mul_div_cancel' hpdvd] at h1
          have hcop : Nat.Coprime p (n / p) := hp_prime.coprime_iff_not_dvd.mpr hnot_dvd
          have hnp_pos : 1 ≤ n / p := by
            rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
            · have := Nat.mul_div_cancel' hpdvd
              rw [h0, mul_zero] at this
              omega
            · exact hpos
          have hu_eq : u p * u (n / p) = u n := by
            rw [← hu_mul p (n / p) hp_prime.one_lt.le hnp_pos hcop, Nat.mul_div_cancel' hpdvd]
          have hfilter_eq : P_band.filter (fun q => q ∣ n / p) =
              (P_band.filter (fun q => q ∣ n)).erase p := by
            refine Finset.Subset.antisymm ?_ (herase_sub p hp)
            intro q hq
            rw [Finset.mem_filter] at hq
            rw [Finset.mem_erase, Finset.mem_filter]
            refine ⟨?_, hq.1, dvd_trans hq.2 (Nat.div_dvd_of_dvd hpdvd)⟩
            rintro rfl
            exact hnot_dvd hq.2
          have hk_eq : 1 + k_hit (n / p) = k_hit n := by
            change 1 + (P_band.filter (fun q => q ∣ n / p)).card =
              (P_band.filter (fun q => q ∣ n)).card
            rw [hfilter_eq, Finset.card_erase_of_mem hp]
            have hpos : 0 < (P_band.filter (fun q => q ∣ n)).card := Finset.card_pos.mpr ⟨p, hp⟩
            omega
          rw [hk_eq, ← mul_div_assoc, hu_eq]
        calc ramare n = (P_band.filter (fun p => p ∣ n)).sum (fun _ => u n / ((k_hit n : ℕ) : ℂ)) :=
              Finset.sum_congr rfl hterm
          _ = ((k_hit n : ℕ) : ℂ) * (u n / ((k_hit n : ℕ) : ℂ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = u n := by
              have hkne : ((k_hit n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
              exact mul_div_cancel₀ _ hkne
      rw [hram_eq, sub_self, zero_mul, norm_zero]
      positivity
    · have hsq_ge1 : (1 : ℝ) ≤ ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast (show 1 ≤ (P_band.filter (fun p => p ^ 2 ∣ n)).card by omega)
      have hram_le : ‖ramare n‖ ≤ 1 := by
        have hk_pos : (0 : ℝ) < (k_hit n : ℝ) := Nat.cast_pos.mpr (by omega)
        calc ‖ramare n‖
            ≤ (P_band.filter (fun p => p ∣ n)).sum
                (fun p => ‖u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ)))‖) :=
              norm_sum_le _ _
          _ ≤ (P_band.filter (fun p => p ∣ n)).sum (fun _ => 1 / (k_hit n : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpP : p ∈ P_band := (Finset.mem_filter.mp hp).1
              have hpdvd : p ∣ n := (Finset.mem_filter.mp hp).2
              have hp1 : 1 ≤ p := (hP p hpP).one_lt.le
              have hnp1 : 1 ≤ n / p := by
                rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
                · have := Nat.mul_div_cancel' hpdvd
                  rw [h0, mul_zero] at this
                  omega
                · exact hpos
              have hup : ‖u p‖ ≤ 1 := (hbound p hp1).1
              have hunp : ‖u (n / p)‖ ≤ 1 := (hbound (n / p) hnp1).1
              have hden_le : (k_hit n : ℝ) ≤ ((1 + k_hit (n / p) : ℕ) : ℝ) :=
                Nat.cast_le.mpr (hk_le p hp)
              rw [norm_mul, norm_div, Complex.norm_natCast]
              have hdiv_le : ‖u (n / p)‖ / ((1 + k_hit (n / p) : ℕ) : ℝ) ≤ 1 / (k_hit n : ℝ) := by
                calc ‖u (n / p)‖ / ((1 + k_hit (n / p) : ℕ) : ℝ)
                    ≤ 1 / ((1 + k_hit (n / p) : ℕ) : ℝ) :=
                      div_le_div_of_nonneg_right hunp (Nat.cast_nonneg _)
                  _ ≤ 1 / (k_hit n : ℝ) :=
                      one_div_le_one_div_of_le hk_pos hden_le
              calc ‖u p‖ * (‖u (n / p)‖ / ((1 + k_hit (n / p) : ℕ) : ℝ))
                  ≤ 1 * (1 / (k_hit n : ℝ)) :=
                    mul_le_mul hup hdiv_le (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) zero_le_one
                _ = 1 / (k_hit n : ℝ) := one_mul _
          _ = (k_hit n : ℝ) * (1 / (k_hit n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := mul_one_div_cancel hk_pos.ne'
      calc ‖(u n - ramare n) * F n‖ ≤ ‖u n - ramare n‖ := hmulF
        _ ≤ ‖u n‖ + ‖ramare n‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hu_le hram_le
        _ ≤ 2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by linarith

private lemma ms02_ramare_part (Z W : ℕ) (P_band : Finset ℕ)
    (hZ : 1 ≤ Z) (hP : ∀ p ∈ P_band, p.Prime)
    (u F : ℕ → ℂ)
    (hu_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → u (a * b) = u a * u b)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1 ∧ ‖F n‖ ≤ 1) :
    let I : Finset ℕ := Finset.Ioc Z W
    let k_hit : ℕ → ℕ := fun n => (P_band.filter (fun p => p ∣ n)).card
    let avoiders : Finset ℕ := I.filter (fun n => k_hit n = 0)
    let ramare : ℕ → ℂ := fun n =>
      (P_band.filter (fun p => p ∣ n)).sum
        (fun p => u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ))))
    ‖I.sum (fun n => u n * F n) - I.sum (fun n => ramare n * F n)‖ ≤
      (avoiders.card : ℝ) +
        2 * (P_band.sum (fun p => ((I.filter (fun n => p ^ 2 ∣ n)).card : ℝ))) := by
  intro I k_hit avoiders ramare
  have hsub : I.sum (fun n => u n * F n) - I.sum (fun n => ramare n * F n) =
      I.sum (fun n => (u n - ramare n) * F n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsub]
  have hle : ‖I.sum (fun n => (u n - ramare n) * F n)‖ ≤
      I.sum (fun n =>
        (if k_hit n = 0 then (1 : ℝ) else 0) +
          2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) := by
    calc ‖I.sum (fun n => (u n - ramare n) * F n)‖
        ≤ I.sum (fun n => ‖(u n - ramare n) * F n‖) := norm_sum_le _ _
      _ ≤ I.sum (fun n =>
            (if k_hit n = 0 then (1 : ℝ) else 0) +
              2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := by
            have := (Finset.mem_Ioc.mp hn).1
            omega
          exact ms02_ramare_pointwise P_band hP u F hu_mul hbound n hn1
  have hrhs : I.sum (fun n =>
        (if k_hit n = 0 then (1 : ℝ) else 0) +
          2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) =
      (avoiders.card : ℝ) +
        2 * (P_band.sum (fun p => ((I.filter (fun n => p ^ 2 ∣ n)).card : ℝ))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · simp only [avoiders, Finset.sum_boole]
    · congr 1
      have h1 : I.sum (fun n => ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) =
          I.sum (fun n => P_band.sum (fun p => if p ^ 2 ∣ n then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [Finset.sum_boole]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_boole]
  linarith


lemma tailBound (M N : ℕ) (hM : 0 < M) :
    ∑ p ∈ Ioc M N, 1 / (p:ℝ)^2 ≤ 1 / (M:ℝ) := by
  by_cases h : M ≤ N
  · suffices ∑ p ∈ Ioc M N, 1 / (p:ℝ)^2 ≤ 1 / (M:ℝ) - 1 / (N:ℝ) by
      exact this.trans (sub_le_self _ (by positivity))
    induction N, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, Nat.cast_succ]
      have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have he : 1 / ((n:ℝ)+1)^2 ≤ 1 / (n:ℝ) - 1 / ((n:ℝ)+1) := by
        field_simp
        nlinarith
      linarith
  · rw [Ioc_eq_empty_of_le (by omega), sum_empty]; positivity

lemma squares (M N T x w : ℕ) (P : Finset ℕ) (hP : P ⊆ Ioc M N)
    (hM : 0 < M) (hw : w ≤ T) :
    (∑ p ∈ P, (((Ioc x w).filter (fun n => p^2 ∣ n)).card:ℝ)) ≤ (T:ℝ) / M := by
  calc
    _ ≤ ∑ p ∈ P, (T:ℝ) * (1 / (p:ℝ)^2) := by
      refine sum_le_sum fun p hp => ?_
      have pp := (mem_Ioc.mp (hP hp)).1
      have pos : 0 < p := by omega
      have hs : (Ioc x w).filter (fun n => p^2 ∣ n) ⊆ (Ioc 0 T).filter (fun n => p^2 ∣ n) := by
        intro n hn
        simp only [mem_filter, mem_Ioc] at hn ⊢
        exact ⟨by omega,hn.2⟩
      apply (Nat.cast_le.mpr (card_le_card hs)).trans
      rw [ms02_card_Ioc_zero_filter_dvd T _ (by positivity), ← mul_div_assoc, mul_one,
          le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self T (p^2)
    _ ≤ ∑ p ∈ Ioc M N, (T:ℝ) * (1 / (p:ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg hP (by intros; positivity)
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div (T:ℝ)]
      exact mul_le_mul_of_nonneg_left (tailBound M N hM) (by positivity)



def row (x w : ℕ) (u v F : ℕ → ℂ) (a : ℕ) :=
  ∑ n ∈ (Ioc x w).filter (fun n => a ∣ n), u a * v (n/a) * F n

lemma row_eq (x w T A a : ℕ) (hw : w ≤ T) (ha : A < a) (hA : 0 < A)
    (u v F : ℕ → ℂ) :
    row x w u v F a = ∑ b ∈ Icc 1 (T/A),
      if x < a*b ∧ a*b ≤ w then u a * v b * F (a*b) else 0 := by
  unfold row
  rw [← sum_filter]
  refine sum_bij' (fun n _ => n/a) (fun b _ => a*b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have eq := Nat.mul_div_cancel' hd
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    rw [mem_filter,mem_Icc,eq]
    have h3 : 0 < n/a := Nat.pos_of_mul_pos_left (by omega : 0 < a*(n/a))
    exact ⟨⟨h3,(Nat.div_le_div_left ha.le hA).trans (Nat.div_le_div_right (h2.trans hw))⟩,h1,h2⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_filter.mp hb).2, dvd_mul_right _ _⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro b _
    exact Nat.mul_div_cancel_left b (by omega)
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

lemma dyadic (K : ℕ) (g : ℕ → ℂ) (R : ℝ)
    (hg : ∀ j < K, ‖∑ a ∈ Ioc (2^j) (2*2^j), g a‖ ≤ R) :
    ‖∑ a ∈ Ioc 1 (2^K), g a‖ ≤ K * R := by
  induction K with
  | zero => simp
  | succ k ih =>
    have h := hg k (by omega)
    rw [pow_succ', ← sum_Ioc_consecutive g (show 1 ≤ (2:ℕ)^k by exact Nat.one_le_pow _ _ (by decide))
      (show (2:ℕ)^k ≤ 2*2^k by omega), Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (ih (fun j hj => hg j (by omega))) h)

lemma switch (P : Finset ℕ) (x w M : ℕ) (hp : P ⊆ Ioc 1 M) (f v F : ℕ → ℂ) :
    (∑ n ∈ Ioc x w, (∑ p ∈ P.filter (fun p => p ∣ n), f p * v (n/p)) * F n) =
      ∑ a ∈ Ioc 1 M, row x w (fun a => if a ∈ P then f a else 0) v F a := by
  simp only [sum_mul, sum_filter]
  rw [sum_comm]
  rw [← sum_subset hp (f := row x w (fun a => if a ∈ P then f a else 0) v F)
    (by intro a _ ha; simp [row, ha])]
  refine sum_congr rfl fun a ha => ?_
  simp [row,ha,sum_filter]


set_option maxRecDepth 4000 in
lemma numerical (X Y : ℝ) (hx : 0 < X) (hy : 4 ≤ Y) :
    X/Y^3 + 2 * (3*X/Y^200) + Y^8 * (X/Y^11) < X/Y := by
  have yp : 0 < Y := by linarith
  have h := div_le_div_of_nonneg_left (show 0 ≤ 3*X by positivity)
    (show 0 < Y^3 by positivity) (pow_le_pow_right₀ (show 1 ≤ Y by linarith) (by decide : 3 ≤ 200))
  apply lt_of_le_of_lt (b := X/Y^3 + 2 * (3*X/Y^3) + Y^8 * (X/Y^11)) (by linarith)
  field_simp
  nlinarith

lemma cube (Y j X : ℕ) (hy : 4 ≤ Y) (hj : j < Y^8) (hx : 2^(Y^100) ≤ X) :
    ((2:ℕ)^j)^3 ≤ X := by
  rw [← pow_mul]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hx
  have h := Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 9 ≤ 100)
  rw [show 9 = 8+1 by rfl, pow_succ] at h
  nlinarith

end
end WindowRamare
open WindowRamare Finset




set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.U2BandExtraction : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => f 1 = 1 ∧ (∀ n, ‖f n‖ ≤ 1) ∧
      ∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m * f n
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ X Y : ℕ, Y₀ ≤ Y → 2^(Y^100 : ℕ) ≤ X →
    ∀ x H : ℕ, X ≤ x → x ≤ 2*X → 1 ≤ H → H ≤ X →
    ∀ (f : ℕ → ℂ) (α : ℝ), B f →
    (X : ℝ) / Y ≤ ‖∑ n ∈ Finset.Ioc x (x+H), f n * e (α*n)‖ →
    ∃ A : ℕ, Y^190 ≤ A ∧ A^3 ≤ X ∧ ∃ u v : ℕ → ℂ,
    (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
    (X : ℝ) / (Y : ℝ)^11 ≤
      ‖∑ a ∈ Finset.Ioc A (2*A), ∑ b ∈ Finset.Icc 1 (3*X/A),
        if x < a*b ∧ a*b ≤ x+H then u a * v b * e (α*(a*b : ℕ)) else 0‖) := by
  classical
  obtain ⟨Y₀,_,sieve⟩ := Conjectures.Goldbach.U2BandSieve
  dsimp only
  refine ⟨max 4 Y₀, by omega, ?_⟩
  intro X Y hY hX x H hx hxx _ hH f α hf hlarge
  have hy : 4 ≤ Y := by omega
  have yp : 0 < Y := by omega
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hX
  let P := (Ioc (Y^200) (2^(Y^8))).filter Nat.Prime
  let I := Ioc x (x+H)
  let F := fun n : ℕ => Complex.exp (2 * Real.pi * Complex.I * (↑(α * n) : ℂ))
  let k := fun n : ℕ => (P.filter (fun p => p ∣ n)).card
  let v := fun n : ℕ => f n / ((1 + k n : ℕ) : ℂ)
  let u := fun a : ℕ => if a ∈ P then f a else 0
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hu : ∀ a, ‖u a‖ ≤ 1 := by
    intro a
    unfold u
    split
    · exact hf.2.1 a
    · simp
  have hv : ∀ b, ‖v b‖ ≤ 1 := by
    intro b
    unfold v
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
    exact (hf.2.1 b).trans (by exact_mod_cast (show 1 ≤ 1 + k b by omega))
  have hb (n : ℕ) (_ : 1 ≤ n) : ‖f n‖ ≤ 1 ∧ ‖F n‖ ≤ 1 := by
    refine ⟨hf.2.1 n, ?_⟩
    simp [F,Complex.norm_exp]
  have hram := ms02_ramare_part x (x+H) P (by omega) hP f F
    (fun a b _ _ => hf.2.2 a b) hb
  let D := I.filter (fun n => k n = 0)
  have hmiss : (D.card:ℝ) ≤ (X:ℝ)/Y^3 := by
    have hs := sieve X Y (by omega) hX
    have hsub : D ⊆ (Icc 1 (3*X)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n) := by
      intro n hn
      obtain ⟨hn,hzero⟩ := mem_filter.mp hn
      have hi := mem_Ioc.mp hn
      refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), fun p hp hpn => ?_⟩
      have hpos : 0 < k n := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hpn⟩⟩
      omega
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (Y^3) (card_le_card hsub)).trans hs
  have hsqs := squares (Y^200) (2^(Y^8)) (3*X) x (x+H) P (filter_subset _ _) (by positivity) (by omega)
  push_cast at hsqs
  have hp1 : P ⊆ Ioc 1 (2^(Y^8)) := by
    intro p hp
    exact mem_Ioc.mpr ⟨(hP p hp).one_lt, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have htotal : (X:ℝ)/Y ≤ (X:ℝ)/Y^3 + 2 * (3*(X:ℝ)/(Y:ℝ)^200) +
      ‖∑ a ∈ Ioc 1 (2^(Y^8)), row x (x+H) u v F a‖ := by
    unfold u
    rw [← switch P x (x+H) _ hp1 f v F]
    apply hlarge.trans
    apply (norm_le_norm_sub_add _ _).trans
    exact add_le_add (hram.trans (add_le_add hmiss (mul_le_mul_of_nonneg_left hsqs (by norm_num)))) le_rfl
  by_contra hn
  have hd : ‖∑ a ∈ Ioc 1 (2^(Y^8)), row x (x+H) u v F a‖ ≤
      ((Y^8 : ℕ):ℝ) * ((X:ℝ)/(Y:ℝ)^11) := by
    apply dyadic
    intro j hj
    let A : ℕ := 2^j
    have hA : 0 < A := by unfold A; positivity
    change ‖∑ a ∈ Ioc A (2*A), row x (x+H) u v F a‖ ≤ _
    by_cases ha : Y^190 ≤ A
    · apply le_of_not_gt
      intro hgt
      refine hn ⟨A,ha,cube Y j X hy hj hX,u,v,hu,hv,?_⟩
      apply hgt.le.trans
      apply le_of_eq
      congr 1
      refine sum_congr rfl fun a h => ?_
      exact row_eq x (x+H) (3*X) A a (by omega) (mem_Ioc.mp h).1 hA u v F
    · have hlow : 2*A ≤ Y^200 := by
        have ht := Nat.pow_le_pow_right yp (by decide : 191 ≤ 200)
        rw [show 191 = 190+1 by rfl, pow_succ] at ht
        nlinarith
      rw [sum_eq_zero]
      · rw [norm_zero]; positivity
      intro a h
      have hnot : a ∉ P := fun hp => (not_lt_of_ge ((mem_Ioc.mp h).2.trans hlow))
        (mem_Ioc.mp (mem_filter.mp hp).1).1
      simp [row,u,hnot]
  push_cast at hd
  exact (not_lt_of_ge (htotal.trans (add_le_add le_rfl hd)))
    (numerical X Y (by positivity) (by exact_mod_cast hy))
