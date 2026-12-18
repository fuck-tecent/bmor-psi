import Mathlib

namespace Conjectures.OddPerfect.ZelinskyZ05Aux

private lemma minFac_ge_three {R : ℕ} (hR1 : 1 < R) (hodd : Odd R) : 3 ≤ R.minFac := by
  have hp : R.minFac.Prime := Nat.minFac_prime (by omega)
  have h2le : 2 ≤ R.minFac := hp.two_le
  have hne2 : R.minFac ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ R := h2 ▸ Nat.minFac_dvd R
    rcases hodd with ⟨k, hk⟩
    omega
  omega

private lemma three_mul_minFac_le {R : ℕ} (hR1 : 1 < R) (hodd : Odd R)
    (htot : 2 * R.totient < R) : 3 * R.minFac ≤ R := by
  have hp : R.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : R.minFac ∣ R := Nat.minFac_dvd R
  rcases hdvd with ⟨m, hm⟩
  have hm_ne0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; omega
  have hm_ne1 : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hm
    have hRprime : R.Prime := hm ▸ hp
    have hphi : R.totient = R - 1 := Nat.totient_prime hRprime
    omega
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hm_odd
    · exfalso
      have h2R : 2 ∣ R := by
        rw [hm, hk]
        exact ⟨R.minFac * k, by ring⟩
      rcases hodd with ⟨j, hj⟩
      omega
    · exact hm_odd
  have hm3 : 3 ≤ m := by
    rcases hm_odd with ⟨k, hk⟩
    omega
  calc 3 * R.minFac = R.minFac * 3 := by ring
    _ ≤ R.minFac * m := Nat.mul_le_mul_left _ hm3
    _ = R := hm.symm

private lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hih : ∏ b ∈ s, f b ≤ ∏ b ∈ s, g b :=
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => hfg b (Finset.mem_insert_of_mem hb))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

lemma zelinskyZ05 :
    open scoped Classical in
    ∀ R : ℕ, 1 < R → Odd R → Squarefree R → 2*R.totient < R →
     let I := R.primeFactors
     let H := fun (x : ℕ → ℝ) => (R:ℝ)*∏ p ∈ I, (1-x p/R)
     let L := fun (x : ℕ → ℝ) (p : ℕ) =>
       (R:ℝ)*(1-p*x p/R)*∏ q ∈ I.erase p, (1-x q/R)
     let B := 2*(R.totient:ℝ)
     (∃ x : ℕ → ℝ, (∀ p ∈ I, 0 < x p ∧ x p < 1/2) ∧
       B < H x ∧ ∀ p ∈ I, L x p < B) ↔
     L (fun _ => 1/2) R.minFac < B := by
  classical
  intro R hR1 hodd _hsq htot
  dsimp only
  set I : Finset ℕ := R.primeFactors
  set p0 : ℕ := R.minFac
  set H : (ℕ → ℝ) → ℝ := fun x => (R : ℝ) * ∏ p ∈ I, (1 - x p / (R : ℝ))
  set L : (ℕ → ℝ) → ℕ → ℝ := fun x p =>
    (R : ℝ) * (1 - (p : ℝ) * x p / (R : ℝ)) * ∏ q ∈ I.erase p, (1 - x q / (R : ℝ))
  set B : ℝ := 2 * (R.totient : ℝ)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hp0_ge3 : 3 ≤ p0 := minFac_ge_three hR1 hodd
  have hp0_prime : p0.Prime := Nat.minFac_prime (by omega)
  have hp0_mem : p0 ∈ I := Nat.mem_primeFactors.mpr ⟨hp0_prime, Nat.minFac_dvd R, by omega⟩
  have h3p0_le : 3 * p0 ≤ R := three_mul_minFac_le hR1 hodd htot
  have h3p0_real : 3 * (p0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast h3p0_le
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (by omega : 0 < p0)
  have hp0_gt1 : (1 : ℝ) < (p0 : ℝ) := by exact_mod_cast (by omega : 1 < p0)
  have hB_lt_R : B < (R : ℝ) := by
    have : (2 * R.totient : ℝ) < (R : ℝ) := by exact_mod_cast htot
    simpa [B] using this
  have h1sub_p0_pos : ∀ t : ℝ, t ≤ 1 / 2 → 0 < 1 - (p0 : ℝ) * t / (R : ℝ) := by
    intro t ht
    have h1 : (p0 : ℝ) * t ≤ (p0 : ℝ) * (1 / 2) := by nlinarith
    have h2 : (p0 : ℝ) * t / (R : ℝ) < 1 := by
      rw [div_lt_one hRpos]; linarith
    linarith
  have h1sub_pos : ∀ t : ℝ, t ≤ 1 / 2 → 0 < 1 - t / (R : ℝ) := by
    intro t ht
    have h2 : t / (R : ℝ) < 1 := by
      rw [div_lt_one hRpos]; linarith
    linarith
  constructor
  · rintro ⟨x, hx_mem, _hHx, hLx⟩
    have hLp0 : L x p0 < B := hLx p0 hp0_mem
    have hle_prod : ∏ q ∈ I.erase p0, (1 - (1 / 2 : ℝ) / (R : ℝ)) ≤
        ∏ q ∈ I.erase p0, (1 - x q / (R : ℝ)) := by
      refine prod_le_prod_nonneg (I.erase p0) (fun q _ => (h1sub_pos (1 / 2) le_rfl).le) fun q hq => ?_
      have hqI : q ∈ I := Finset.mem_of_mem_erase hq
      have hxq : x q < 1 / 2 := (hx_mem q hqI).2
      have hdiv : x q / (R : ℝ) < (1 / 2 : ℝ) / (R : ℝ) := div_lt_div_of_pos_right hxq hRpos
      linarith
    have hprod_pos : 0 < ∏ q ∈ I.erase p0, (1 - (1 / 2 : ℝ) / (R : ℝ)) :=
      Finset.prod_pos fun _ _ => h1sub_pos (1 / 2) le_rfl
    have hfac_lt : 1 - (p0 : ℝ) * (1 / 2 : ℝ) / (R : ℝ) < 1 - (p0 : ℝ) * x p0 / (R : ℝ) := by
      have hxp0 : x p0 < 1 / 2 := (hx_mem p0 hp0_mem).2
      have hmul : (p0 : ℝ) * x p0 < (p0 : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left hxp0 hp0_pos
      have hdiv : (p0 : ℝ) * x p0 / (R : ℝ) < (p0 : ℝ) * (1 / 2) / (R : ℝ) :=
        div_lt_div_of_pos_right hmul hRpos
      linarith
    have hfac_pos : 0 < 1 - (p0 : ℝ) * (1 / 2 : ℝ) / (R : ℝ) := h1sub_p0_pos (1 / 2) le_rfl
    have hL_lt : L (fun _ => 1 / 2) p0 < L x p0 := by
      dsimp only [L]
      have h1 : (R : ℝ) * (1 - (p0 : ℝ) * (1 / 2 : ℝ) / (R : ℝ)) <
          (R : ℝ) * (1 - (p0 : ℝ) * x p0 / (R : ℝ)) :=
        mul_lt_mul_of_pos_left hfac_lt hRpos
      have h2 : (R : ℝ) * (1 - (p0 : ℝ) * (1 / 2 : ℝ) / (R : ℝ)) *
          ∏ q ∈ I.erase p0, (1 - (1 / 2 : ℝ) / (R : ℝ)) <
          (R : ℝ) * (1 - (p0 : ℝ) * x p0 / (R : ℝ)) *
          ∏ q ∈ I.erase p0, (1 - (1 / 2 : ℝ) / (R : ℝ)) :=
        mul_lt_mul_of_pos_right h1 hprod_pos
      have h3 : (R : ℝ) * (1 - (p0 : ℝ) * x p0 / (R : ℝ)) *
          ∏ q ∈ I.erase p0, (1 - (1 / 2 : ℝ) / (R : ℝ)) ≤
          (R : ℝ) * (1 - (p0 : ℝ) * x p0 / (R : ℝ)) *
          ∏ q ∈ I.erase p0, (1 - x q / (R : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hle_prod ?_
        have : 0 < 1 - (p0 : ℝ) * x p0 / (R : ℝ) := lt_trans hfac_pos hfac_lt
        positivity
      exact lt_of_lt_of_le h2 h3
    exact lt_trans hL_lt hLp0
  · intro hhalf
    let f : ℝ → ℝ := fun t => H (fun _ => t)
    let g : ℝ → ℝ := fun t => L (fun _ => t) p0
    have hf_cont : Continuous f := by
      have hf_eq : f = fun t : ℝ => (R : ℝ) * (1 - t / (R : ℝ)) ^ I.card := by
        funext t; simp [f, H, Finset.prod_const]
      rw [hf_eq]
      exact continuous_const.mul ((continuous_const.sub (continuous_id.div_const (R : ℝ))).pow I.card)
    have hg_cont : Continuous g := by
      have hg_eq : g = fun t : ℝ => (R : ℝ) * (1 - (p0 : ℝ) * t / (R : ℝ)) * (1 - t / (R : ℝ)) ^ (I.erase p0).card := by
        funext t; simp [g, L, Finset.prod_const]
      rw [hg_eq]
      exact (continuous_const.mul (continuous_const.sub ((continuous_const.mul continuous_id).div_const (R : ℝ)))).mul
        ((continuous_const.sub (continuous_id.div_const (R : ℝ))).pow (I.erase p0).card)
    have hg0 : g 0 = (R : ℝ) := by
      simp [g, L]
    have hg_half : g (1 / 2) < B := hhalf
    have hB_mem : B ∈ Set.Icc (g (1 / 2)) (g 0) := ⟨hg_half.le, hg0 ▸ hB_lt_R.le⟩
    obtain ⟨t0, ht0_mem, hgt0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hg_cont.continuousOn hB_mem
    have ht0_pos : 0 < t0 := by
      rcases lt_or_eq_of_le ht0_mem.1 with h | h
      · exact h
      · exfalso; rw [← h, hg0] at hgt0; linarith
    have ht0_lt : t0 < 1 / 2 := by
      rcases lt_or_eq_of_le ht0_mem.2 with h | h
      · exact h
      · exfalso; rw [h] at hgt0; linarith
    have hgt0_lt_ft0 : g t0 < f t0 := by
      have hf_split : f t0 = (R : ℝ) * (1 - t0 / (R : ℝ)) *
          ∏ q ∈ I.erase p0, (1 - t0 / (R : ℝ)) := by
        dsimp only [f, H]
        rw [← Finset.mul_prod_erase I (fun _ => 1 - t0 / (R : ℝ)) hp0_mem, mul_assoc]
      rw [hf_split]
      dsimp only [g, L]
      have hprod_pos : 0 < ∏ q ∈ I.erase p0, (1 - t0 / (R : ℝ)) :=
        Finset.prod_pos fun _ _ => h1sub_pos t0 ht0_lt.le
      have hfac_lt : 1 - (p0 : ℝ) * t0 / (R : ℝ) < 1 - t0 / (R : ℝ) := by
        have hmul : t0 < (p0 : ℝ) * t0 := lt_mul_of_one_lt_left ht0_pos hp0_gt1
        have hdiv : t0 / (R : ℝ) < (p0 : ℝ) * t0 / (R : ℝ) := div_lt_div_of_pos_right hmul hRpos
        linarith
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hfac_lt hRpos) hprod_pos
    have hB_lt_ft0 : B < f t0 := hgt0 ▸ hgt0_lt_ft0
    have hev : ∀ᶠ t in nhds t0, B < f t :=
      hf_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hB_lt_ft0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set t : ℝ := min ((t0 + 1 / 2) / 2) (t0 + δ / 2)
    have ht_gt_t0 : t0 < t := by
      dsimp only [t]
      exact lt_min (by linarith) (by linarith)
    have ht_pos : 0 < t := lt_trans ht0_pos ht_gt_t0
    have ht_lt : t < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist : dist t t0 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt_t0)]
      have : t ≤ t0 + δ / 2 := min_le_right _ _
      linarith
    have hB_lt_ft : B < f t := hδ hdist
    have hgt_lt_gt0 : g t < g t0 := by
      dsimp only [g, L]
      have hprod_le : ∏ q ∈ I.erase p0, (1 - t / (R : ℝ)) ≤
          ∏ q ∈ I.erase p0, (1 - t0 / (R : ℝ)) := by
        refine prod_le_prod_nonneg (I.erase p0) (fun _ _ => (h1sub_pos t ht_lt.le).le) fun _ _ => ?_
        have : t0 / (R : ℝ) < t / (R : ℝ) := div_lt_div_of_pos_right ht_gt_t0 hRpos
        linarith
      have hprod_pos : 0 < ∏ q ∈ I.erase p0, (1 - t / (R : ℝ)) :=
        Finset.prod_pos fun _ _ => h1sub_pos t ht_lt.le
      have hfac_lt : 1 - (p0 : ℝ) * t / (R : ℝ) < 1 - (p0 : ℝ) * t0 / (R : ℝ) := by
        have hmul : (p0 : ℝ) * t0 < (p0 : ℝ) * t := mul_lt_mul_of_pos_left ht_gt_t0 hp0_pos
        have hdiv : (p0 : ℝ) * t0 / (R : ℝ) < (p0 : ℝ) * t / (R : ℝ) :=
          div_lt_div_of_pos_right hmul hRpos
        linarith
      have h1 : (R : ℝ) * (1 - (p0 : ℝ) * t / (R : ℝ)) * ∏ q ∈ I.erase p0, (1 - t / (R : ℝ)) <
          (R : ℝ) * (1 - (p0 : ℝ) * t0 / (R : ℝ)) * ∏ q ∈ I.erase p0, (1 - t / (R : ℝ)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hfac_lt hRpos) hprod_pos
      have h2 : (R : ℝ) * (1 - (p0 : ℝ) * t0 / (R : ℝ)) * ∏ q ∈ I.erase p0, (1 - t / (R : ℝ)) ≤
          (R : ℝ) * (1 - (p0 : ℝ) * t0 / (R : ℝ)) * ∏ q ∈ I.erase p0, (1 - t0 / (R : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hprod_le ?_
        have := h1sub_p0_pos t0 ht0_lt.le
        positivity
      exact lt_of_lt_of_le h1 h2
    refine ⟨fun _ => t, fun _ _ => ⟨ht_pos, ht_lt⟩, hB_lt_ft, fun p hp => ?_⟩
    have hLp_le_gt : L (fun _ => t) p ≤ g t := by
      dsimp only [g, L]
      have hcard : (I.erase p).card = (I.erase p0).card := by
        rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hp0_mem]
      have hprod_eq : (∏ _q ∈ I.erase p, (1 - t / (R : ℝ))) =
          ∏ _q ∈ I.erase p0, (1 - t / (R : ℝ)) := by
        simp [Finset.prod_const, hcard]
      rw [hprod_eq]
      have hprod_pos : 0 < ∏ _q ∈ I.erase p0, (1 - t / (R : ℝ)) :=
        Finset.prod_pos fun _ _ => h1sub_pos t ht_lt.le
      have hp0_le_p : p0 ≤ p := by
        have hmem := Nat.mem_primeFactors.mp hp
        exact Nat.minFac_le_of_dvd hmem.1.two_le hmem.2.1
      have hp0_le_p_real : (p0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0_le_p
      have hfac_le : 1 - (p : ℝ) * t / (R : ℝ) ≤ 1 - (p0 : ℝ) * t / (R : ℝ) := by
        have hmul : (p0 : ℝ) * t ≤ (p : ℝ) * t := mul_le_mul_of_nonneg_right hp0_le_p_real ht_pos.le
        have hdiv : (p0 : ℝ) * t / (R : ℝ) ≤ (p : ℝ) * t / (R : ℝ) :=
          div_le_div_of_nonneg_right hmul hRpos.le
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le hRpos.le) hprod_pos.le
    exact lt_of_le_of_lt hLp_le_gt (hgt0 ▸ hgt_lt_gt0)

end Conjectures.OddPerfect.ZelinskyZ05Aux

theorem Conjectures.OddPerfect.ZelinskyZ05 : (open scoped Classical in
∀ R : ℕ, 1 < R → Odd R → Squarefree R → 2*R.totient < R →
 let I := R.primeFactors
 let H := fun (x : ℕ → ℝ) => (R:ℝ)*∏ p ∈ I, (1-x p/R)
 let L := fun (x : ℕ → ℝ) (p : ℕ) =>
   (R:ℝ)*(1-p*x p/R)*∏ q ∈ I.erase p, (1-x q/R)
 let B := 2*(R.totient:ℝ)
 (∃ x : ℕ → ℝ, (∀ p ∈ I, 0 < x p ∧ x p < 1/2) ∧
   B < H x ∧ ∀ p ∈ I, L x p < B) ↔
 L (fun _ => 1/2) R.minFac < B) :=
  Conjectures.OddPerfect.ZelinskyZ05Aux.zelinskyZ05
