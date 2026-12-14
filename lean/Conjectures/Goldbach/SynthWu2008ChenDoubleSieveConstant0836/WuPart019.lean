import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart012
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart013
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart014

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3FiniteError

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3BadComplements (N d : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun m => m ≠ 0 ∧ ∃ q ∈ d.primeFactors, d * q ∣ m

theorem omega3_bad_complements_card_le (N d : ℕ) :
    (omega3BadComplements N d).card ≤ ∑ q ∈ d.primeFactors, N / (d * q) := by
  have heq : omega3BadComplements N d =
      d.primeFactors.biUnion (fun q => (range (N + 1)).filter
        (fun m => m ≠ 0 ∧ d * q ∣ m)) := by
    ext m
    simp only [omega3BadComplements, mem_filter, mem_biUnion]
    aesop
  rw [heq]
  exact card_biUnion_le.trans (sum_le_sum fun q _ => (Nat.card_multiples' N (d * q)).le)

theorem omega3_labels_card_le_allowed_outputs
    {L : Type*} {r N : ℕ} {η : ℝ}
    (S : Finset L) (out : L → ℕ) (t : L → Fin r → ℕ) (E : Finset ℕ)
    (hinj : Set.InjOn (fun a => (out a, t a)) S)
    (hN : 1 < N) (hη : 0 < η)
    (hout : ∀ a ∈ S, out a < N)
    (ht : ∀ a ∈ S, ∀ j, (t a j).Prime ∧ t a j ∣ N - out a ∧
      (N : ℝ) ^ η ≤ (t a j : ℝ)) :
    ((S.filter (fun a => out a ∈ E)).card : ℝ) ≤
      (1 / η) ^ r * (E.card : ℝ) := by
  let T := S.filter (fun a => out a ∈ E)
  have h :
      (T.card : ℝ) ≤ (1 / η) ^ r * ((E.image (fun b => N - b)).card : ℝ) := by
    refine omega3_labels_card_le_outputs T (fun a => N - out a) t
      (E.image (fun b => N - b)) ?_ ?_ hN hη ?_ ?_
    · intro a ha b hb heq
      obtain ⟨haS, _⟩ := mem_filter.mp ha
      obtain ⟨hbS, _⟩ := mem_filter.mp hb
      apply hinj haS hbS
      refine Prod.ext ?_ (show t a = t b from congr_arg Prod.snd heq)
      have := congr_arg Prod.fst heq
      have := hout a haS
      have := hout b hbS
      dsimp at *
      omega
    · intro a ha
      exact mem_image.mpr ⟨out a, (mem_filter.mp ha).2, rfl⟩
    · intro a ha
      exact ⟨Nat.sub_pos_of_lt (hout a (mem_filter.mp ha).1), Nat.sub_le _ _⟩
    · intro a ha
      exact ht a (mem_filter.mp ha).1
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_image_le) (by positivity))

theorem omega3_bad_labels_card_le
    {L : Type*} {r N d : ℕ} {η : ℝ}
    (S : Finset L) (out : L → ℕ) (t : L → Fin r → ℕ)
    (hinj : Set.InjOn (fun a => (out a, t a)) S)
    (hN : 1 < N) (hd : 0 < d) (hη : 0 < η)
    (hout : ∀ a ∈ S, out a < N)
    (hdvd : ∀ a ∈ S, d ∣ N - out a)
    (ht : ∀ a ∈ S, ∀ j, (t a j).Prime ∧ t a j ∣ N - out a ∧
      (N : ℝ) ^ η ≤ (t a j : ℝ)) :
    ((S.filter (fun a => ¬d.Coprime ((N - out a) / d))).card : ℝ) ≤
      (1 / η) ^ r * ∑ q ∈ d.primeFactors, ((N / (d * q) : ℕ) : ℝ) := by
  let T := S.filter (fun a => ¬d.Coprime ((N - out a) / d))
  have h : (T.card : ℝ) ≤ (1 / η) ^ r * ((omega3BadComplements N d).card : ℝ) := by
    refine omega3_labels_card_le_outputs T (fun a => N - out a) t
      (omega3BadComplements N d) ?_ ?_ hN hη ?_ ?_
    · intro a ha b hb heq
      obtain ⟨haS, _⟩ := mem_filter.mp ha
      obtain ⟨hbS, _⟩ := mem_filter.mp hb
      apply hinj haS hbS
      refine Prod.ext ?_ (show t a = t b from congr_arg Prod.snd heq)
      have := congr_arg Prod.fst heq
      have := hout a haS
      have := hout b hbS
      dsimp at *
      omega
    · intro a ha
      obtain ⟨haS, hbad⟩ := mem_filter.mp ha
      obtain ⟨q, hq, hqd, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),
        Nat.ne_of_gt (Nat.sub_pos_of_lt (hout a haS)), q,
        Nat.mem_primeFactors.mpr ⟨hq, hqd, Nat.ne_of_gt hd⟩, ?_⟩
      exact (Nat.dvd_div_iff_mul_dvd (hdvd a haS)).mp hqm
    · intro a ha
      exact ⟨Nat.sub_pos_of_lt (hout a (mem_filter.mp ha).1), Nat.sub_le _ _⟩
    · intro a ha
      exact ht a (mem_filter.mp ha).1
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast omega3_bad_complements_card_le N d

theorem omega3_bad_floor_sum_le {N d : ℕ} {η : ℝ}
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (hη : 0 < η)
    (hlarge : ∀ q ∈ d.primeFactors, (N : ℝ) ^ η ≤ (q : ℝ)) :
    (∑ q ∈ d.primeFactors, ((N / (d * q) : ℕ) : ℝ)) ≤
      (1 / η) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
  have hpow : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcard : (d.primeFactors.card : ℝ) ≤ 1 / η := by
    have heq : largePrimeDivisors d ((N : ℝ) ^ η) = d.primeFactors :=
      filter_eq_self.mpr hlarge
    rw [← heq]
    exact largePrimeDivisors_card_le_inv hN hd hdN hη
  calc
    _ ≤ ∑ _q ∈ d.primeFactors, (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
      apply sum_le_sum
      intro q hq
      calc
        _ ≤ (N : ℝ) / ((d : ℝ) * (q : ℝ)) := by
          simpa only [Nat.cast_mul] using (Nat.cast_div_le (m := N) (n := d * q) (α := ℝ))
        _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hd' hpow)
          (mul_le_mul_of_nonneg_left (hlarge q hq) hd'.le)
    _ = (d.primeFactors.card : ℝ) * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) := by simp
    _ ≤ (1 / η) * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem omega3_bad_labels_card_le_power
    {L : Type*} {r N d : ℕ} {η : ℝ}
    (S : Finset L) (out : L → ℕ) (t : L → Fin r → ℕ)
    (hinj : Set.InjOn (fun a => (out a, t a)) S)
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (hη : 0 < η)
    (hlarge : ∀ q ∈ d.primeFactors, (N : ℝ) ^ η ≤ (q : ℝ))
    (hout : ∀ a ∈ S, out a < N)
    (hdvd : ∀ a ∈ S, d ∣ N - out a)
    (ht : ∀ a ∈ S, ∀ j, (t a j).Prime ∧ t a j ∣ N - out a ∧
      (N : ℝ) ^ η ≤ (t a j : ℝ)) :
    ((S.filter (fun a => ¬d.Coprime ((N - out a) / d))).card : ℝ) ≤
      (1 / η) ^ (r + 1) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
  calc
    _ ≤ (1 / η) ^ r * ∑ q ∈ d.primeFactors, ((N / (d * q) : ℕ) : ℝ) :=
      omega3_bad_labels_card_le S out t hinj hN hd hη hout hdvd ht
    _ ≤ (1 / η) ^ r * ((1 / η) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) :=
      mul_le_mul_of_nonneg_left (omega3_bad_floor_sum_le hN hd hdN hη hlarge) (by positivity)
    _ = _ := by rw [pow_succ]; ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabTailSlope

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Real LiLiuPrereqBuchstab

theorem slope_formula {u : ℝ} (hu : 2 < u) :
    buchstabSlope u = (buchstab (u - 1) - buchstab u) / u := by
  simp only [buchstabSlope, not_le.mpr hu, ite_false]

theorem slope_tail_step {M C : ℝ} (hM : 3 ≤ M) (hC : 0 ≤ C)
    (h : ∀ u : ℝ, M ≤ u → |buchstabSlope u| ≤ C) :
    ∀ u : ℝ, M + 1 ≤ u → |buchstabSlope u| ≤ C / (M + 1) := by
  intro u hu
  have hdiff : |buchstab u - buchstab (u - 1)| ≤ C := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := buchstab) (f' := buchstabSlope) (s := Ici M) (C := C)
      (fun x hx => (hasDerivAt_buchstab_off_two (by
        change M ≤ x at hx
        linarith) (by
        change M ≤ x at hx
        linarith)).hasDerivWithinAt)
      (fun x hx => by simpa only [Real.norm_eq_abs] using h x hx)
      (convex_Ici M) (show u - 1 ∈ Ici M by change M ≤ u - 1; linarith)
      (show u ∈ Ici M by change M ≤ u; linarith)
    simpa only [Real.norm_eq_abs, show u - (u - 1) = 1 by ring, abs_one, mul_one] using hh
  rw [slope_formula (by linarith), abs_div, abs_of_pos (by linarith : 0 < u),
    abs_sub_comm]
  exact (div_le_div_of_nonneg_right hdiff (by linarith)).trans
    (div_le_div_of_nonneg_left hC (by linarith) hu)

theorem slope_tail_three {u : ℝ} (hu : 3 ≤ u) : |buchstabSlope u| ≤ 1 / 3 := by
  have hdiff := primeOrdered_buchstab_lipschitz
    (u := u - 1) (v := u) (by linarith) (by linarith)
  have hd : |buchstab (u - 1) - buchstab u| ≤ 1 := by
    simpa only [show u - 1 - u = -1 by ring, abs_neg, abs_one] using hdiff
  rw [slope_formula (by linarith), abs_div, abs_of_pos (by linarith : 0 < u)]
  exact (div_le_div_of_nonneg_right hd (by linarith)).trans
    (one_div_le_one_div_of_le (by norm_num) hu)

theorem slope_factorial (k : ℕ) :
    ∀ u : ℝ, (k : ℝ) + 3 ≤ u →
      |buchstabSlope u| ≤ 2 / (((k + 3).factorial : ℕ) : ℝ) := by
  induction k with
  | zero =>
    intro u hu
    have hu' : 3 ≤ u := by simpa using hu
    convert slope_tail_three hu' using 1
    norm_num [Nat.factorial_succ]
  | succ k ih =>
    intro u hu
    have hc : 0 ≤ (2 : ℝ) / ((k + 3).factorial : ℝ) := by positivity
    have hstep := slope_tail_step (M := (k : ℝ) + 3) (by
      have hk := Nat.cast_nonneg (α := ℝ) k
      linarith) hc ih u (by
        push_cast at hu
        linarith)
    have he : (2 / ((k + 3).factorial : ℝ)) / ((k : ℝ) + 3 + 1) =
        2 / ((k + 1 + 3).factorial : ℝ) := by
      have hf : (((k + 3 + 1).factorial : ℕ) : ℝ) =
          ((k : ℝ) + 3 + 1) * ((k + 3).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (k + 3)
      rw [show k + 1 + 3 = k + 3 + 1 by omega, hf, div_div]
      congr 1
      ring
    rw [he] at hstep
    exact hstep

theorem buchstab_tail_increment (k : ℕ) {x y : ℝ}
    (hx : (k : ℝ) + 3 ≤ x) (hy : (k : ℝ) + 3 ≤ y) :
    |buchstab y - buchstab x| ≤
      (2 / ((k + 3).factorial : ℝ)) * |y - x| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := buchstab) (f' := buchstabSlope) (s := Ici ((k : ℝ) + 3))
    (C := 2 / ((k + 3).factorial : ℝ))
    (fun u hu => (hasDerivAt_buchstab_off_two (by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      change (k : ℝ) + 3 ≤ u at hu
      linarith) (by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      change (k : ℝ) + 3 ≤ u at hu
      linarith)).hasDerivWithinAt)
    (fun u hu => by simpa only [Real.norm_eq_abs] using slope_factorial k u hu)
    (convex_Ici _) hx hy
  simpa only [Real.norm_eq_abs] using hh

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabTailLimit

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Real Filter LiLiuPrereqBuchstab

lemma buchstab_increment_nat (m : ℕ) (hm : 3 ≤ m) {x y : ℝ}
    (hx : (m : ℝ) ≤ x) (hy : (m : ℝ) ≤ y) :
    |buchstab y - buchstab x| ≤ (2 / (m.factorial : ℝ)) * |y - x| := by
  have he : m - 3 + 3 = m := by omega
  have hc : ((m - 3 : ℕ) : ℝ) + 3 = (m : ℝ) := by exact_mod_cast he
  simpa only [he] using buchstab_tail_increment (m - 3) (hc ▸ hx) (hc ▸ hy)

lemma factorial_tail_budget (m : ℕ) (hm : 3 ≤ m) :
    2 / (m.factorial : ℝ) + 4 / ((m + 1).factorial : ℝ) ≤
      4 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by positivity
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  apply (le_div_iff₀ hf).2
  field_simp
  nlinarith

lemma buchstab_finite_tail (n m : ℕ) (hm : 3 ≤ m) {x y : ℝ}
    (hx : (m : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (m : ℝ) + n) :
    |buchstab y - buchstab x| ≤ 4 / (m.factorial : ℝ) := by
  induction n generalizing m x y with
  | zero =>
    have he : y = x := by simp only [Nat.cast_zero, add_zero] at hy; linarith
    rw [he, sub_self, abs_zero]
    positivity
  | succ n ih =>
    by_cases hy1 : y ≤ (m : ℝ) + 1
    · have hb := buchstab_increment_nat m hm hx (hx.trans hxy)
      have hd : |y - x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
      have hp : 0 ≤ 2 / (m.factorial : ℝ) := by positivity
      calc
        _ ≤ (2 / (m.factorial : ℝ)) * |y - x| := hb
        _ ≤ (2 / (m.factorial : ℝ)) * 1 := mul_le_mul_of_nonneg_left hd hp
        _ ≤ 4 / (m.factorial : ℝ) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · have hy' : y ≤ ((m + 1 : ℕ) : ℝ) + n := by push_cast at hy ⊢; linarith
      by_cases hx1 : ((m + 1 : ℕ) : ℝ) ≤ x
      · exact (ih (m + 1) (by omega) hx1 hxy hy').trans
          (by
            have h := factorial_tail_budget m hm
            have hp : 0 ≤ 2 / (m.factorial : ℝ) := by positivity
            linarith)
      · have hx1' : x ≤ ((m + 1 : ℕ) : ℝ) := le_of_not_ge hx1
        have hb := buchstab_increment_nat m hm hx
          (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by push_cast; linarith)
        have hd : |((m + 1 : ℕ) : ℝ) - x| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1')]; push_cast; linarith
        have hfirst : |buchstab ((m + 1 : ℕ) : ℝ) - buchstab x| ≤
            2 / (m.factorial : ℝ) :=
          hb.trans (by
            have hp : 0 ≤ 2 / (m.factorial : ℝ) := by positivity
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hp)
        have hrest := ih (m + 1) (by omega) (le_refl ((m + 1 : ℕ) : ℝ))
          (show ((m + 1 : ℕ) : ℝ) ≤ y by push_cast; linarith) hy'
        calc
          _ ≤ |buchstab y - buchstab ((m + 1 : ℕ) : ℝ)| +
              |buchstab ((m + 1 : ℕ) : ℝ) - buchstab x| := abs_sub_le _ _ _
          _ ≤ 4 / ((m + 1).factorial : ℝ) + 2 / (m.factorial : ℝ) := add_le_add hrest hfirst
          _ ≤ 4 / (m.factorial : ℝ) := by linarith [factorial_tail_budget m hm]

theorem buchstab_tail_oscillation (m : ℕ) (hm : 3 ≤ m) :
    ∀ x : ℝ, (m : ℝ) ≤ x → ∀ y : ℝ, (m : ℝ) ≤ y →
      |buchstab y - buchstab x| ≤ 4 / (m.factorial : ℝ) := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm]
    exact this y hy x hx (le_of_not_ge hxy)
  obtain ⟨n, hn⟩ := exists_nat_ge (y - m)
  exact buchstab_finite_tail n m hm hx hxy (by linarith)

lemma exists_factorial_tail_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 3 ≤ m ∧ 4 / (m.factorial : ℝ) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε)
  refine ⟨n + 3, by omega, ?_⟩
  have hf : (0 : ℝ) < (n + 3).factorial := by positivity
  have hnf : ((n + 3 : ℕ) : ℝ) ≤ (n + 3).factorial :=
    by exact_mod_cast Nat.self_le_factorial (n + 3)
  have hlt : 4 / ε < ((n + 3 : ℕ) : ℝ) := by push_cast; linarith
  exact (div_lt_iff₀ hf).2 (by
    have h := (div_lt_iff₀ hε).1 (hlt.trans_le hnf)
    nlinarith)

theorem buchstab_cauchy_atTop : Cauchy (Filter.map buchstab (atTop : Filter ℝ)) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨m, hm, hsmall⟩ := exists_factorial_tail_threshold hε
  refine ⟨(m : ℝ), ?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  exact (buchstab_tail_oscillation m hm y hy x hx).trans_lt hsmall

theorem exists_buchstab_tail_limit : ∃ L : ℝ, Tendsto buchstab atTop (nhds L) :=
  cauchy_map_iff_exists_tendsto.mp buchstab_cauchy_atTop

noncomputable def buchstabTailLimit : ℝ := exists_buchstab_tail_limit.choose

theorem tendsto_buchstab_tail_limit : Tendsto buchstab atTop (nhds buchstabTailLimit) :=
  exists_buchstab_tail_limit.choose_spec

theorem buchstab_tail_limit_error (m : ℕ) (hm : 3 ≤ m) :
    ∀ u : ℝ, (m : ℝ) ≤ u → |buchstab u - buchstabTailLimit| ≤ 4 / (m.factorial : ℝ) := by
  intro u hu
  apply le_of_tendsto ((tendsto_const_nhds.sub tendsto_buchstab_tail_limit).abs)
  filter_upwards [eventually_ge_atTop (m : ℝ)] with y hy
  exact buchstab_tail_oscillation m hm y hy u hu

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabLaplace

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter MeasureTheory Real LiLiuPrereqBuchstab

open scoped Topology

noncomputable def buchstabLaplace (z : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi 1, buchstab u * exp (-z * u)

theorem buchstab_integral_identity {u : ℝ} (hu : 2 ≤ u) :
    u * buchstab u = 1 + ∫ v : ℝ in 1..u - 1, buchstab v := by
  rw [mul_buchstab_eq_integral hu, intervalIntegral.integral_comp_sub_right]
  norm_num

theorem buchstab_history_identity {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) :
    u * buchstab u = 1 := by
  rw [buchstab_eq_one_div hu hu']
  field_simp

theorem buchstabLaplace_integrable {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => buchstab u * exp (-z * u)) (Ioi 1) := by
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 1).mono'
    ((continuous_buchstab.mul (continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change ‖buchstab u * exp (-z * u)‖ ≤ exp (-z * u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (buchstab_nonneg hu.le) (exp_pos _).le)]
  exact mul_le_of_le_one_left (exp_pos _).le (buchstab_le_one hu.le)

theorem buchstabLaplace_nonneg (z : ℝ) : 0 ≤ buchstabLaplace z := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (buchstab_nonneg hu.le) (exp_pos _).le

theorem buchstabLaplace_le {z : ℝ} (hz : 0 < z) :
    buchstabLaplace z ≤ exp (-z) / z := by
  have h := integral_mono_ae (buchstabLaplace_integrable hz)
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 1) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_le_of_le_one_left (exp_pos _).le (buchstab_le_one hu.le))
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hz)] at h
  simpa [buchstabLaplace] using h

theorem buchstabLaplace_moment_integrable {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => u * buchstab u * exp (-z * u)) (Ioi 1) := by
  have hbase : IntegrableOn (fun u : ℝ => u * exp (-z * u)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (by norm_num) zero_lt_one hz)
  apply (hbase.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).mono'
    ((continuous_id.mul continuous_buchstab).mul
      (continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change (1 : ℝ) < u at hu
  have hu0 : 0 ≤ u := zero_le_one.trans hu.le
  change ‖u * buchstab u * exp (-z * u)‖ ≤ u * exp (-z * u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg hu0 (buchstab_nonneg hu.le)) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hu0 (buchstab_le_one hu.le)) (exp_pos _).le

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabEuler

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter MeasureTheory Real Asymptotics

open scoped Topology

noncomputable def buchstabE1 (z : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi z, exp (-t) / t

theorem euler_log_moment_integrable :
    IntegrableOn (fun t : ℝ => log t * exp (-t)) (Ioi 0) := by
  have h := (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ)
    (f := fun t : ℝ => (exp (-t) : ℂ)) (a := 2) (b := 0) (s := 1)
    (by
      apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp (continuous_exp.comp continuous_neg)).continuousOn)
    (by
      rw [← isBigO_norm_left]
      simp_rw [Complex.norm_real, isBigO_norm_left]
      simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-2)).isBigO)
    (by norm_num)
    (by
      simp_rw [neg_zero, rpow_zero]
      refine isBigO_const_of_tendsto (?_ : Tendsto _ _ (𝓝 (1 : ℂ))) one_ne_zero
      have hc : Tendsto (fun t : ℝ => ((exp (-t) : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 ((exp (-0) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_exp.comp continuous_neg)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [neg_zero, exp_zero, Complex.ofReal_one] using hc)
    (by norm_num)).1
  have hc : IntegrableOn (fun t : ℝ => ((log t * exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
    simpa [MellinConvergent, smul_eq_mul, Complex.ofReal_mul] using h
  exact hc.re

theorem buchstabE1_integrable {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => exp (-t) / t) (Ioi z) := by
  have he : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi z) := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) z
  apply (he.div_const z).mono'
    (((continuousOn_exp.comp continuousOn_neg (fun _ _ => mem_univ _)).div
      continuousOn_id (fun t ht => ne_of_gt (hz.trans ht))).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖exp (-t) / t‖ ≤ exp (-t) / z
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) (hz.trans ht))]
  exact div_le_div_of_nonneg_left (exp_pos _).le hz ht.le

theorem euler_log_exp_boundary :
    Tendsto (fun t : ℝ => log t * exp (-t)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => t * exp (-t))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (log_nonneg ht) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith))
      (exp_pos _).le
  · simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

theorem buchstabE1_log_identity {z : ℝ} (hz : 0 < z) :
    buchstabE1 z + log z = (1 - exp (-z)) * log z +
      ∫ t : ℝ in Ioi z, log t * exp (-t) := by
  have hm := euler_log_moment_integrable.mono_set (Ioi_subset_Ioi hz.le)
  have hd : ∀ t ∈ Ioi z, HasDerivAt (fun t : ℝ => log t * exp (-t))
      (exp (-t) / t - log t * exp (-t)) t := by
    intro t ht
    convert! (hasDerivAt_log (ne_of_gt (hz.trans ht))).mul
      ((hasDerivAt_id t).neg.exp) using 1
    dsimp
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ => log t * exp (-t)) (Ici z) z :=
    ((continuousAt_log (ne_of_gt hz)).mul
      (continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd
    ((buchstabE1_integrable hz).sub hm) euler_log_exp_boundary
  rw [integral_sub (buchstabE1_integrable hz) hm] at hi
  change buchstabE1 z - (∫ t : ℝ in Ioi z, log t * exp (-t)) = _ at hi
  linarith

theorem euler_log_moment_tail_zero :
    Tendsto (fun z : ℝ => ∫ t : ℝ in Ioi z, log t * exp (-t))
      (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  have h := euler_log_moment_integrable.continuousOn_Ici_primitive_Ioi 0 (by simp)
  change Tendsto _ _ (𝓝 (∫ t : ℝ in Ioi 0, log t * exp (-t))) at h
  rw [euler_log_moment] at h
  exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem euler_small_boundary :
    Tendsto (fun z : ℝ => (1 - exp (-z)) * log z) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun z : ℝ => 1 - exp (-z)) 1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1)
  have hs : Tendsto (fun z : ℝ => (1 - exp (-z)) / z) (𝓝[>] 0) (𝓝 1) := by
    have h := hd.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi 0 ⊆ {0}ᶜ by intro z hz; simpa using ne_of_gt hz))
    simpa only [zero_add, neg_zero, exp_zero, sub_self, sub_zero,
      smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hl : Tendsto (fun z : ℝ => z * log z) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h := hs.mul hl
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  field_simp

theorem buchstabE1_add_log_tendsto :
    Tendsto (fun z : ℝ => buchstabE1 z + log z) (𝓝[>] 0)
      (𝓝 (-eulerMascheroniConstant)) := by
  have h := euler_small_boundary.add euler_log_moment_tail_zero
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (buchstabE1_log_identity hz).symm

theorem buchstabE1_scaled_exp_tendsto :
    Tendsto (fun z : ℝ => z * exp (buchstabE1 z)) (𝓝[>] 0)
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto (-eulerMascheroniConstant)).comp buchstabE1_add_log_tendsto
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change exp (buchstabE1 z + log z) = z * exp (buchstabE1 z)
  rw [exp_add, exp_log hz, mul_comm]

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabLaplaceDerivative

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter MeasureTheory Real LiLiuPrereqBuchstab

open scoped Topology

theorem buchstabLaplace_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt buchstabLaplace
      (-(∫ u : ℝ in Ioi 1, u * buchstab u * exp (-z * u))) z := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (E := ℝ)
    (μ := volume.restrict (Ioi (1 : ℝ)))
    (F := fun z u : ℝ => buchstab u * exp (-z * u))
    (F' := fun z u : ℝ => -(u * buchstab u * exp (-z * u)))
    (bound := fun u : ℝ => u * buchstab u * exp (-(z / 2) * u))
    (s := Ioi (z / 2))
    (Ioi_mem_nhds (by linarith : z / 2 < z))
    (Eventually.of_forall fun w =>
      (continuous_buchstab.mul (continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (buchstabLaplace_integrable hz)
    (((continuous_id.mul continuous_buchstab).mul (continuous_exp.comp
      (continuous_const.mul continuous_id))).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro w hw
      change 1 < u at hu
      change z / 2 < w at hw
      have hu0 : 0 ≤ u := by linarith [hu]
      have hb := buchstab_nonneg hu.le
      change ‖-(u * buchstab u * exp (-w * u))‖ ≤ _
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hu0 hb)
      apply exp_le_exp.mpr
      nlinarith [hw])
    (buchstabLaplace_moment_integrable (half_pos hz))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _hu
      intro w _hw
      convert! ((((hasDerivAt_id w).neg).mul_const u).exp.const_mul (buchstab u)) using 1
      dsimp
      ring)
  convert! h.2 using 1
  simp only [integral_neg]

theorem buchstabLaplace_tendsto_atTop : Tendsto buchstabLaplace atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun z : ℝ => z⁻¹)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (buchstabLaplace_nonneg z)]
    apply (buchstabLaplace_le hz).trans
    rw [← one_div]
    exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)) hz.le
  · exact tendsto_inv_atTop_zero

theorem buchstabE1_tendsto_atTop : Tendsto buchstabE1 atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

theorem buchstabE1_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt buchstabE1 (-(exp (-z) / z)) z := by
  let f : ℝ → ℝ := fun t => exp (-t) / t
  have hcont : ContinuousAt f z :=
    ((continuous_exp.comp continuous_neg).continuousAt).div continuousAt_id (ne_of_gt hz)
  have hi : IntervalIntegrable f volume z z := IntervalIntegrable.refl
  have hd := (intervalIntegral.integral_hasDerivAt_right hi
    (((measurable_exp.comp measurable_neg).div measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter) hcont).const_sub (buchstabE1 z)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with w hw
  have he := intervalIntegral.integral_Ioi_sub_Ioi'
    (buchstabE1_integrable hz) (buchstabE1_integrable hw)
  change buchstabE1 w = buchstabE1 z - ∫ t : ℝ in z..w, f t
  change buchstabE1 z - buchstabE1 w = ∫ t : ℝ in z..w, f t at he
  linarith

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabAbel

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter MeasureTheory Real LiLiuPrereqBuchstab

open scoped Topology

theorem buchstabLaplace_scaled {z : ℝ} (hz : 0 < z) :
    z * buchstabLaplace z =
      ∫ v : ℝ in Ioi z, buchstab (v / z) * exp (-v) := by
  have h := integral_comp_mul_left_Ioi'
    (fun v : ℝ => buchstab (v / z) * exp (-v)) 1 hz
  simpa only [smul_eq_mul, mul_one, mul_div_cancel_left₀ _ hz.ne',
    neg_mul, buchstabLaplace] using h

noncomputable def buchstabAbelKernel (z v : ℝ) : ℝ :=
  (Ioi z).indicator (fun v : ℝ => buchstab (v / z) * exp (-v)) v

theorem buchstabAbelKernel_measurable (z : ℝ) :
    AEStronglyMeasurable (buchstabAbelKernel z) (volume.restrict (Ioi 0)) := by
  exact ((continuous_buchstab.comp (continuous_id.div_const z)).mul
    (continuous_exp.comp continuous_neg)).aestronglyMeasurable.indicator measurableSet_Ioi

theorem buchstabAbelKernel_bound {z : ℝ} (hz : 0 < z) (v : ℝ) :
    ‖buchstabAbelKernel z v‖ ≤ exp (-v) := by
  by_cases hv : v ∈ Ioi z
  · have hu : 1 ≤ v / z := (le_div_iff₀ hz).2 (by simpa using hv.le)
    rw [buchstabAbelKernel, indicator_of_mem hv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (buchstab_nonneg hu) (exp_pos _).le)]
    exact mul_le_of_le_one_left (exp_pos _).le (buchstab_le_one hu)
  · rw [buchstabAbelKernel, indicator_of_notMem hv, norm_zero]
    exact (exp_pos _).le

theorem buchstabLaplace_scaled_fixed {z : ℝ} (hz : 0 < z) :
    z * buchstabLaplace z = ∫ v : ℝ in Ioi 0, buchstabAbelKernel z v := by
  simp only [buchstabAbelKernel]
  rw [buchstabLaplace_scaled hz,
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_left.mpr (Ioi_subset_Ioi hz.le)]

theorem buchstabAbelKernel_tendsto {v : ℝ} (hv : 0 < v) :
    Tendsto (fun z : ℝ => buchstabAbelKernel z v) (𝓝[>] 0)
      (𝓝 (buchstabTailLimit * exp (-v))) := by
  have hdiv : Tendsto (fun z : ℝ => v / z) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hv
  have h := (tendsto_buchstab_tail_limit.comp hdiv).mul_const (exp (-v))
  apply h.congr'
  filter_upwards [(eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds] with z hz
  exact (indicator_of_mem (show v ∈ Ioi z from hz)
    (fun w : ℝ => buchstab (w / z) * exp (-w))).symm

theorem tendsto_mul_buchstabLaplace_zero :
    Tendsto (fun z : ℝ => z * buchstabLaplace z) (𝓝[>] 0) (𝓝 buchstabTailLimit) := by
  have hi : IntegrableOn (fun v : ℝ => exp (-v)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ)) (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := buchstabAbelKernel) (f := fun v => buchstabTailLimit * exp (-v))
    (fun v : ℝ => exp (-v))
    (Eventually.of_forall buchstabAbelKernel_measurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact Eventually.of_forall (buchstabAbelKernel_bound hz)) hi
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact buchstabAbelKernel_tendsto hv)
  have he : (∫ v : ℝ in Ioi 0, buchstabTailLimit * exp (-v)) = buchstabTailLimit := by
    rw [integral_const_mul]
    have hexp := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)
    simpa using congrArg (buchstabTailLimit * ·) hexp
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (buchstabLaplace_scaled_fixed hz).symm

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourSeventhsLog

namespace Wu2008DoubleSieve.SecondFunctionalFourSevenths

open Set Real MeasureTheory LiLiuPrereqBuchstab SecondFunctionalJointTail

theorem reciprocal_chord {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : x ∈ Icc a b) : 1 / x ≤ (a + b - x) / (a * b) := by
  have hb : 0 < b := ha.trans_le hab
  have hxp : 0 < x := ha.trans_le hx.1
  apply (div_le_iff₀ hxp).2
  rw [div_mul_eq_mul_div]
  have hprod : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.mpr hx.1)
    (sub_nonneg.mpr hx.2)
  apply (le_div_iff₀ (mul_pos ha hb)).2
  nlinarith

theorem log_chord_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (b / a) ≤ (b - a) * (1 / a + 1 / b) / 2 := by
  have hb : 0 < b := ha.trans_le hab
  have hi : IntervalIntegrable (fun x : ℝ => 1 / x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ne_of_gt (ha.trans_le hx.1)
  have hc : IntervalIntegrable (fun x : ℝ => (a + b - x) / (a * b)) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => (a + b - x) / (a * b))).intervalIntegrable a b
  have h := intervalIntegral.integral_mono_on hab hi hc
    (fun x hx => reciprocal_chord ha hab hx)
  rw [integral_one_div_of_pos ha hb] at h
  have he : (∫ x : ℝ in a..b, (a + b - x) / (a * b)) =
      (b - a) * (1 / a + 1 / b) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (f := fun _ : ℝ => a + b) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable a b),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    field_simp
    ring
  exact he ▸ h

theorem log_seven_fourths_le : log (7 / 4 : ℝ) ≤ 699 / 1232 := by
  have h1 := log_chord_bound (a := (1 : ℝ)) (b := 11 / 8) (by norm_num) (by norm_num)
  have h2 := log_chord_bound (a := (11 / 8 : ℝ)) (b := 7 / 4) (by norm_num) (by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at h2
  norm_num at h1 h2
  linarith

theorem log_tangent_four_sevenths {y : ℝ} (hy : 0 < y) :
    log y ≤ (4 / 7 : ℝ) * y - 3 / 7 := by
  have h := log_le_sub_one_of_pos (div_pos hy (by norm_num : (0 : ℝ) < 7 / 4))
  rw [log_div (ne_of_gt hy) (by norm_num)] at h
  have hs := log_seven_fourths_le
  linarith

end Wu2008DoubleSieve.SecondFunctionalFourSevenths

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourSeventhsBuchstab

namespace Wu2008DoubleSieve.SecondFunctionalFourSevenths

open Set Real MeasureTheory LiLiuPrereqBuchstab SecondFunctionalJointTail

theorem buchstab_log_segment {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) :
    buchstab u = (1 + log (u - 1)) / u := by
  have h := buchstab_integral_identity hu
  have he : (∫ v : ℝ in 1..u - 1, buchstab v) = log (u - 1) := by
    calc
      _ = ∫ v : ℝ in 1..u - 1, 1 / v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le (by linarith : 1 ≤ u - 1)] at hv
        exact buchstab_eq_one_div hv.1 (by linarith [hv.2])
      _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by linarith)]; simp
  rw [he] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  linarith

theorem buchstab_seed {u : ℝ} (hu : (7 / 4 : ℝ) ≤ u) (hu' : u ≤ 3) :
    buchstab u ≤ 4 / 7 := by
  by_cases h2 : u ≤ 2
  · rw [buchstab_eq_one_div (by linarith) h2]
    apply (div_le_iff₀ (by linarith : 0 < u)).2
    linarith
  · rw [buchstab_log_segment (le_of_not_ge h2) hu']
    apply (div_le_iff₀ (by linarith : 0 < u)).2
    have h := log_tangent_four_sevenths (y := u - 1) (by linarith)
    linarith

theorem buchstab_increment {u v : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * buchstab u = v * buchstab v + ∫ t : ℝ in v - 1..u - 1, buchstab t := by
  have h1 := buchstab_integral_identity hv
  have h2 := buchstab_integral_identity (hv.trans hvu)
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_buchstab.intervalIntegrable 1 (v - 1))
    (continuous_buchstab.intervalIntegrable (v - 1) (u - 1))
  linarith

theorem buchstab_step {v : ℝ} (hv : 3 ≤ v)
    (hh : ∀ t : ℝ, (7 / 4 : ℝ) ≤ t → t ≤ v → buchstab t ≤ 4 / 7)
    {u : ℝ} (hvu : v ≤ u) (hu : u ≤ v + 1) : buchstab u ≤ 4 / 7 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) (show v - 1 ≤ u - 1 by linarith)
    (continuous_buchstab.intervalIntegrable (v - 1) (u - 1))
    (intervalIntegrable_const (c := (4 / 7 : ℝ)))
    (fun t ht => hh t (by linarith [ht.1]) (by linarith [ht.2]))
  rw [intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have he := buchstab_increment (by linarith : 2 ≤ v) hvu
  have hb := hh v (by linarith) le_rfl
  have hvb := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ v)
  have hub : u * buchstab u ≤ u * (4 / 7) := by linarith
  exact (mul_le_mul_iff_right₀ (by linarith : 0 < u)).mp hub

theorem buchstab_prefix (n : ℕ) :
    ∀ u : ℝ, (7 / 4 : ℝ) ≤ u → u ≤ (n : ℝ) + 3 → buchstab u ≤ 4 / 7 := by
  induction n with
  | zero => simpa using fun u hu hu' => buchstab_seed (u := u) hu hu'
  | succ n ih =>
    intro u hu hu'
    by_cases hn : u ≤ (n : ℝ) + 3
    · exact ih u hu hn
    · apply buchstab_step (v := (n : ℝ) + 3)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) ih (le_of_not_ge hn)
      push_cast at hu'
      linarith

theorem buchstab_le_four_sevenths {u : ℝ} (hu : (7 / 4 : ℝ) ≤ u) :
    buchstab u ≤ 4 / 7 := by
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact buchstab_prefix n u hu (by linarith)

end Wu2008DoubleSieve.SecondFunctionalFourSevenths

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabLaplaceMoment

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter MeasureTheory Real LiLiuPrereqBuchstab

open scoped Topology

theorem buchstabLaplace_delay_integrable {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => buchstab (u - 1) * exp (-z * u)) (Ioi 2) := by
  have hp : (fun u : ℝ => u + (-1)) ⁻¹' Ioi 1 = Ioi 2 := by
    ext u
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h := ((measurePreserving_add_right volume (-1 : ℝ)).integrableOn_comp_preimage
    (Homeomorph.addRight (-1 : ℝ)).measurableEmbedding).mpr (buchstabLaplace_integrable hz)
  rw [hp] at h
  have hc : IntegrableOn
      (fun u : ℝ => exp (-z) * (buchstab (u + (-1)) * exp (-z * (u + (-1)))))
      (Ioi 2) := h.const_mul (exp (-z))
  apply hc.congr_fun _ measurableSet_Ioi
  intro u _hu
  dsimp [Function.comp]
  rw [← mul_assoc, mul_comm (exp (-z)), mul_assoc, ← exp_add]
  congr 2
  ring

theorem buchstabLaplace_delay_integral (z : ℝ) :
    (∫ u : ℝ in Ioi 2, buchstab (u - 1) * exp (-z * u)) =
      exp (-z) * buchstabLaplace z := by
  have hp : (fun u : ℝ => u + (-1)) ⁻¹' Ioi 1 = Ioi 2 := by
    ext u
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h := (measurePreserving_add_right volume (-1 : ℝ)).setIntegral_preimage_emb
    (Homeomorph.addRight (-1 : ℝ)).measurableEmbedding
    (fun v : ℝ => buchstab v * exp (-z * v)) (Ioi 1)
  rw [hp] at h
  rw [buchstabLaplace, ← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _hu
  dsimp
  rw [← mul_assoc (exp (-z)), mul_comm (exp (-z)), mul_assoc, ← exp_add]
  congr 2
  ring

theorem buchstabLaplace_moment_boundary {z : ℝ} (hz : 0 < z) :
    Tendsto (fun u : ℝ => u * buchstab u * exp (-z * u)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun u : ℝ => u * exp (-z * u))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 ≤ u := le_trans (by norm_num) hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg hu0 (buchstab_nonneg hu)) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hu0 (buchstab_le_one hu)) (exp_pos _).le
  · simpa only [rpow_one, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z hz

theorem buchstabLaplace_moment_tail {z : ℝ} (hz : 0 < z) :
    exp (-z) * buchstabLaplace z -
      z * (∫ u : ℝ in Ioi 2, u * buchstab u * exp (-z * u)) = -exp (-z * 2) := by
  have hm := (buchstabLaplace_moment_integrable hz).mono_set
    (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))
  have hd : ∀ u ∈ Ioi (2 : ℝ), HasDerivAt
      (fun u : ℝ => u * buchstab u * exp (-z * u))
      (buchstab (u - 1) * exp (-z * u) - z * (u * buchstab u * exp (-z * u))) u := by
    intro u hu
    convert! (hasDerivAt_mul_buchstab hu).mul
      (((hasDerivAt_id u).const_mul (-z)).exp) using 1
    dsimp
    ring
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto
    (((continuous_id.mul continuous_buchstab).mul
      (continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.continuousWithinAt)
    hd ((buchstabLaplace_delay_integrable hz).sub (hm.const_mul z))
    (buchstabLaplace_moment_boundary hz)
  rw [integral_sub (buchstabLaplace_delay_integrable hz) (hm.const_mul z),
    integral_const_mul, buchstabLaplace_delay_integral] at hi
  change _ = 0 - (2 * buchstab 2 * exp (-z * 2)) at hi
  rw [buchstab_history_identity (by norm_num : (1 : ℝ) ≤ 2) le_rfl] at hi
  simpa using hi

theorem buchstabLaplace_moment_history (z : ℝ) :
    z * (∫ u : ℝ in (1 : ℝ)..2, u * buchstab u * exp (-z * u)) =
      exp (-z) - exp (-z * 2) := by
  have he : (∫ u : ℝ in (1 : ℝ)..2, u * buchstab u * exp (-z * u)) =
      ∫ u : ℝ in (1 : ℝ)..2, exp (-z * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
    dsimp
    rw [buchstab_history_identity hu.1 hu.2, one_mul]
  rw [he, ← intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun u : ℝ => -exp (-z * u)) (z * exp (-z * u)) u := by
    intro u _hu
    convert! (((hasDerivAt_id u).const_mul (-z)).exp).neg using 1
    dsimp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 1 2)
  simpa only [mul_one, neg_sub_neg] using hi

theorem buchstabLaplace_moment_identity {z : ℝ} (hz : 0 < z) :
    z * (∫ u : ℝ in Ioi 1, u * buchstab u * exp (-z * u)) =
      exp (-z) * (1 + buchstabLaplace z) := by
  have hm := buchstabLaplace_moment_integrable hz
  have hs := intervalIntegral.integral_interval_add_Ioi hm
    (hm.mono_set (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2)))
  have ht := buchstabLaplace_moment_tail hz
  have hh := buchstabLaplace_moment_history z
  rw [← hs]
  nlinarith [ht, hh]

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalBuchstabLaplaceODE

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter MeasureTheory Real

open scoped Topology

theorem buchstabLaplace_hasDerivAt_closed {z : ℝ} (hz : 0 < z) :
    HasDerivAt buchstabLaplace (-(exp (-z) * (1 + buchstabLaplace z) / z)) z := by
  have hm := buchstabLaplace_moment_identity hz
  convert! buchstabLaplace_hasDerivAt hz using 1
  apply congrArg Neg.neg
  exact ((eq_div_iff (ne_of_gt hz)).mpr (by simpa only [mul_comm] using hm)).symm

theorem buchstabLaplace_log_sub_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z : ℝ => log (1 + buchstabLaplace z) - buchstabE1 z) 0 z := by
  have hp : 0 < 1 + buchstabLaplace z := by linarith [buchstabLaplace_nonneg z]
  have hd := (((buchstabLaplace_hasDerivAt_closed hz).const_add 1).log
    (ne_of_gt hp)).sub (buchstabE1_hasDerivAt hz)
  convert! hd using 1
  field_simp
  ring

theorem buchstabLaplace_log_eq_E1 {z : ℝ} (hz : 0 < z) :
    log (1 + buchstabLaplace z) = buchstabE1 z := by
  let g : ℝ → ℝ := fun z => log (1 + buchstabLaplace z) - buchstabE1 z
  have hc : ∀ w : ℝ, 0 < w → g w = g z := by
    intro w hw
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun x hx => (buchstabLaplace_log_sub_hasDerivAt hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (buchstabLaplace_log_sub_hasDerivAt hx).deriv) hw hz
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hone : Tendsto (fun z => 1 + buchstabLaplace z) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
          buchstabLaplace_tendsto_atTop)
    have hlog := ((continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto).comp hone
    have hh := hlog.sub buchstabE1_tendsto_atTop
    simpa only [g, Function.comp_def, log_one, sub_zero] using hh
  have he : g =ᶠ[atTop] fun _ => g z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    exact hc w hw
  have hzero : g z = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' he)
  exact sub_eq_zero.mp hzero

theorem buchstabLaplace_one_add_eq_exp_E1 {z : ℝ} (hz : 0 < z) :
    1 + buchstabLaplace z = exp (buchstabE1 z) := by
  rw [← buchstabLaplace_log_eq_E1 hz, exp_log]
  linarith [buchstabLaplace_nonneg z]

theorem buchstabLaplace_scaled_tendsto :
    Tendsto (fun z : ℝ => z * buchstabLaplace z) (𝓝[>] 0)
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := buchstabE1_scaled_exp_tendsto.sub hz
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← buchstabLaplace_one_add_eq_exp_E1 hz]
  ring

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmallDelta

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

theorem betaResidueMass_abs_le (N : Finset ℕ) (β : ℕ → ℝ) (q δ b : ℕ) :
    |betaResidueMass N β q δ b| ≤
      betaResidueMass N (fun n => |β n|) q δ b := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro n _
  split_ifs <;> simp

theorem sum_abs_betaResidueMass_centered_le
    (N : Finset ℕ) (β : ℕ → ℝ) {q δ : ℕ}
    (hδ : 0 < δ) (hdq : δ ∣ q) :
    (∑ b ∈ betaReducedResidues δ,
      |betaResidueMass N β q δ b - coprimeMass N β q / (δ.totient : ℝ)|) ≤
        2 * ∑ n ∈ N, |β n| := by
  have hφ : (δ.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  calc
    _ ≤ ∑ b ∈ betaReducedResidues δ,
        (betaResidueMass N (fun n => |β n|) q δ b +
          |coprimeMass N β q| / (δ.totient : ℝ)) := by
      apply sum_le_sum
      intro b _
      exact (abs_sub _ _).trans (add_le_add (betaResidueMass_abs_le N β q δ b)
        (by rw [abs_div, Nat.abs_cast]))
    _ = coprimeMass N (fun n => |β n|) q + |coprimeMass N β q| := by
      rw [sum_add_distrib, sum_betaResidueMass N _ hδ hdq]
      simp only [sum_const, nsmul_eq_mul, betaReducedResidues_card]
      rw [mul_div_cancel₀ _ hφ]
    _ ≤ _ := by
      have := coprimeMass_of_abs_le_sum_abs N β q
      have := coprimeMass_abs_le_sum_abs N β q
      linarith

theorem betaCovariance_abs_le_coprimeAP_lone
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q)
    {E : ℝ} (hE : 0 ≤ E)
    (hAP : ∀ b ∈ betaReducedResidues (q.gcd r),
      |betaCoprimeAPDiscrepancy N β (q.gcd r) (q / q.gcd r) b| ≤ E) :
    |betaCovariance N β q r| ≤ 2 * E * ∑ n ∈ N, |β n| := by
  unfold betaCovariance
  calc
    _ ≤ ∑ b ∈ betaReducedResidues (q.gcd r),
        E * |betaResidueMass N β r (q.gcd r) b -
          coprimeMass N β r / ((q.gcd r).totient : ℝ)| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b hb
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [betaResidueMass_centered_eq_coprimeAPDiscrepancy N β
        (Nat.gcd_dvd_left q r) (mem_filter.mp hb).2]
      exact hAP b hb
    _ ≤ E * (2 * ∑ n ∈ N, |β n|) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_abs_betaResidueMass_centered_le N β
          (Nat.gcd_pos_of_pos_left r hq) (Nat.gcd_dvd_right q r)) hE
    _ = _ := by ring

theorem fouvryTau_div_le_succ (κ : ℕ) {q δ : ℕ} (hq : q ≠ 0) (hdq : δ ∣ q) :
    fouvryTau κ (q / δ) ≤ fouvryTau (κ + 1) q := by
  rw [fouvryTau_succ]
  exact single_le_sum (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdq, hq⟩)

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmallDeltaPayment

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset Filter

open scoped Topology

noncomputable section

def BetaCoprimeSWFamily {ι : Type*} (κ : ℕ) (T : ι → ℝ)
    (N : ι → Finset ℕ) (β : ι → ℕ → ℝ) : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ i : ι, ∀ d h : ℕ, 0 < d → 0 < h → ∀ b : ℕ, b.Coprime d →
      |betaCoprimeAPDiscrepancy (N i) (β i) d h b| ≤
        C * T i * (fouvryTau κ h : ℝ) / Real.log (2 * T i) ^ B

theorem BetaCoprimeSWFamily.double_scale
    {ι : Type*} {κ : ℕ} {T : ι → ℝ}
    {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ i, 1 ≤ T i) :
    BetaCoprimeSWFamily κ (fun i => 2 * T i) N β := by
  intro B
  obtain ⟨C, hC, hAP⟩ := hSW B
  refine ⟨C * 2 ^ B, by positivity, ?_⟩
  intro i d h hd hh b hb
  have ht : 0 < T i := lt_of_lt_of_le zero_lt_one (hT i)
  have hl : 0 < Real.log (2 * T i) := Real.log_pos (by linarith [hT i])
  have hl' : 0 < Real.log (2 * (2 * T i)) := Real.log_pos (by linarith [hT i])
  have hlog : Real.log (2 * (2 * T i)) ≤ 2 * Real.log (2 * T i) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 2 * T i ≠ 0)]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 2 * T i by linarith [hT i])
    linarith
  have hp := pow_le_pow_left₀ hl'.le hlog B
  rw [mul_pow] at hp
  apply (hAP i d h hd hh b hb).trans
  apply (div_le_div_iff₀ (pow_pos hl B) (pow_pos hl' B)).mpr
  calc
    _ ≤ (C * T i * (fouvryTau κ h : ℝ)) * (2 ^ B * Real.log (2 * T i) ^ B) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by
      have hn : 0 ≤ C * T i * (fouvryTau κ h : ℝ) *
          (2 ^ B * Real.log (2 * T i) ^ B) := by positivity
      nlinarith

theorem smallDelta_log_budget (p s d A : ℕ)
    {x T L D ε : ℝ} (hx : 1 ≤ Real.log x) (hx0 : 0 < x)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hTx : T ≤ x) (hLx : L ≤ x)
    (hε : 0 < ε) (hεT : x ^ ε ≤ T) (hD : 0 ≤ D)
    (hDx : D ≤ Real.log x ^ d) :
    (1 + Real.log T) ^ p * D * (1 + Real.log L) ^ s /
        Real.log (2 * T) ^ (A + (p + s + d)) ≤
      (2 : ℝ) ^ (p + s) / ε ^ (A + (p + s + d)) / Real.log x ^ A := by
  have hlogx : 0 < Real.log x := by linarith
  have hlogT := Real.log_nonneg hT
  have hlogL := Real.log_nonneg hL
  have hHT : 1 + Real.log T ≤ 2 * Real.log x := by
    have := Real.log_le_log (by linarith : 0 < T) hTx
    linarith
  have hHL : 1 + Real.log L ≤ 2 * Real.log x := by
    have := Real.log_le_log (by linarith : 0 < L) hLx
    linarith
  have hden : ε * Real.log x ≤ Real.log (2 * T) := by
    have h₁ := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hεT
    rw [Real.log_rpow hx0] at h₁
    have h₂ := Real.log_le_log (by linarith : 0 < T) (show T ≤ 2 * T by linarith)
    linarith
  have hden0 : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
  calc
    _ ≤ (2 * Real.log x) ^ p * Real.log x ^ d * (2 * Real.log x) ^ s /
        (ε * Real.log x) ^ (A + (p + s + d)) := by
      apply div_le_div₀
      · positivity
      · gcongr
      · positivity
      · exact pow_le_pow_left₀ (by positivity) hden _
    _ = _ := by
      simp only [mul_pow, pow_add]
      field_simp

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighDeltaWeights

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

theorem sum_gcd_div_le_tau_log {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) {q : ℕ} (hq : 0 < q) :
    (∑ r ∈ Q, (q.gcd r : ℝ) / r) ≤
      (fouvryTau 2 q : ℝ) * (1 + Real.log L) := by
  exact MathlibNt.AnalyticNumberTheory.LargeSieve.LcmWeightBounds.sum_gcd_div_le_tau_log hL Q hQ hq

theorem sum_one_div_lcm_le_tau_log {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) {q : ℕ} (hq : 0 < q) :
    (∑ r ∈ Q, (1 : ℝ) / (q.lcm r : ℝ)) ≤
      (fouvryTau 2 q : ℝ) / q * (1 + Real.log L) := by
  exact MathlibNt.AnalyticNumberTheory.LargeSieve.LcmWeightBounds.sum_one_div_lcm_le_tau_log hL Q hQ hq

theorem sum_abs_lcm_weight_le_log (j : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) (c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) :
    (∑ q ∈ Q, ∑ r ∈ Q, |c q * c r / (q.lcm r : ℝ)|) ≤
      (1 + Real.log L) ^ (2 * j ^ 2 + 1) := by
  exact MathlibNt.AnalyticNumberTheory.LargeSieve.LcmWeightBounds.sum_abs_lcm_weight_le_log j hL Q hQ c hc

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryZeroModeBound

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

theorem one_le_fouvryTau_succ (κ : ℕ) {q : ℕ} (hq : q ≠ 0) :
    1 ≤ fouvryTau (κ + 1) q := by
  rw [fouvryTau_succ]
  simpa only [fouvryTau_one] using
    (single_le_sum (f := fun d => fouvryTau κ d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨one_dvd q, hq⟩))

theorem sum_abs_lcm_weight_mul_quotient_tau_le_log
    (j κ : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) (c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) :
    (∑ q ∈ Q, ∑ r ∈ Q,
      |c q * c r / (q.lcm r : ℝ)| *
        (fouvryTau κ (q / q.gcd r) : ℝ)) ≤
      (1 + Real.log L) ^ (2 * (j * (κ + 1)) ^ 2 + 1) := by
  let w : ℕ → ℝ := fun q => |c q| * (fouvryTau (κ + 1) q : ℝ)
  have hw (q : ℕ) : 0 ≤ w q := by dsimp [w]; positivity
  have hcw : ∀ q ∈ Q, |c q| ≤ w q := by
    intro q hq
    exact le_mul_of_one_le_right (abs_nonneg _) (by
      exact_mod_cast one_le_fouvryTau_succ κ (mem_Ioc.mp (hQ hq)).1.ne')
  calc
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q, |w q * w r / (q.lcm r : ℝ)| := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro r hr
      rw [abs_div, abs_mul, Nat.abs_cast,
        abs_of_nonneg (by positivity : 0 ≤ w q * w r / (q.lcm r : ℝ))]
      calc
        _ = (|c q| * (fouvryTau κ (q / q.gcd r) : ℝ)) *
            |c r| / (q.lcm r : ℝ) := by ring
        _ ≤ w q * w r / (q.lcm r : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul _ (hcw r hr) (abs_nonneg _) (hw q)
          exact mul_le_mul_of_nonneg_left (by
            exact_mod_cast fouvryTau_div_le_succ κ (mem_Ioc.mp (hQ hq)).1.ne'
              (Nat.gcd_dvd_left q r)) (abs_nonneg _)
    _ ≤ _ := by
      apply sum_abs_lcm_weight_le_log (j * (κ + 1)) hL Q hQ w
      intro q hq
      rw [abs_of_nonneg (hw q)]
      exact (mul_le_mul_of_nonneg_right (hc q hq) (Nat.cast_nonneg _)).trans
        (by exact_mod_cast fouvryTau_mul_le j (κ + 1) q)

theorem smoothWMain_sub_smoothUMain_abs_le_coprimeAP_lcm
    {k : ℕ} (hk : 1 ≤ k) (j κ : ℕ)
    {T L E : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L) (hE : 0 ≤ E)
    (M : ℝ) (N Q : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊)
    (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) (β c : ℕ → ℝ)
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ)
    (hAP : ∀ q ∈ Q, ∀ δ : ℕ, δ ∣ q → 0 < δ →
      ∀ b ∈ betaReducedResidues δ,
        |betaCoprimeAPDiscrepancy N β δ (q / δ) b| ≤
          E * (fouvryTau κ (q / δ) : ℝ)) :
    |smoothWMain M N Q β c a - smoothUMain M N Q β c a| ≤
      2 * |M * dyadicCutoffMass| * E *
        (T * (1 + Real.log T) ^ (k - 1)) *
        (1 + Real.log L) ^ (2 * (j * (κ + 1)) ^ 2 + 1) := by
  let V := T * (1 + Real.log T) ^ (k - 1)
  have hV : 0 ≤ V := by
    dsimp [V]
    have := Real.log_nonneg hT
    positivity
  have hQ0 : ∀ q ∈ Q, q ≠ 0 := fun q hq => (mem_Ioc.mp (hQ hq)).1.ne'
  have hcov : ∀ q ∈ reducedModuli Q a, ∀ r ∈ reducedModuli Q a,
      |betaCovariance N β q r| ≤
        2 * (E * (fouvryTau κ (q / q.gcd r) : ℝ)) * V := by
    intro q hq r _
    have hq0 := Nat.pos_of_ne_zero (hQ0 q (mem_filter.mp hq).1)
    apply (betaCovariance_abs_le_coprimeAP_lone N β hq0
      (by positivity) (hAP q (mem_filter.mp hq).1 _
        (Nat.gcd_dvd_left q r) (Nat.gcd_pos_of_pos_left r hq0))).trans
    exact mul_le_mul_of_nonneg_left (sum_abs_le_fouvryTau_mean hk hT N hN β hβ)
      (by positivity)
  rw [smoothWMain_sub_smoothUMain_eq_betaCovariance M N Q β c a hQ0, abs_mul]
  calc
    _ ≤ |M * dyadicCutoffMass| *
        ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          (2 * E * V) * (|c q * c r / (q.lcm r : ℝ)| *
            (fouvryTau κ (q / q.gcd r) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro q hq
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro r hr
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hcov q hq r hr) (abs_nonneg _)).trans_eq
        (by ring)
    _ = |M * dyadicCutoffMass| * (2 * E * V) *
        (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          |c q * c r / (q.lcm r : ℝ)| *
            (fouvryTau κ (q / q.gcd r) : ℝ)) := by simp only [mul_sum, mul_assoc]
    _ ≤ |M * dyadicCutoffMass| * (2 * E * V) *
        (1 + Real.log L) ^ (2 * (j * (κ + 1)) ^ 2 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_abs_lcm_weight_mul_quotient_tau_le_log j κ hL (reducedModuli Q a)
        ((filter_subset _ _).trans hQ) c (fun q hq => hc q (mem_filter.mp hq).1)
    _ = _ := by ring

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCleanSW

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

theorem betaCoprimeAPDiscrepancy_add (N : Finset ℕ) (β γ : ℕ → ℝ)
    (d h b : ℕ) :
    betaCoprimeAPDiscrepancy N (fun n => β n + γ n) d h b =
      betaCoprimeAPDiscrepancy N β d h b +
        betaCoprimeAPDiscrepancy N γ d h b := by
  have hi (P : Prop) [Decidable P] (u v : ℝ) :
      (if P then u + v else 0) =
        (if P then u else 0) + (if P then v else 0) := by
    split_ifs <;> simp
  simp only [betaCoprimeAPDiscrepancy, coprimeMass, hi, sum_add_distrib, add_div]
  ring

theorem betaCoprimeAPDiscrepancy_abs_le_twice_mass (N : Finset ℕ)
    (β : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (h b : ℕ) :
    |betaCoprimeAPDiscrepancy N β d h b| ≤ 2 * ∑ n ∈ N, |β n| := by
  have hφ : (1 : ℝ) ≤ d.totient := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have hAP : |∑ n ∈ N, if n.Coprime h ∧ Nat.ModEq d n b then β n else 0| ≤
      ∑ n ∈ N, |β n| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n _
    split_ifs <;> simp
  have hmain : |coprimeMass N β (d * h) / (d.totient : ℝ)| ≤ ∑ n ∈ N, |β n| := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg d.totient : (0 : ℝ) ≤ d.totient)]
    exact (div_le_self (abs_nonneg _) hφ).trans
      (coprimeMass_abs_le_sum_abs N β (d * h))
  exact (abs_sub _ _).trans (by linarith)

theorem betaClean_AP_abs_le (N : Finset ℕ) (β : ℕ → ℝ) (a : ℤ)
    {d : ℕ} (hd : 0 < d) (h b : ℕ) :
    |betaCoprimeAPDiscrepancy N (betaClean β a) d h b| ≤
      |betaCoprimeAPDiscrepancy N β d h b| +
        2 * ∑ n ∈ N, |betaDivisorPart β a n| := by
  have he : betaCoprimeAPDiscrepancy N β d h b =
      betaCoprimeAPDiscrepancy N (betaClean β a) d h b +
        betaCoprimeAPDiscrepancy N (betaDivisorPart β a) d h b := by
    conv_lhs => arg 2; ext n; rw [beta_eq_clean_add_divisorPart β a n]
    exact betaCoprimeAPDiscrepancy_add N _ _ d h b
  have he' : betaCoprimeAPDiscrepancy N (betaClean β a) d h b =
      betaCoprimeAPDiscrepancy N β d h b -
        betaCoprimeAPDiscrepancy N (betaDivisorPart β a) d h b := by
    linarith
  rw [he']
  exact (abs_sub _ _).trans (add_le_add le_rfl
    (betaCoprimeAPDiscrepancy_abs_le_twice_mass N (betaDivisorPart β a) hd h b))

theorem betaClean_log_pow_le_const_rpow (B : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ L : ℝ, 0 < L ∧ ∀ T : ℝ, 1 ≤ T →
      Real.log (2 * T) ^ B ≤ L * T ^ θ := by
  let ρ : ℝ := θ / ((B : ℝ) + 1)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρθ : ρ * B ≤ θ := by
    dsimp [ρ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) + 1)).mpr
    nlinarith
  refine ⟨(2 : ℝ) ^ θ / ρ ^ B, by positivity, fun T hT => ?_⟩
  have hT0 : 0 ≤ T := by linarith
  have hbase : 1 ≤ 2 * T := by linarith
  have hlog : 0 ≤ Real.log (2 * T) := Real.log_nonneg hbase
  calc
    _ ≤ ((2 * T) ^ ρ / ρ) ^ B :=
      pow_le_pow_left₀ hlog (Real.log_le_rpow_div (by positivity) hρ) B
    _ = (2 * T) ^ (ρ * B) / ρ ^ B := by
      rw [div_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * T)]
    _ ≤ (2 * T) ^ θ / ρ ^ B := by
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hbase hρθ) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT0]; ring

theorem sum_abs_betaDivisorPart_uniform_log_payment (k B : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 1 ≤ x → 1 ≤ T → x ^ ε ≤ T →
      ∀ a : ℤ, a ≠ 0 → (a.natAbs : ℝ) ≤ x →
      ∀ N : Finset ℕ, ∀ β : ℕ → ℝ,
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∑ n ∈ N, |betaDivisorPart β a n|) ≤ C * T / Real.log (2 * T) ^ B := by
  obtain ⟨D, hD, hmass⟩ := sum_abs_betaDivisorPart_uniform_rpow k
    (show 0 < ε / 2 by positivity)
  obtain ⟨L, hL, hlog⟩ := betaClean_log_pow_le_const_rpow B
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨D * L, by positivity, fun x T hx hT hxT a ha hax N β hβ => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hsqrt : x ^ (ε / 2) ≤ T ^ (1 / 2 : ℝ) := by
    calc
      _ = (x ^ ε) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) hxT (by norm_num)
  have hmass' : (∑ n ∈ N, |betaDivisorPart β a n|) ≤ D * T ^ (1 / 2 : ℝ) :=
    (hmass x hx a ha hax N β hβ).trans (mul_le_mul_of_nonneg_left hsqrt hD.le)
  apply (le_div_iff₀ (pow_pos (Real.log_pos (by linarith : 1 < 2 * T)) B)).mpr
  calc
    _ ≤ (D * T ^ (1 / 2 : ℝ)) * (L * T ^ (1 / 2 : ℝ)) :=
      mul_le_mul hmass' (hlog T hT)
        (pow_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2 * T)) B) (by positivity)
    _ = (D * L) * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < T)]; norm_num

theorem BetaCoprimeSWFamily.betaClean_uniform
    {ι : Type*} {κ k : ℕ} {T : ι → ℝ}
    {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β)
    (hβ : ∀ i, ∀ n ∈ N i, |β i n| ≤ (fouvryTau k n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ i : ι, 1 ≤ T i → ∀ x : ℝ, 1 ≤ x → x ^ ε ≤ T i →
      ∀ a : ℤ, a ≠ 0 → (a.natAbs : ℝ) ≤ x →
      ∀ d h : ℕ, 0 < d → 0 < h → ∀ b : ℕ, b.Coprime d →
        |betaCoprimeAPDiscrepancy (N i) (betaClean (β i) a) d h b| ≤
          C * T i * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T i) ^ B := by
  intro B
  obtain ⟨C, hC, hAP⟩ := hSW B
  obtain ⟨D, hD, hmass⟩ := sum_abs_betaDivisorPart_uniform_log_payment k B hε
  refine ⟨C + 2 * D, by positivity, ?_⟩
  intro i hT x hx hxT a ha hax d h hd hh b hb
  have hlog : 0 < Real.log (2 * T i) ^ B :=
    pow_pos (Real.log_pos (by linarith : 1 < 2 * T i)) B
  have htau : (fouvryTau κ h : ℝ) ≤ (fouvryTau (κ + 1) h : ℝ) := by
    exact_mod_cast fouvryTau_le_succ κ h
  have htau1 : (1 : ℝ) ≤ (fouvryTau (κ + 1) h : ℝ) := by
    exact_mod_cast one_le_fouvryTau_succ κ hh.ne'
  have hAP' : |betaCoprimeAPDiscrepancy (N i) (β i) d h b| ≤
      C * T i * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T i) ^ B := by
    apply (hAP i d h hd hh b hb).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left htau (by positivity)) hlog.le
  have hmass' := hmass x (T i) hx hT hxT a ha hax (N i) (β i) (hβ i)
  calc
    _ ≤ |betaCoprimeAPDiscrepancy (N i) (β i) d h b| +
        2 * ∑ n ∈ N i, |betaDivisorPart (β i) a n| :=
      betaClean_AP_abs_le (N i) (β i) a hd h b
    _ ≤ C * T i * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T i) ^ B +
        2 * (D * T i / Real.log (2 * T i) ^ B) := by gcongr
    _ ≤ C * T i * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T i) ^ B +
        2 * (D * T i * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T i) ^ B) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply div_le_div_of_nonneg_right _ hlog.le
      exact le_mul_of_one_le_right (by positivity) htau1
    _ = _ := by ring

structure BetaCleanIndex {ι : Type*} (T : ι → ℝ) (ε : ℝ) where
  index : ι
  residue : ℤ
  scale : ℝ
  one_le_T : 1 ≤ T index
  one_le_scale : 1 ≤ scale
  residue_ne_zero : residue ≠ 0
  residue_le_scale : (residue.natAbs : ℝ) ≤ scale
  scale_rpow_le : scale ^ ε ≤ T index

theorem BetaCoprimeSWFamily.betaClean
    {ι : Type*} {κ k : ℕ} {T : ι → ℝ}
    {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β)
    (hβ : ∀ i, ∀ n ∈ N i, |β i n| ≤ (fouvryTau k n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    BetaCoprimeSWFamily (κ + 1)
      (fun j : BetaCleanIndex T ε => T j.index)
      (fun j : BetaCleanIndex T ε => N j.index)
      (fun j : BetaCleanIndex T ε => betaClean (β j.index) j.residue) := by
  intro B
  obtain ⟨C, hC, hbound⟩ := hSW.betaClean_uniform hβ hε B
  refine ⟨C, hC, fun j => ?_⟩
  exact hbound j.index j.one_le_T j.scale j.one_le_scale j.scale_rpow_le
    j.residue j.residue_ne_zero j.residue_le_scale

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCleanError

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_add_beta (S N Q : Finset ℕ) (α β γ c : ℕ → ℝ) (a : ℤ) :
    signedError S N Q α (fun n => β n + γ n) c a =
      signedError S N Q α β c a + signedError S N Q α γ c a := by
  have hi (P : Prop) [Decidable P] (u v : ℝ) :
      (if P then u + v else 0) =
        (if P then u else 0) + (if P then v else 0) := by
    split_ifs <;> simp
  unfold signedError
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  simp only [bilinearDiscrepancy, mul_add, hi, sum_add_distrib, add_div]
  ring

theorem signedError_eq_clean_add_divisorPart
    (S N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError S N Q α β c a =
      signedError S N Q α (betaClean β a) c a +
        signedError S N Q α (betaDivisorPart β a) c a := by
  conv_lhs => arg 5; ext n; rw [beta_eq_clean_add_divisorPart β a n]
  exact signedError_add_beta S N Q α _ _ c a

theorem signedError_abs_le_product_majorant
    (S N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    |signedError S N Q α β c a| ≤
      ∑ n ∈ N, |β n| * ∑ m ∈ S, |α m| *
        ((∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) +
          ∑ q ∈ Q, |c q| / (q.totient : ℝ)) := by
  let F : ℕ → ℝ := fun q =>
    ∑ m ∈ S, ∑ n ∈ N, |α m| * |β n| *
      ((if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) +
        |c q| / (q.totient : ℝ))
  have hF q : 0 ≤ F q := by
    apply sum_nonneg
    intro m _
    apply sum_nonneg
    intro n _
    split_ifs <;> positivity
  calc
    _ ≤ ∑ q ∈ reducedModuli Q a, |c q * bilinearDiscrepancy S N α β a q| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ reducedModuli Q a, F q := by
      apply sum_le_sum
      intro q _
      rw [abs_mul]
      unfold bilinearDiscrepancy
      apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans
      rw [mul_add, abs_div,
        abs_of_nonneg (show (0 : ℝ) ≤ q.totient from Nat.cast_nonneg _)]
      have hp : |∑ m ∈ S, ∑ n ∈ N,
          if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0| ≤
          ∑ m ∈ S, ∑ n ∈ N,
            if Int.ModEq q ((m : ℤ) * n) a then |α m| * |β n| else 0 := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro m _
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro n _
        split_ifs <;> simp [abs_mul]
      have hm : |∑ m ∈ S, ∑ n ∈ N,
          if (m * n).Coprime q then α m * β n else 0| ≤
          ∑ m ∈ S, ∑ n ∈ N, |α m| * |β n| := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro m _
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro n _
        split_ifs <;> simp [abs_mul]; positivity
      apply (add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)) (abs_nonneg _))).trans_eq
      simp only [F, mul_sum, sum_div, ← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro n _
      split_ifs <;> ring
    _ ≤ ∑ q ∈ Q, F q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => hF q)
    _ = _ := by
      dsimp [F]
      rw [sum_comm]
      conv_lhs => arg 2; ext m; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      rw [← mul_sum, ← sum_add_distrib]
      rw [← mul_assoc]
      ring

theorem sum_progression_moduli_le_split
    (S Q : Finset ℕ) (c : ℕ → ℝ) (a : ℤ) {n : ℕ} (hn : 0 < n)
    {D : ℝ} (hD : 0 ≤ D)
    (hne : ∀ m ∈ S, (m : ℤ) * n ≠ a →
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ D) :
    (∑ m ∈ S, ∑ q ∈ Q,
        if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤
      (S.card : ℝ) * D + ∑ q ∈ Q, |c q| := by
  let E := S.filter (fun m : ℕ => (m : ℤ) * n = a)
  have hcard : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm r hr
    have he := (mem_filter.mp hm).2
    have he' := (mem_filter.mp hr).2
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact_mod_cast mul_right_cancel₀ hn' (he.trans he'.symm)
  have hsumE : (∑ m ∈ S, if (m : ℤ) * n = a then ∑ q ∈ Q, |c q| else 0) ≤
      ∑ q ∈ Q, |c q| := by
    have hh : (∑ _m ∈ E, ∑ q ∈ Q, |c q|) ≤ ∑ q ∈ Q, |c q| := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (sum_nonneg (fun _ _ => abs_nonneg _))
        (by exact_mod_cast hcard)
    simpa only [E, sum_filter] using hh
  calc
    _ ≤ ∑ m ∈ S, (D + if (m : ℤ) * n = a then ∑ q ∈ Q, |c q| else 0) := by
      apply sum_le_sum
      intro m hm
      by_cases he : (m : ℤ) * n = a
      · simp only [he, Int.ModEq.refl, ite_true]
        linarith
      · simpa only [ite_eq_right he, add_zero] using hne m hm he
    _ = (S.card : ℝ) * D +
        ∑ m ∈ S, if (m : ℤ) * n = a then ∑ q ∈ Q, |c q| else 0 := by
      rw [sum_add_distrib]; simp
    _ ≤ _ := add_le_add le_rfl hsumE

theorem signedError_abs_le_split
    (S N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hα : ∀ m ∈ S, |α m| ≤ A)
    (hN : ∀ n ∈ N, 0 < n)
    (hne : ∀ n ∈ N, ∀ m ∈ S, (m : ℤ) * n ≠ a →
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ D) :
    |signedError S N Q α β c a| ≤
      A * (∑ n ∈ N, |β n|) *
        ((S.card : ℝ) * D + ∑ q ∈ Q, |c q| +
          (S.card : ℝ) * ∑ q ∈ Q, |c q| / (q.totient : ℝ)) := by
  apply (signedError_abs_le_product_majorant S N Q α β c a).trans
  rw [show A * (∑ n ∈ N, |β n|) *
      ((S.card : ℝ) * D + ∑ q ∈ Q, |c q| +
        (S.card : ℝ) * ∑ q ∈ Q, |c q| / (q.totient : ℝ)) =
      ∑ n ∈ N, A * |β n| *
        ((S.card : ℝ) * D + ∑ q ∈ Q, |c q| +
          (S.card : ℝ) * ∑ q ∈ Q, |c q| / (q.totient : ℝ)) by
    rw [mul_sum, sum_mul]]
  apply sum_le_sum
  intro n hn
  have hb := sum_progression_moduli_le_split S Q c a (hN n hn) hD (hne n hn)
  calc
    _ ≤ |β n| * ∑ m ∈ S, A *
        ((∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) +
          ∑ q ∈ Q, |c q| / (q.totient : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply sum_le_sum
      intro m hm
      apply mul_le_mul_of_nonneg_right (hα m hm)
      apply add_nonneg
      · apply sum_nonneg; intro q _; split_ifs <;> positivity
      · positivity
    _ = |β n| * A *
        ((∑ m ∈ S, ∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) +
          (S.card : ℝ) * ∑ q ∈ Q, |c q| / (q.totient : ℝ)) := by
      simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    _ ≤ |β n| * A *
        ((S.card : ℝ) * D + ∑ q ∈ Q, |c q| +
          (S.card : ℝ) * ∑ q ∈ Q, |c q| / (q.totient : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (mul_nonneg (abs_nonneg _) hA)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighOmega

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def betaLowOmega (β : ℕ → ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  if (n.primeFactors.card : ℝ) ≤ ξ then β n else 0

def betaHighOmega (β : ℕ → ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  if ξ < (n.primeFactors.card : ℝ) then β n else 0

theorem beta_eq_lowOmega_add_highOmega (β : ℕ → ℝ) (ξ : ℝ) (n : ℕ) :
    β n = betaLowOmega β ξ n + betaHighOmega β ξ n := by
  unfold betaLowOmega betaHighOmega
  by_cases h : (n.primeFactors.card : ℝ) ≤ ξ
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem abs_betaLowOmega_le (β : ℕ → ℝ) (ξ : ℝ) (n : ℕ) :
    |betaLowOmega β ξ n| ≤ |β n| := by
  unfold betaLowOmega
  split_ifs <;> simp

theorem abs_betaHighOmega_le (β : ℕ → ℝ) (ξ : ℝ) (n : ℕ) :
    |betaHighOmega β ξ n| ≤ |β n| := by
  unfold betaHighOmega
  split_ifs <;> simp

theorem two_pow_card_primeFactors_le_tau {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ fouvryTau 2 n := by
  rw [fouvryTau_two, Nat.card_divisors hn, ← prod_const]
  apply Finset.prod_le_prod
  intro p hp
  have hp' : n.factorization p ≠ 0 := by
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  omega

theorem highOmega_rankin_bound (k : ℕ) {n : ℕ} (hn : n ≠ 0)
    {ξ : ℝ} (hξ : ξ < (n.primeFactors.card : ℝ)) :
    (fouvryTau k n : ℝ) ≤ (2 : ℝ) ^ (-ξ) * fouvryTau (2 * k) n := by
  have ht : (2 : ℝ) ^ ξ ≤ (fouvryTau 2 n : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ (n.primeFactors.card : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ.le
      _ = ((2 ^ n.primeFactors.card : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := by exact_mod_cast two_pow_card_primeFactors_le_tau hn
  have hmul : (2 : ℝ) ^ ξ * fouvryTau k n ≤ (fouvryTau (2 * k) n : ℝ) :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
      (by exact_mod_cast fouvryTau_mul_le 2 k n)
  have hpow : (2 : ℝ) ^ (-ξ) * (2 : ℝ) ^ ξ = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have := mul_le_mul_of_nonneg_left hmul
    (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-ξ))
  simpa only [← mul_assoc, hpow, one_mul] using this

theorem abs_betaHighOmega_le_rankin (k : ℕ) {N : Finset ℕ}
    {β : ℕ → ℝ} (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (ξ : ℝ) {n : ℕ} (hn : n ∈ N) :
    |betaHighOmega β ξ n| ≤ (2 : ℝ) ^ (-ξ) * fouvryTau (2 * k) n := by
  obtain rfl | hn0 := eq_or_ne n 0
  · have := hβ 0 hn
    have hβ0 : β 0 = 0 := abs_eq_zero.mp (le_antisymm (by simpa using this) (abs_nonneg _))
    simp [betaHighOmega, hβ0]
  unfold betaHighOmega
  split_ifs with hξ
  · exact (hβ n hn).trans (highOmega_rankin_bound k hn0 hξ)
  · simp only [abs_zero]
    positivity

theorem highOmega_sum_tau_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊x⌋₊) :
    (∑ n ∈ N, (fouvryTau k n : ℝ)) ≤ x * (1 + Real.log x) ^ k := by
  calc
    _ ≤ ∑ n ∈ N, (fouvryTau (k + 1) n : ℝ) :=
      sum_le_sum (fun n _ => by exact_mod_cast fouvryTau_le_succ k n)
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k + 1) n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := by simpa using sum_fouvryTau_le_real (k := k + 1) (by omega) hx

theorem sum_abs_betaHighOmega_le (k : ℕ) {T : ℝ} (hT : 1 ≤ T)
    (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) (β : ℕ → ℝ)
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) (ξ : ℝ) :
    (∑ n ∈ N, |betaHighOmega β ξ n|) ≤
      (2 : ℝ) ^ (-ξ) * T * (1 + Real.log T) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ N, (2 : ℝ) ^ (-ξ) * fouvryTau (2 * k) n :=
      sum_le_sum (fun _ hn => abs_betaHighOmega_le_rankin k hβ ξ hn)
    _ = (2 : ℝ) ^ (-ξ) * ∑ n ∈ N, (fouvryTau (2 * k) n : ℝ) := (mul_sum ..).symm
    _ ≤ (2 : ℝ) ^ (-ξ) * (T * (1 + Real.log T) ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left (highOmega_sum_tau_le (2 * k) hT N hN)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeGCDZero

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedZeroMode_eq_modulus_sum
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedZeroMode M N Q β c a P =
      (M * dyadicCutoffMass) *
        ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          (c q * c r / (q.lcm r : ℝ)) *
            ∑ p ∈ N ×ˢ N,
              if WCompatible q r p.1 p.2 ∧ P ((q, r), p)
                then β p.1 * β p.2 else 0 := by
  unfold wMaskedZeroMode wMaskedTuples wOriginalTuples
  simp only [sum_filter, sum_product, mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  simp only [wTupleCoefficient]
  split_ifs <;> simp_all
  ring

theorem masked_beta_pair_abs_le_largeGCD
    (N Q : Finset ℕ) (β : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) (Y : ℝ)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.2.1.gcd t.2.2 : ℝ))
    {q r : ℕ} (hq : q ∈ reducedModuli Q a) (hr : r ∈ reducedModuli Q a) :
    |∑ p ∈ N ×ˢ N, if WCompatible q r p.1 p.2 ∧ P ((q, r), p)
      then β p.1 * β p.2 else 0| ≤
      ∑ p ∈ largeGCDPairs N Y, |β p.1 * β p.2| := by
  rw [← sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hc, hm⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, hP ((q, r), p)
      (mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hq, hr⟩, hp⟩, hc⟩) hm⟩
  · intro p _ _
    exact abs_nonneg _

theorem wMaskedZeroMode_abs_le_largeGCD
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {T L Y : ℝ}
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hY : 0 < Y)
    (M : ℝ) (N Q : Finset ℕ)
    (hN : N ⊆ Ioc 0 ⌊T⌋₊) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (β c : ℕ → ℝ) (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.2.1.gcd t.2.2 : ℝ)) :
    |wMaskedZeroMode M N Q β c a P| ≤
      |M * dyadicCutoffMass| *
        (T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
          Real.sqrt ((1 + Real.log T) / Y)) *
        (1 + Real.log L) ^ (2 * j ^ 2 + 1) := by
  let B := T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
    Real.sqrt ((1 + Real.log T) / Y)
  have hB : 0 ≤ B := by
    have := Real.log_nonneg hT
    dsimp [B]
    positivity
  rw [wMaskedZeroMode_eq_modulus_sum, abs_mul]
  calc
    _ ≤ |M * dyadicCutoffMass| *
        ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          |c q * c r / (q.lcm r : ℝ)| * B := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro q hq
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro r hr
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((masked_beta_pair_abs_le_largeGCD N Q β a P Y hP hq hr).trans
          (sum_abs_largeGCDPairs_le hk hT hY N hN β hβ)) (abs_nonneg _)
    _ = |M * dyadicCutoffMass| *
        ((∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          |c q * c r / (q.lcm r : ℝ)|) * B) := by simp only [sum_mul]
    _ ≤ |M * dyadicCutoffMass| * ((1 + Real.log L) ^ (2 * j ^ 2 + 1) * B) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hB
      exact sum_abs_lcm_weight_le_log j hL (reducedModuli Q a)
        ((filter_subset _ _).trans hQ) c (fun q hq ↦ hc q (mem_filter.mp hq).1)
    _ = _ := by dsimp [B]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeDeltaZero

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem card_modEq_row_le (K d n : ℕ) (N : Finset ℕ) (hN : N ⊆ Ioc 0 K) :
    (N.filter (fun m ↦ Nat.ModEq d n m)).card ≤ K / d + 1 := by
  calc
    _ ≤ (range (K / d + 1)).card := by
      apply card_le_card_of_injOn (fun m : ℕ ↦ m / d)
      · intro m hm
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_Ioc.mp (hN (mem_filter.mp hm).1)).2))
      · intro m hm b hb he
        exact Nat.ext_div_modEq he
          ((mem_filter.mp hm).2.symm.trans (mem_filter.mp hb).2)
    _ = _ := card_range _

theorem sum_abs_modEq_pairs_le {T Y : ℝ} (hT : 1 ≤ T) (hY : 0 < Y)
    (d : ℕ) (hd : Y < (d : ℝ)) (N : Finset ℕ)
    (hN : N ⊆ Ioc 0 ⌊T⌋₊) (β : ℕ → ℝ) :
    (∑ p ∈ N ×ˢ N, if Nat.ModEq d p.1 p.2 then |β p.1 * β p.2| else 0) ≤
      (T / Y + 1) * ∑ n ∈ N, β n ^ 2 := by
  let E := ∑ n ∈ N, β n ^ 2 *
    ((N.filter (fun m ↦ Nat.ModEq d n m)).card : ℝ)
  have hrow (n : ℕ) :
      ((N.filter (fun m ↦ Nat.ModEq d n m)).card : ℝ) ≤ T / Y + 1 := by
    calc
      _ ≤ ((⌊T⌋₊ / d + 1 : ℕ) : ℝ) := by
        exact_mod_cast card_modEq_row_le ⌊T⌋₊ d n N hN
      _ ≤ (⌊T⌋₊ : ℝ) / d + 1 := by
        push_cast
        gcongr
        exact Nat.cast_div_le
      _ ≤ T / d + 1 := by
        gcongr
        exact Nat.floor_le (by linarith)
      _ ≤ _ := by gcongr
  have he :
      (∑ n ∈ N, ∑ m ∈ N, if Nat.ModEq d n m then β n ^ 2 else 0) = E := by
    simp only [E, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hsym :
      (∑ n ∈ N, ∑ m ∈ N, if Nat.ModEq d n m then β m ^ 2 else 0) = E := by
    rw [sum_comm]
    convert he using 2 with n
    apply sum_congr rfl
    intro m _
    have hc : Nat.ModEq d m n ↔ Nat.ModEq d n m := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    simp only [hc]
  calc
    _ ≤ ∑ n ∈ N, ∑ m ∈ N,
        ((if Nat.ModEq d n m then β n ^ 2 else 0) +
          (if Nat.ModEq d n m then β m ^ 2 else 0)) / 2 := by
      rw [sum_product]
      apply sum_le_sum
      intro n _
      apply sum_le_sum
      intro m _
      dsimp
      split_ifs
      · rw [abs_mul]
        nlinarith [sq_nonneg (|β n| - |β m|), sq_abs (β n), sq_abs (β m)]
      · norm_num
    _ = E := by
      simp only [← sum_div, sum_add_distrib]
      rw [he, hsym]
      ring
    _ ≤ ∑ n ∈ N, β n ^ 2 * (T / Y + 1) := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (hrow n) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]

theorem masked_beta_pair_abs_le_largeDelta
    {T Y : ℝ} (hT : 1 ≤ T) (hY : 0 < Y)
    (N Q : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) (β : ℕ → ℝ)
    (a : ℤ) (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.1.1.gcd t.1.2 : ℝ))
    {q r : ℕ} (hq : q ∈ reducedModuli Q a) (hr : r ∈ reducedModuli Q a) :
    |∑ p ∈ N ×ˢ N, if WCompatible q r p.1 p.2 ∧ P ((q, r), p)
      then β p.1 * β p.2 else 0| ≤
      (T / Y + 1) * ∑ n ∈ N, β n ^ 2 := by
  by_cases hδ : Y < (q.gcd r : ℝ)
  · apply le_trans _ (sum_abs_modEq_pairs_le hT hY (q.gcd r) hδ N hN β)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    by_cases hc : WCompatible q r p.1 p.2 ∧ P ((q, r), p)
    · simp only [ite_eq_left hc, ite_eq_left hc.1.2.2, le_refl]
    · simp only [ite_eq_right hc, abs_zero]
      split_ifs <;> positivity
  · have hempty (p : ℕ × ℕ) (hp : p ∈ N ×ˢ N) :
        ¬ (WCompatible q r p.1 p.2 ∧ P ((q, r), p)) := by
      intro hc
      exact hδ (hP ((q, r), p)
        (mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hq, hr⟩, hp⟩, hc.1⟩)
        hc.2)
    rw [sum_eq_zero (fun p hp ↦ ite_eq_right (hempty p hp)), abs_zero]
    exact mul_nonneg (by positivity) (sum_nonneg (fun n _ ↦ sq_nonneg (β n)))

theorem wMaskedZeroMode_abs_le_largeDelta_energy
    (j : ℕ) {T L Y : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L) (hY : 0 < Y)
    (M : ℝ) (N Q : Finset ℕ)
    (hN : N ⊆ Ioc 0 ⌊T⌋₊) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (β c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.1.1.gcd t.1.2 : ℝ)) :
    |wMaskedZeroMode M N Q β c a P| ≤
      |M * dyadicCutoffMass| * ((T / Y + 1) * ∑ n ∈ N, β n ^ 2) *
        (1 + Real.log L) ^ (2 * j ^ 2 + 1) := by
  let B := (T / Y + 1) * ∑ n ∈ N, β n ^ 2
  have hB : 0 ≤ B := by
    exact mul_nonneg (by positivity) (sum_nonneg (fun n _ ↦ sq_nonneg (β n)))
  rw [wMaskedZeroMode_eq_modulus_sum, abs_mul]
  calc
    _ ≤ |M * dyadicCutoffMass| *
        ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          |c q * c r / (q.lcm r : ℝ)| * B := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro q hq
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro r hr
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (masked_beta_pair_abs_le_largeDelta hT hY N Q hN β a P hP hq hr)
        (abs_nonneg _)
    _ = |M * dyadicCutoffMass| *
        ((∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          |c q * c r / (q.lcm r : ℝ)|) * B) := by simp only [sum_mul]
    _ ≤ |M * dyadicCutoffMass| * ((1 + Real.log L) ^ (2 * j ^ 2 + 1) * B) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hB
      exact sum_abs_lcm_weight_le_log j hL (reducedModuli Q a)
        ((filter_subset _ _).trans hQ) c (fun q hq ↦ hc q (mem_filter.mp hq).1)
    _ = _ := by dsimp [B]; ring

theorem wMaskedZeroMode_abs_le_largeDelta
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {T L Y : ℝ}
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hY : 0 < Y)
    (M : ℝ) (N Q : Finset ℕ)
    (hN : N ⊆ Ioc 0 ⌊T⌋₊) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (β c : ℕ → ℝ) (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.1.1.gcd t.1.2 : ℝ)) :
    |wMaskedZeroMode M N Q β c a P| ≤
      |M * dyadicCutoffMass| * ((T / Y + 1) *
        (T * (1 + Real.log T) ^ (k ^ 2 - 1))) *
          (1 + Real.log L) ^ (2 * j ^ 2 + 1) := by
  apply (wMaskedZeroMode_abs_le_largeDelta_energy j hT hL hY
    M N Q hN hQ β c hc a P hP).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith [Real.log_nonneg hL]) _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (sum_alpha_sq_le_fouvryTau hk hT N hN β hβ) (by positivity)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLargeSupportHarmonic

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem sum_one_div_multiples_le_log {L : ℝ} (hL : 1 ≤ L)
    {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ (Ioc 0 ⌊L⌋₊).filter (fun n => d ∣ n), (1 : ℝ) / n) ≤
      (1 + Real.log L) / d := by
  let S := (Ioc 0 ⌊L⌋₊).filter (fun n => d ∣ n)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hi : Set.InjOn (fun n => n / d) (↑S : Set ℕ) := by
    intro n hn m hm he
    change n / d = m / d at he
    calc
      n = d * (n / d) := (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
      _ = d * (m / d) := by rw [he]
      _ = m := Nat.mul_div_cancel' (mem_filter.mp hm).2
  have hsub : S.image (fun n => n / d) ⊆ Ioc 0 ⌊L⌋₊ := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnL⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdn) hd,
      (Nat.div_le_self _ _).trans hnL⟩
  have hh : (∑ m ∈ Ioc 0 ⌊L⌋₊, (1 : ℝ) / m) ≤ 1 + Real.log L := by
    calc
      _ = ∑ m ∈ Ioc 0 ⌊L⌋₊, (fouvryTau 1 m : ℝ) / m := by
        apply sum_congr rfl
        intro m hm
        rw [fouvryTau_order_one (mem_Ioc.mp hm).1.ne', Nat.cast_one]
      _ ≤ _ := by simpa using sum_fouvryTau_div_le_real 1 hL
  calc
    _ = (∑ m ∈ S.image (fun n => n / d), (1 : ℝ) / m) / d := by
      rw [sum_image hi, sum_div]
      apply sum_congr rfl
      intro n hn
      rw [Nat.cast_div (mem_filter.mp hn).2 hd0]
      field_simp
    _ ≤ (∑ m ∈ Ioc 0 ⌊L⌋₊, (1 : ℝ) / m) / d :=
      div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (Nat.cast_nonneg d)
    _ ≤ _ := div_le_div_of_nonneg_right hh (Nat.cast_nonneg d)

theorem sum_one_div_largeSquareDivisorSet_le {L Z : ℝ}
    (hL : 1 ≤ L) (hZ : 0 < Z) :
    (∑ n ∈ largeSquareDivisorSet ⌊L⌋₊ Z, (1 : ℝ) / n) ≤
      (2 / Z) * (1 + Real.log L) := by
  let B := Ioc ⌊Z⌋₊ (Nat.sqrt ⌊L⌋₊)
  have hsub : largeSquareDivisorSet ⌊L⌋₊ Z ⊆ Ioc 0 ⌊L⌋₊ :=
    filter_subset _ _
  have htail : (∑ b ∈ B, ((b : ℝ) ^ 2)⁻¹) ≤ 2 / Z := by
    calc
      _ = ∑ b ∈ Ioo ⌊Z⌋₊ (Nat.sqrt ⌊L⌋₊ + 1), ((b : ℝ) ^ 2)⁻¹ := by
        congr 1
        ext b
        simp only [B, mem_Ioc, mem_Ioo]
        omega
      _ ≤ 2 / ((⌊Z⌋₊ : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hZ
        (Nat.lt_floor_add_one Z).le
  calc
    _ ≤ ∑ n ∈ largeSquareDivisorSet ⌊L⌋₊ Z,
        ∑ b ∈ B, if b ^ 2 ∣ n then (1 : ℝ) / n else 0 := by
      apply sum_le_sum
      intro n hn
      rw [largeSquareDivisorSet_eq_biUnion _ hZ.le] at hn
      obtain ⟨b, hb, hn⟩ := mem_biUnion.mp hn
      calc
        _ = (if b ^ 2 ∣ n then (1 : ℝ) / n else 0) := by
          rw [ite_eq_left (mem_filter.mp hn).2]
        _ ≤ _ := single_le_sum
          (f := fun b => if b ^ 2 ∣ n then (1 : ℝ) / n else 0)
          (fun _ _ => by split_ifs <;> positivity) hb
    _ ≤ ∑ n ∈ Ioc 0 ⌊L⌋₊,
        ∑ b ∈ B, if b ^ 2 ∣ n then (1 : ℝ) / n else 0 :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    _ = ∑ b ∈ B, ∑ n ∈ (Ioc 0 ⌊L⌋₊).filter (fun n => b ^ 2 ∣ n),
        (1 : ℝ) / n := by rw [sum_comm]; simp only [sum_filter]
    _ ≤ ∑ b ∈ B, (1 + Real.log L) / (b : ℝ) ^ 2 := by
      apply sum_le_sum
      intro b hb
      have hb0 : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hb).1
      simpa only [Nat.cast_pow] using sum_one_div_multiples_le_log hL (pow_pos hb0 2)
    _ = (∑ b ∈ B, ((b : ℝ) ^ 2)⁻¹) * (1 + Real.log L) := by
      simp only [sum_mul, div_eq_mul_inv]
      apply sum_congr rfl
      intro _ _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right htail (by linarith [Real.log_nonneg hL])

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryZeroModePayment

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset Filter

open scoped Topology

noncomputable section

theorem smoothWMain_sub_smoothUMain_abs_le_SW
    {k : ℕ} (hk : 1 ≤ k) (j κ B : ℕ)
    {T L C : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (M : ℝ) (N Q : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊)
    (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) (β c : ℕ → ℝ)
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ)
    (hSW : ∀ d h : ℕ, 0 < d → 0 < h → ∀ b : ℕ, b.Coprime d →
      |betaCoprimeAPDiscrepancy N β d h b| ≤
        C * T * (fouvryTau κ h : ℝ) / Real.log (2 * T) ^ B) :
    |smoothWMain M N Q β c a - smoothUMain M N Q β c a| ≤
      2 * |M * dyadicCutoffMass| * C * T ^ 2 *
        ((1 + Real.log T) ^ (k - 1) *
          (1 + Real.log L) ^ (2 * (j * (κ + 1)) ^ 2 + 1) /
            Real.log (2 * T) ^ B) := by
  have hlog : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
  have h := smoothWMain_sub_smoothUMain_abs_le_coprimeAP_lcm hk j κ hT hL
    (show 0 ≤ C * T / Real.log (2 * T) ^ B by positivity)
    M N Q hN hQ β c hβ hc a ?_
  · exact h.trans_eq (by ring)
  · intro q hq δ hdq hδ b hb
    have hq0 := (mem_Ioc.mp (hQ hq)).1
    have hsieve : 0 < q / δ := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hδ
    exact (hSW δ (q / δ) hδ hsieve b (mem_filter.mp hb).2).trans_eq (by ring)

theorem smoothWU_SWFamily_log_payment
    {ι : Type*} {κ k : ℕ} (hk : 1 ≤ k) (j A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β)
    (hT : ∀ i, 1 ≤ T i) (hN : ∀ i, N i ⊆ Ioc 0 ⌊T i⌋₊)
    (hβ : ∀ i, ∀ n ∈ N i, |β i n| ≤ (fouvryTau k n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ι, T i ≤ x → x ^ ε ≤ T i →
      ∀ M L : ℝ, 1 ≤ L → L ≤ x →
      ∀ Q : Finset ℕ, Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ,
        |smoothWMain M (N i) Q (β i) c a - smoothUMain M (N i) Q (β i) c a| ≤
          |M| * T i ^ 2 / Real.log x ^ A := by
  let p := k - 1
  let s := 2 * (j * (κ + 1)) ^ 2 + 1
  let B := (A + 1) + (p + s)
  obtain ⟨C, hC, hAP⟩ := hSW B
  let K := 2 * |dyadicCutoffMass| * C * ((2 : ℝ) ^ (p + s) / ε ^ B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 K)] with x hx hxlog
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := (le_max_left _ _).trans hxlog
  have hlogK : K ≤ Real.log x := (le_max_right _ _).trans hxlog
  have hlog0 : 0 < Real.log x := by linarith
  intro i hTx hεT M L hL hLx Q hQ c hc a
  have hb := smoothWMain_sub_smoothUMain_abs_le_SW hk j κ B (hT i) hL hC.le
    M (N i) Q (hN i) hQ (β i) c (hβ i) hc a (hAP i)
  have hbudget :
      (1 + Real.log (T i)) ^ p * (1 + Real.log L) ^ s /
          Real.log (2 * T i) ^ B ≤
        (2 : ℝ) ^ (p + s) / ε ^ B / Real.log x ^ (A + 1) := by
    simpa only [Nat.add_zero, mul_one] using
      smallDelta_log_budget p s 0 (A + 1)
        hlog1 hx0 (hT i) hL hTx hLx hε hεT
        (D := 1) zero_le_one (by simp)
  calc
    _ ≤ 2 * |M * dyadicCutoffMass| * C * T i ^ 2 *
        ((2 : ℝ) ^ (p + s) / ε ^ B / Real.log x ^ (A + 1)) :=
      hb.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
    _ = (|M| * T i ^ 2 / Real.log x ^ A) * (K / Real.log x) := by
      dsimp [K]
      rw [abs_mul, pow_succ]
      ring
    _ ≤ (|M| * T i ^ 2 / Real.log x ^ A) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hlog0).mpr hlogK) (by positivity)
    _ = _ := mul_one _

theorem alpha_sq_mul_smoothWU_SWFamily_log_payment
    {ι : Type*} {κ k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (j A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β)
    (hT : ∀ i, 1 ≤ T i) (hN : ∀ i, N i ⊆ Ioc 0 ⌊T i⌋₊)
    (hβ : ∀ i, ∀ n ∈ N i, |β i n| ≤ (fouvryTau k n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → M * T i ≤ x → L ≤ x → x ^ ε ≤ T i →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau ℓ m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) → ∀ a : ℤ,
      (∑ m ∈ S, α m ^ 2) *
        |smoothWMain M (N i) Q (β i) c a - smoothUMain M (N i) Q (β i) c a| ≤
        x ^ 2 / Real.log x ^ A := by
  let u := ℓ ^ 2 - 1
  filter_upwards [smoothWU_SWFamily_log_payment hk j (A + u + 1)
    hSW hT hN hβ hε, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * (3 : ℝ) ^ u))]
      with x hzero hx hxlog
  have hlog1 : 1 ≤ Real.log x := (le_max_left _ _).trans hxlog
  have hlogC : 2 * (3 : ℝ) ^ u ≤ Real.log x := (le_max_right _ _).trans hxlog
  have hlog0 : 0 < Real.log x := by linarith
  intro i M L hM hL hMT hLx hεT S Q hS hQ α c hα hc a
  have hM0 : 0 ≤ M := by linarith
  have hTi0 : 0 ≤ T i := by linarith [hT i]
  have hMx : M ≤ x := (le_mul_of_one_le_right hM0 (hT i)).trans hMT
  have hTx : T i ≤ x := (le_mul_of_one_le_left hTi0 hM).trans hMT
  have hzero' := hzero i hTx hεT M L hL hLx Q hQ c hc a
  rw [abs_of_nonneg hM0] at hzero'
  have hH : 1 + Real.log (2 * M) ≤ 3 * Real.log x := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : M ≠ 0)]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    have := Real.log_le_log (by linarith : 0 < M) hMx
    linarith
  have hA : (∑ m ∈ S, α m ^ 2) ≤ 2 * M * (3 * Real.log x) ^ u := by
    apply (sum_alpha_sq_dyadic_le hℓ hM S hS α hα).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀
      (by have := Real.log_nonneg (show 1 ≤ 2 * M by linarith); positivity) hH _
  calc
    _ ≤ (2 * M * (3 * Real.log x) ^ u) *
        (M * T i ^ 2 / Real.log x ^ (A + u + 1)) :=
      mul_le_mul hA hzero' (abs_nonneg _) (by positivity)
    _ = (M * T i) ^ 2 / Real.log x ^ A * (2 * (3 : ℝ) ^ u / Real.log x) := by
      simp only [mul_pow, pow_add, pow_one]
      field_simp
    _ ≤ (x ^ 2 / Real.log x ^ A) * 1 := by
      apply mul_le_mul
      · apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (mul_nonneg hM0 hTi0) hMT _
      · exact (div_le_one hlog0).mpr hlogC
      · positivity
      · positivity
    _ = _ := mul_one _

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPairMaskBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedOriginal_abs_le_pair_modulus_sums
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (F : Finset (ℕ × ℕ))
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → t.2 ∈ F) :
    |wMaskedOriginal M N Q β c a P| ≤
      ∑ p ∈ F, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
          (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) := by
  let G : WOriginalTuple → ℝ := fun t ↦ |wTupleCoefficient β c t| *
    productProgressionWeight (dyadicCutoffNatSupport M)
      (fun m ↦ scaledDyadicCutoff M m) a t.1.1 t.1.2 t.2.1 t.2.2
  have hw (q r n₁ n₂ : ℕ) : 0 ≤
      productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ := by
    apply sum_nonneg
    intro m _
    split_ifs
    · exact scaledDyadicCutoff_nonneg M m
    · rfl
  have hG (t : WOriginalTuple) : 0 ≤ G t :=
    mul_nonneg (abs_nonneg _) (hw _ _ _ _)
  calc
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P, G t := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro t _
      dsimp [G]
      rw [abs_mul, abs_of_nonneg (hw _ _ _ _)]
    _ ≤ ∑ t ∈ (Q ×ˢ Q) ×ˢ F, G t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨ho, hp⟩ := mem_filter.mp ht
        obtain ⟨hs, _⟩ := mem_filter.mp ho
        obtain ⟨hqr, _⟩ := mem_product.mp hs
        obtain ⟨hq, hr⟩ := mem_product.mp hqr
        exact mem_product.mpr ⟨mem_product.mpr
          ⟨(mem_filter.mp hq).1, (mem_filter.mp hr).1⟩, hP t ho hp⟩
      · intro t _ _
        exact hG t
    _ = _ := by
      rw [sum_product, sum_comm]
      apply sum_congr rfl
      intro p _
      simp only [sum_product, G, productProgressionWeight, mul_sum]
      rw [sum_comm]
      conv_lhs => arg 2; ext r; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      simp only [sum_mul]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro q _
      dsimp [wTupleCoefficient]
      simp only [abs_mul]
      split_ifs <;> simp_all
      ring

theorem wMaskedOriginal_abs_le_pair_mass (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T x : ℝ, 1 ≤ M → 1 ≤ T → 1 ≤ x → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ F : Finset (ℕ × ℕ), F ⊆ N ×ˢ N →
      ∀ P : WOriginalTuple → Prop,
        (∀ t ∈ wOriginalTuples N Q a, P t → t.2 ∈ F) →
      |wMaskedOriginal M N Q β c a P| ≤
        C * M * x ^ ε * ∑ p ∈ F, |β p.1 * β p.2| := by
  obtain ⟨D, hD, hdiv⟩ := fouvryTau_le_const_rpow (k := j + 1) (by omega)
    (show 0 < ε / 2 by linarith)
  refine ⟨5 * D ^ 2 * (4 : ℝ) ^ ε, by positivity, ?_⟩
  intro M T x hM hT hx hMT N Q hN β c hc a ha hsupport F hF P hP
  let A : ℝ := D * (4 * x) ^ (ε / 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrow (n m : ℕ) (hn : n ∈ N) (hβn : β n ≠ 0)
      (hm : scaledDyadicCutoff M m ≠ 0) :
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ A := by
    have hne := mul_sub_ne_zero_of_not_dvd m n a (hsupport n hn hβn)
    have hnT : (n : ℝ) ≤ T :=
      (by exact_mod_cast (mem_Ioc.mp (hN hn)).2 : (n : ℝ) ≤ ⌊T⌋₊).trans
        (Nat.floor_le (by linarith))
    calc
      _ ≤ (fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) :=
        sum_modEq_abs_le_fouvryTau j Q c hc m n a hne
      _ ≤ D * (((m : ℤ) * n - a).natAbs : ℝ) ^ (ε / 2) :=
        hdiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne))
      _ ≤ A := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact Real.rpow_le_rpow (by positivity)
          (natAbs_mul_sub_le_of_cutoff (by linarith) hMT hnT hm a ha)
          (by linarith)
  have hrow0 (m n : ℕ) : 0 ≤
      ∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0 := by
    apply sum_nonneg
    intro q _
    split_ifs <;> positivity
  have hAsq : A ^ 2 = D ^ 2 * (4 : ℝ) ^ ε * x ^ ε := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4 * x)]
    norm_num
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ x)]
    ring
  calc
    _ ≤ ∑ p ∈ F, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
          (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) :=
      wMaskedOriginal_abs_le_pair_modulus_sums M N Q β c a P F hP
    _ ≤ ∑ p ∈ F,
        |β p.1 * β p.2| * (∑ m ∈ dyadicCutoffNatSupport M,
          scaledDyadicCutoff M m) * A ^ 2 := by
      apply sum_le_sum
      intro p hp
      rw [mul_sum, sum_mul]
      apply sum_le_sum
      intro m _
      by_cases hb₁ : β p.1 = 0
      · simp [hb₁]
      by_cases hb₂ : β p.2 = 0
      · simp [hb₂]
      by_cases hm : scaledDyadicCutoff M m = 0
      · simp [hm]
      obtain ⟨hn₁, hn₂⟩ := mem_product.mp (hF hp)
      calc
        _ = (|β p.1 * β p.2| * scaledDyadicCutoff M m) *
            ((∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
              (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0)) := by ring
        _ ≤ (|β p.1 * β p.2| * scaledDyadicCutoff M m) * (A * A) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hrow _ _ hn₁ hb₁ hm) (hrow _ _ hn₂ hb₂ hm) (hrow0 _ _) hA)
            (mul_nonneg (abs_nonneg _) (scaledDyadicCutoff_nonneg M m))
        _ = _ := by ring
    _ ≤ ∑ p ∈ F, |β p.1 * β p.2| * (5 * M) * A ^ 2 := by
      apply sum_le_sum
      intro p _
      gcongr
      exact sum_scaledDyadicCutoff_le hM
    _ = _ := by
      rw [hAsq]
      simp only [mul_sum]
      apply sum_congr rfl
      intro p _
      ring

theorem masked_beta_pair_abs_le_pair_mass
    (N Q : Finset ℕ) (β : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (F : Finset (ℕ × ℕ))
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → t.2 ∈ F)
    {q r : ℕ} (hq : q ∈ reducedModuli Q a) (hr : r ∈ reducedModuli Q a) :
    |∑ p ∈ N ×ˢ N, if WCompatible q r p.1 p.2 ∧ P ((q, r), p)
      then β p.1 * β p.2 else 0| ≤
      ∑ p ∈ F, |β p.1 * β p.2| := by
  rw [← sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hc, hm⟩ := mem_filter.mp hp
    exact hP ((q, r), p)
      (mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hq, hr⟩, hp⟩, hc⟩) hm
  · intro p _ _
    exact abs_nonneg _

theorem wMaskedZeroMode_abs_le_pair_mass
    (j : ℕ) {L : ℝ} (hL : 1 ≤ L) (M : ℝ) (N Q : Finset ℕ)
    (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) (β c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ)
    (P : WOriginalTuple → Prop) (F : Finset (ℕ × ℕ))
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → t.2 ∈ F) :
    |wMaskedZeroMode M N Q β c a P| ≤
      |M * dyadicCutoffMass| * (∑ p ∈ F, |β p.1 * β p.2|) *
        (1 + Real.log L) ^ (2 * j ^ 2 + 1) := by
  let B : ℝ := ∑ p ∈ F, |β p.1 * β p.2|
  have hB : 0 ≤ B := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  rw [wMaskedZeroMode_eq_modulus_sum, abs_mul]
  calc
    _ ≤ |M * dyadicCutoffMass| *
        ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          |c q * c r / (q.lcm r : ℝ)| * B := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro q hq
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro r hr
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (masked_beta_pair_abs_le_pair_mass N Q β a P F hP hq hr) (abs_nonneg _)
    _ = |M * dyadicCutoffMass| *
        ((∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          |c q * c r / (q.lcm r : ℝ)|) * B) := by simp only [sum_mul]
    _ ≤ |M * dyadicCutoffMass| * ((1 + Real.log L) ^ (2 * j ^ 2 + 1) * B) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hB
      exact sum_abs_lcm_weight_le_log j hL (reducedModuli Q a)
        ((filter_subset _ _).trans hQ) c (fun q hq ↦ hc q (mem_filter.mp hq).1)
    _ = _ := by dsimp [B]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
