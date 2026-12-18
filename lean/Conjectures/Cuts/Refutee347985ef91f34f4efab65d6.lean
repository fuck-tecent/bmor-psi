import Conjectures.Cuts.Refutee347985ef91f34f4efab65d6.Helpers

open scoped BigOperators Topology Classical

namespace RefuteP043

/-! ### Part 5: Core definitions for the refutation -/

private def hPref (U : ℕ → Bool) : ℕ → ℕ → ℤ := fun N =>
  Nat.rec (fun n => if n = 1 then (1 : ℤ) else 0)
    (fun k acc => if U (k + 1) = true then dirMul acc (localH (k + 1)) else acc) N

private def hFun (U : ℕ → Bool) (n : ℕ) : ℤ := hPref U n n

private noncomputable def localH_abs (p n : ℕ) : ℝ :=
  dirMulR (fun m => |(localF1 p m : ℝ)|) (fun m => |(localF2 p m : ℝ)|) n

private lemma localH_abs_nonneg (p n : ℕ) : 0 ≤ localH_abs p n := by
  unfold localH_abs dirMulR
  exact Finset.sum_nonneg fun _ _ => by positivity

private noncomputable def hAbsPref (U : ℕ → Bool) : ℕ → ℕ → ℝ := fun N =>
  Nat.rec (fun n => if n = 1 then (1 : ℝ) else 0)
    (fun k acc => if U (k + 1) = true then dirMulR acc (localH_abs (k + 1)) else acc) N

private noncomputable def hAbs (U : ℕ → Bool) (n : ℕ) : ℝ := hAbsPref U n n

private def aFun (U : ℕ → Bool) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, hFun U d

private noncomputable def AFun (U : ℕ → Bool) (x : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 x, (Int.cast (aFun U m) : ℝ)

private noncomputable def EFun (U : ℕ → Bool) (x : ℕ) : ℝ := AFun U x - (x : ℝ)

private noncomputable def GFun (U : ℕ → Bool) (s : ℂ) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n then (EFun U n : ℂ) * (expNeg n s - expNeg (n + 1) s) else 0

private noncomputable def Nterm (U : ℕ → Bool) (pm : ℕ × ℕ) (s : ℂ) : ℂ :=
  if U pm.1 = true then
    (expNeg ((pm.1 + 1) ^ (2 * pm.2 + 1)) s - expNeg (pm.1 ^ (2 * pm.2 + 1)) s) / ((2 * pm.2 + 1 : ℕ) : ℂ)
  else 0

private noncomputable def Nf (U : ℕ → Bool) (s : ℂ) : ℂ := ∑' pm : ℕ × ℕ, Nterm U pm s

private noncomputable def wP (U : ℕ → Bool) (i : ℕ × ℕ × Bool) : ℝ :=
  if U i.1 = true then (1 : ℝ) / ((2 * i.2.1 + 2 : ℕ) : ℝ) else 0

private def MP (i : ℕ × ℕ × Bool) : ℕ :=
  (if i.2.2 then i.1 + 1 else i.1) ^ (2 * i.2.1 + 2)

private noncomputable def Pf (U : ℕ → Bool) (s : ℂ) : ℂ :=
  ∑' i : ℕ × ℕ × Bool, (wP U i : ℂ) * expNeg (MP i) s

private noncomputable def Preal (U : ℕ → Bool) (σ : ℝ) : ℝ :=
  ∑' i : ℕ × ℕ × Bool, wP U i * ((MP i : ℝ) ^ ((-σ) : ℝ))

private def convSet (U : ℕ → Bool) : Set ℝ :=
  {σ : ℝ | 0 < σ ∧ Summable (fun i : ℕ × ℕ × Bool => wP U i * ((MP i : ℝ) ^ ((-σ) : ℝ)))}

/-! ### Part 6: Basic algebraic and truncated-product lemmas -/

private lemma hPref_succ (U : ℕ → Bool) (k n : ℕ) :
    hPref U (k + 1) n =
      if U (k + 1) = true then dirMul (hPref U k) (localH (k + 1)) n else hPref U k n := by
  change (if U (k + 1) = true then dirMul (hPref U k) (localH (k + 1)) else hPref U k) n = _
  split_ifs <;> rfl

private lemma hPref_zero (U : ℕ → Bool) (N : ℕ) : hPref U N 0 = 0 := by
  induction N with
  | zero => simp [hPref]
  | succ k ih =>
      rw [hPref_succ]
      split_ifs
      · exact dirMul_zero _ _
      · exact ih

private lemma hPref_one (U : ℕ → Bool) (N : ℕ) : hPref U N 1 = 1 := by
  induction N with
  | zero => simp [hPref]
  | succ k ih =>
      rw [hPref_succ]
      split_ifs
      · rw [dirMul_one, ih, localH_one, mul_one]
      · exact ih

private lemma hPref_stab {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {n N : ℕ} (hn : 1 ≤ n) (hle : n ≤ N) : hPref U N n = hPref U n n := by
  induction N, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      rw [hPref_succ]
      split_ifs with hu
      · have hp3 : 3 ≤ k + 1 := (hU (k + 1) hu).2
        rw [dirMul_eq_of_unit hn localH_one (fun d hd2 hdn => localH_eq_zero_of_lt hp3 hd2 (by omega)), ih]
      · exact ih

private lemma hAbsPref_succ (U : ℕ → Bool) (k n : ℕ) :
    hAbsPref U (k + 1) n =
      if U (k + 1) = true then dirMulR (hAbsPref U k) (localH_abs (k + 1)) n else hAbsPref U k n := by
  change (if U (k + 1) = true then dirMulR (hAbsPref U k) (localH_abs (k + 1)) else hAbsPref U k) n = _
  split_ifs <;> rfl

private lemma hAbsPref_nonneg (U : ℕ → Bool) (N n : ℕ) : 0 ≤ hAbsPref U N n := by
  induction N generalizing n with
  | zero => change 0 ≤ (if n = 1 then (1 : ℝ) else 0); split_ifs <;> norm_num
  | succ k ih =>
      rw [hAbsPref_succ]
      split_ifs
      · exact Finset.sum_nonneg fun d _ => mul_nonneg (ih d) (localH_abs_nonneg (k + 1) (n / d))
      · exact ih n

private lemma hAbsPref_zero (U : ℕ → Bool) (N : ℕ) : hAbsPref U N 0 = 0 := by
  induction N with
  | zero => simp [hAbsPref]
  | succ k ih =>
      rw [hAbsPref_succ]
      split_ifs
      · unfold dirMulR; simp
      · exact ih

private lemma localH_abs_one (p : ℕ) : localH_abs p 1 = 1 := by
  unfold localH_abs dirMulR localF1 localF2; simp

private lemma hAbsPref_mono (U : ℕ → Bool) (N n : ℕ) : hAbsPref U N n ≤ hAbsPref U (N + 1) n := by
  rw [hAbsPref_succ]
  split_ifs
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hAbsPref_zero]; unfold dirMulR; simp
    · unfold dirMulR
      have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩
      have hle := Finset.single_le_sum (f := fun d => hAbsPref U N d * localH_abs (N + 1) (n / d))
        (fun d _ => mul_nonneg (hAbsPref_nonneg U N d) (localH_abs_nonneg (N + 1) (n / d))) hmem
      simpa [Nat.div_self hn, localH_abs_one] using hle
  · exact le_rfl

private lemma hAbsPref_mono_le (U : ℕ → Bool) {M N : ℕ} (hMN : M ≤ N) (n : ℕ) :
    hAbsPref U M n ≤ hAbsPref U N n := by
  induction N, hMN using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (hAbsPref_mono U k n)

private lemma hAbsPref_stab {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {n N : ℕ} (hn : 1 ≤ n) (hle : n ≤ N) : hAbsPref U N n = hAbsPref U n n := by
  induction N, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      rw [hAbsPref_succ]
      split_ifs with hu
      · have hp3 : 3 ≤ k + 1 := (hU (k + 1) hu).2
        unfold dirMulR
        rw [Finset.sum_eq_single n]
        · rw [Nat.div_self (by omega), localH_abs_one, mul_one, ih]
        · intro d hd hne
          have hddvd := (Nat.mem_divisors.mp hd).1
          have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hddvd) hne
          have hq_ge2 : 2 ≤ n / d := by
            have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd (by omega)
            have hmul : d * (n / d) = n := Nat.mul_div_cancel' hddvd
            by_contra hlt2; push Not at hlt2
            have : n ≤ d := by nlinarith
            omega
          have hq_lt : n / d < k + 1 := lt_of_le_of_lt (Nat.div_le_self n d) (by omega)
          have hloc0 : localH_abs (k + 1) (n / d) = 0 := by
            unfold localH_abs dirMulR
            apply Finset.sum_eq_zero; intro j hj
            have hjdvd := (Nat.mem_divisors.mp hj).1
            have hjle : j ≤ n / d := Nat.le_of_dvd (by omega) hjdvd
            by_cases hj1 : j = 1
            · subst hj1; rw [Nat.div_one]
              have hlog : Nat.log (k + 1) (n / d) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hq_lt)
              have : localF2 (k + 1) (n / d) = 0 := by unfold localF2; simp [hlog]; omega
              simp [this]
            · have hlog : Nat.log (k + 1 + 1) j = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
              have : localF1 (k + 1) j = 0 := by unfold localF1; simp [hlog, hj1]
              simp [this]
          rw [hloc0, mul_zero]
        · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩) hnot
      · exact ih

private lemma hPref_abs_le (U : ℕ → Bool) (N n : ℕ) :
    |(Int.cast (hPref U N n) : ℝ)| ≤ hAbsPref U N n := by
  induction N generalizing n with
  | zero =>
      change |(Int.cast (if n = 1 then (1 : ℤ) else 0) : ℝ)| ≤ (if n = 1 then (1 : ℝ) else 0)
      split_ifs <;> norm_num
  | succ k ih =>
      rw [hPref_succ, hAbsPref_succ]
      split_ifs
      · unfold dirMul dirMulR
        push_cast
        calc |∑ d ∈ n.divisors, (Int.cast (hPref U k d) : ℝ) * (Int.cast (localH (k + 1) (n / d)) : ℝ)|
            ≤ ∑ d ∈ n.divisors, |(Int.cast (hPref U k d) : ℝ) * (Int.cast (localH (k + 1) (n / d)) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ n.divisors, hAbsPref U k d * localH_abs (k + 1) (n / d) := by
              apply Finset.sum_le_sum; intro d _
              rw [abs_mul]
              apply mul_le_mul (ih d) _ (abs_nonneg _) (hAbsPref_nonneg U k d)
              unfold localH dirMul localH_abs dirMulR
              push_cast
              calc |∑ j ∈ (n / d).divisors, (localF1 (k + 1) j : ℝ) * (localF2 (k + 1) (n / d / j) : ℝ)|
                  ≤ ∑ j ∈ (n / d).divisors, |(localF1 (k + 1) j : ℝ) * (localF2 (k + 1) (n / d / j) : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j ∈ (n / d).divisors, |(localF1 (k + 1) j : ℝ)| * |(localF2 (k + 1) (n / d / j) : ℝ)| :=
                    Finset.sum_congr rfl fun _ _ => abs_mul _ _
      · exact ih n

private lemma hPref_le_hAbs {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    (N n : ℕ) : |(Int.cast (hPref U N n) : ℝ)| ≤ hAbs U n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hPref_zero]; simp [hAbs, hAbsPref_zero]
  · refine (hPref_abs_le U N n).trans ?_
    rcases le_total N n with hle | hle
    · exact hAbsPref_mono_le U hle n
    · rw [hAbsPref_stab hU hn hle]; exact le_rfl

private lemma AFun_eq_sum_hPref {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, (Int.cast (hPref U x n) : ℝ) * ((x / n : ℕ) : ℝ) = AFun U x := by
  have h1 : AFun U x = ∑ m ∈ Finset.Icc 1 x, ∑ d ∈ Finset.Icc 1 x, if d ∣ m then (Int.cast (hFun U d) : ℝ) else 0 := by
    unfold AFun aFun
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    push_cast
    rw [← Finset.sum_filter]
    congr 1; ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hm.2⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Icc] at hn
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hPref_stab hU hn.1 hn.2]
  congr 1
  have hcard : ((Finset.Icc 1 x).filter (fun m => n ∣ m)).card = x / n := by
    have hbij : ((Finset.Icc 1 x).filter (fun m => n ∣ m)) =
        (Finset.Icc 1 (x / n)).image (fun q => n * q) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmx⟩, ⟨q, rfl⟩⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · by_contra hq0; simp [show q = 0 by omega] at hm1
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by rw [mul_comm]; exact hmx)
      · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
        refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right n q⟩
        have := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp hqle
        linarith
    rw [hbij, Finset.card_image_of_injective _ (fun q1 q2 hq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hq),
      Nat.card_Icc]
    exact Nat.add_sub_cancel (x / n) 1
  exact_mod_cast hcard.symm

private lemma EFun_one (U : ℕ → Bool) : EFun U 1 = 0 := by
  unfold EFun AFun aFun hFun; simp [hPref_one]

private lemma wP_nonneg (U : ℕ → Bool) (i : ℕ × ℕ × Bool) : 0 ≤ wP U i := by
  unfold wP; split_ifs <;> positivity

private lemma MP_ge_nine {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    (i : ℕ × ℕ × Bool) (hu : U i.1 = true) : 9 ≤ MP i := by
  have hp3 : 3 ≤ i.1 := (hU i.1 hu).2
  unfold MP
  have hb : 3 ≤ (if i.2.2 then i.1 + 1 else i.1) := by split_ifs <;> omega
  calc 9 = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ (2 * i.2.1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ (if i.2.2 then i.1 + 1 else i.1) ^ (2 * i.2.1 + 2) := Nat.pow_le_pow_left hb _

/-! ### Part 7: Finite Euler products, majorant convergence, and local log expansion -/

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have htg : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hag htg ht0 (ha0.trans hag)

private lemma hPref_tsum {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    (N : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => hAbsPref U N n * ((n : ℝ) ^ ((-σ) : ℝ))) ∧
    (∑' n : ℕ, hAbsPref U N n * ((n : ℝ) ^ ((-σ) : ℝ))) ≤
      ∏ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true), (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ ^ 2 ∧
    (∑' n : ℕ, (Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))) =
      ∏ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true),
        ((1 - (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) * (1 + ((p : ℝ) ^ ((-σ) : ℝ))))⁻¹ := by
  have hσ0 : 0 < σ := by linarith
  induction N with
  | zero =>
      have hsum1 : Summable (fun n : ℕ => (if n = 1 then (1 : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) :=
        summable_of_ne_finset_zero (s := {1}) fun n hn => by
          have hne : n ≠ 1 := fun h => hn (Finset.mem_singleton.mpr h)
          simp [hne]
      have ht1 : (∑' n : ℕ, (if n = 1 then (1 : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) = 1 := by
        rw [tsum_eq_single 1 (fun n hn => by simp [hn])]; simp
      have h0A : ∀ n : ℕ, hAbsPref U 0 n = if n = 1 then (1 : ℝ) else 0 := fun _ => rfl
      have h0H : ∀ n : ℕ, hPref U 0 n = if n = 1 then (1 : ℤ) else 0 := fun _ => rfl
      refine ⟨hsum1, ?_, ?_⟩
      · simp_rw [h0A]; rw [ht1]; simp
      · simp_rw [h0H]
        have ht2 : (∑' n : ℕ, (Int.cast (if n = 1 then (1 : ℤ) else 0) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))) = 1 := by
          rw [tsum_eq_single 1 (fun n hn => by simp [hn])]; simp
        rw [ht2]; simp
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      by_cases hu : U (k + 1) = true
      · have hp3 : 3 ≤ k + 1 := (hU (k + 1) hu).2
        have hflt : (Finset.Icc 1 (k + 1)).filter (fun p => U p = true) =
            insert (k + 1) ((Finset.Icc 1 k).filter (fun p => U p = true)) := by
          rw [hIcc, Finset.filter_insert]; simp only [hu, ↓reduceIte]
        have hnotmem : k + 1 ∉ (Finset.Icc 1 k).filter (fun p => U p = true) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hloc := tsum_localH hp3 hσ0
        have hloc_abs_sum : Summable (fun n : ℕ => localH_abs (k + 1) n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
          have h1 := tsum_localF1 hp3 hσ0
          have h2 := tsum_localF2 hp3 hσ0
          have hc := tsum_dirMulR (f := fun m => |(localF1 (k + 1) m : ℝ)|) (g := fun m => |(localF2 (k + 1) m : ℝ)|)
            hσ0 (by unfold localF1; simp) (by unfold localF2; simp)
            (h1.1.congr fun m => by rw [abs_abs]) (h2.1.congr fun m => by rw [abs_abs])
          exact hc.1.congr fun n => by
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]; rfl
        have hloc_abs_le : (∑' n : ℕ, localH_abs (k + 1) n * ((n : ℝ) ^ ((-σ) : ℝ))) ≤
            (1 - (((k + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)))⁻¹ ^ 2 := by
          have h1 := tsum_localF1 hp3 hσ0
          have h2 := tsum_localF2 hp3 hσ0
          have hc := tsum_dirMulR (f := fun m => |(localF1 (k + 1) m : ℝ)|) (g := fun m => |(localF2 (k + 1) m : ℝ)|)
            hσ0 (by unfold localF1; simp) (by unfold localF2; simp)
            (h1.1.congr fun m => by rw [abs_abs]) (h2.1.congr fun m => by rw [abs_abs])
          change (∑' n : ℕ, dirMulR (fun m => |(localF1 (k + 1) m : ℝ)|) (fun m => |(localF2 (k + 1) m : ℝ)|) n * ((n : ℝ) ^ ((-σ) : ℝ))) ≤ _
          rw [hc.2]
          have h1eq : (∑' a : ℕ, |(localF1 (k + 1) a : ℝ)| * ((a : ℝ) ^ ((-σ) : ℝ))) =
              (1 - (((k + 1 + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)))⁻¹ := by
            rw [← h1.2]; congr 1; ext a; unfold localF1; split_ifs <;> simp
          rw [h1eq, h2.2.1, sq]
          have hq1 : (((k + 1 + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)) ≤ (((k + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σ)
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1)) hσ0.le)
          have hp1 : (((k + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)) < 1 := by
            rw [Real.rpow_neg (by positivity)]
            exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < k + 1)) hσ0)
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) (by positivity)
        have hconv_abs := tsum_dirMulR (f := hAbsPref U k) (g := localH_abs (k + 1))
          hσ0 (hAbsPref_zero U k) (by unfold localH_abs dirMulR; simp)
          (ih.1.congr fun n => by rw [abs_of_nonneg (hAbsPref_nonneg U k n)])
          (hloc_abs_sum.congr fun n => by rw [abs_of_nonneg (localH_abs_nonneg (k + 1) n)])
        have hsum_abs_next : Summable (fun n : ℕ => hAbsPref U (k + 1) n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
          refine hconv_abs.1.congr fun n => ?_
          have hEq : hAbsPref U (k + 1) n = dirMulR (hAbsPref U k) (localH_abs (k + 1)) n := by
            rw [hAbsPref_succ]; simp only [hu, ↓reduceIte]
          have hnn : 0 ≤ dirMulR (hAbsPref U k) (localH_abs (k + 1)) n := by
            unfold dirMulR
            exact Finset.sum_nonneg fun d _ => mul_nonneg (hAbsPref_nonneg U k d)
              (localH_abs_nonneg (k + 1) (n / d))
          rw [hEq, abs_of_nonneg hnn]
        have hpref_abs_sum : Summable (fun n : ℕ => |(Int.cast (hPref U k n) : ℝ)| * ((n : ℝ) ^ ((-σ) : ℝ))) :=
          Summable.of_nonneg_of_le (fun n => by positivity)
            (fun n => mul_le_mul_of_nonneg_right (hPref_abs_le U k n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            ih.1
        have hconv_h := tsum_dirMulR (f := fun m => (Int.cast (hPref U k m) : ℝ)) (g := fun m => (Int.cast (localH (k + 1) m) : ℝ))
          hσ0 (by simp [hPref_zero U k]) (by unfold localH; exact_mod_cast dirMul_zero _ _)
          hpref_abs_sum hloc.1
        refine ⟨hsum_abs_next, ?_, ?_⟩
        · have hEq : ∀ n, hAbsPref U (k + 1) n = dirMulR (hAbsPref U k) (localH_abs (k + 1)) n := fun n => by
            rw [hAbsPref_succ]; simp only [hu, ↓reduceIte]
          simp_rw [hEq]
          rw [hconv_abs.2, hflt, Finset.prod_insert hnotmem, mul_comm]
          have hnn1 : 0 ≤ ∑' n, hAbsPref U k n * ((n : ℝ) ^ ((-σ) : ℝ)) :=
            tsum_nonneg fun n => mul_nonneg (hAbsPref_nonneg U k n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact mul_le_mul hloc_abs_le ih.2.1 hnn1 (by positivity)
        · have hEq : ∀ n, (Int.cast (hPref U (k + 1) n) : ℝ) =
              dirMulR (fun m => (Int.cast (hPref U k m) : ℝ)) (fun m => (Int.cast (localH (k + 1) m) : ℝ)) n := fun n => by
            rw [hPref_succ]; simp only [hu, ↓reduceIte]; unfold dirMul dirMulR; push_cast; rfl
          simp_rw [hEq]
          rw [hconv_h.2, ih.2.2, hloc.2.2, hflt, Finset.prod_insert hnotmem, mul_comm]
      · have hflt : (Finset.Icc 1 (k + 1)).filter (fun p => U p = true) =
            (Finset.Icc 1 k).filter (fun p => U p = true) := by
          rw [hIcc, Finset.filter_insert]; simp [hu]
        have hEqA : ∀ n, hAbsPref U (k + 1) n = hAbsPref U k n := fun n => by
          rw [hAbsPref_succ]; simp [hu]
        have hEqH : ∀ n, hPref U (k + 1) n = hPref U k n := fun n => by
          rw [hPref_succ]; simp [hu]
        simp_rw [hEqA, hEqH, hflt]
        exact ih

private lemma hAbs_summable {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
  have hsum_p : Summable (fun k : ℕ => (((k + 3 : ℕ) : ℝ) ^ ((-σ) : ℝ))) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr hσ
    exact (hp.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun k => k + 3))).congr fun k => by
      dsimp only [Function.comp_apply]; rw [one_div, ← Real.rpow_neg (by positivity)]
  have hprod_bd : ∀ N : ℕ,
      ∏ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true), (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ ^ 2 ≤
        Real.exp (4 * ∑' k : ℕ, (((k + 3 : ℕ) : ℝ) ^ ((-σ) : ℝ))) := by
    intro N
    have hfac : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true),
        (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ ^ 2 ≤ Real.exp (4 * ((p : ℝ) ^ ((-σ) : ℝ))) := by
      intro p hp
      have hp3 : 3 ≤ p := (hU p (Finset.mem_filter.mp hp).2).2
      set q := ((p : ℝ) ^ ((-σ) : ℝ))
      have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
      have hq_half : q ≤ 1 / 2 := by
        dsimp only [q]
        rw [Real.rpow_neg (by positivity)]
        have hge2 : (2 : ℝ) ≤ ((p : ℝ) ^ (σ : ℝ)) := by
          calc (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
            _ = ((p : ℝ) ^ (1 : ℝ)) := (Real.rpow_one _).symm
            _ ≤ ((p : ℝ) ^ (σ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) hσ.le
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have h1 : (1 - q)⁻¹ ≤ Real.exp (2 * q) := by
        have hexp : 1 + 2 * q ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]
        have hinv : (1 - q)⁻¹ ≤ 1 + 2 * q := by
          rw [inv_le_comm₀ (by linarith) (by positivity)]
          have : (1 - q) * (1 + 2 * q) = 1 + q * (1 - 2 * q) := by ring
          have : 0 ≤ q * (1 - 2 * q) := mul_nonneg hq0 (by linarith)
          rw [← one_div, div_le_iff₀ (by positivity)]
          nlinarith
        exact hinv.trans hexp
      calc (1 - q)⁻¹ ^ 2 ≤ (Real.exp (2 * q)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h1 2
        _ = Real.exp (4 * q) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hprod1 : ∏ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true), (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ ^ 2 ≤
        ∏ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true), Real.exp (4 * ((p : ℝ) ^ ((-σ) : ℝ))) :=
      finset_prod_le_prod_real _ (fun _ _ => sq_nonneg _) hfac
    refine hprod1.trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsub : (Finset.Icc 1 N).filter (fun p => U p = true) ⊆ Finset.Icc 3 (N + 3) := fun p hp => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp3 := (hU p (Finset.mem_filter.mp hp).2).2
      exact Finset.mem_Icc.mpr ⟨hp3, by omega⟩
    have hs1 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true), ((p : ℝ) ^ ((-σ) : ℝ)) ≤
        ∑ p ∈ Finset.Icc 3 (N + 3), ((p : ℝ) ^ ((-σ) : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hs2 : ∑ p ∈ Finset.Icc 3 (N + 3), ((p : ℝ) ^ ((-σ) : ℝ)) =
        ∑ k ∈ Finset.range (N + 1), (((k + 3 : ℕ) : ℝ) ^ ((-σ) : ℝ)) := by
      apply Finset.sum_bij (fun p _ => p - 3)
      · intro p hp; simp only [Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega
      · intro a ha b hb eq; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro p hp; simp only [Finset.mem_Icc] at hp; rw [Nat.sub_add_cancel hp.1]
    rw [hs2] at hs1
    exact hs1.trans (hsum_p.sum_le_tsum (Finset.range (N + 1)) fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine summable_of_sum_le (fun n => mul_nonneg (hAbsPref_nonneg U n n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (c := Real.exp (4 * ∑' k : ℕ, (((k + 3 : ℕ) : ℝ) ^ ((-σ) : ℝ)))) fun s => ?_
  set N := s.sup id
  have hle : ∀ n ∈ s, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) ≤ hAbsPref U N n * ((n : ℝ) ^ ((-σ) : ℝ)) := by
    intro n hn
    have hnN : n ≤ N := Finset.le_sup (f := id) hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp [hAbs, hAbsPref_zero]
    · rw [hAbsPref_stab hU hn1 hnN]; rfl
  have hts := hPref_tsum hU N hσ
  calc ∑ n ∈ s, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))
      ≤ ∑ n ∈ s, hAbsPref U N n * ((n : ℝ) ^ ((-σ) : ℝ)) := Finset.sum_le_sum hle
    _ ≤ ∑' n : ℕ, hAbsPref U N n * ((n : ℝ) ^ ((-σ) : ℝ)) :=
        hts.1.sum_le_tsum s fun n _ => mul_nonneg (hAbsPref_nonneg U N n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ∏ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true), (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ ^ 2 := hts.2.1
    _ ≤ Real.exp (4 * ∑' k : ℕ, (((k + 3 : ℕ) : ℝ) ^ ((-σ) : ℝ))) := hprod_bd N

private lemma log_local_factor_eq {p : ℕ} {σ : ℝ} (hp3 : 3 ≤ p) (hσ0 : 0 < σ) :
    ((1 - (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) * (1 + ((p : ℝ) ^ ((-σ) : ℝ))))⁻¹ =
    Real.exp ((∑' m : ℕ, ((((((p + 1) ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) +
        (((p ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 2 : ℕ) : ℝ))) +
      (∑' m : ℕ, ((((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
        (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)))) := by
  set q1 : ℝ := (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))
  set q2 : ℝ := ((p : ℝ) ^ ((-σ) : ℝ))
  have hq1_pos : 0 < q1 := Real.rpow_pos_of_pos (by positivity) _
  have hq2_pos : 0 < q2 := Real.rpow_pos_of_pos (by positivity) _
  have hq1_lt : q1 < 1 := by
    dsimp only [q1]; rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p + 1)) hσ0)
  have hq2_lt : q2 < 1 := by
    dsimp only [q2]; rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p)) hσ0)
  have hs1 : HasSum (fun k : ℕ => q1 ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - q1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (x := q1) (by rw [abs_of_pos hq1_pos]; exact hq1_lt)
  have hs2 : HasSum (fun k : ℕ => (-q2) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 + q2)) := by
    simpa [sub_neg_eq_add, Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (x := -q2) (by rw [abs_neg, abs_of_pos hq2_pos]; exact hq2_lt)
  have hsum_k : HasSum (fun k : ℕ => (q1 ^ (k + 1) + (-q2) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ))
      (-Real.log (1 - q1) + -Real.log (1 + q2)) := by
    simpa [add_div] using hs1.add hs2
  have hpow1 : ∀ r : ℕ, ((((p + 1) ^ r : ℕ) : ℝ) ^ ((-σ) : ℝ)) = q1 ^ r := fun r => by
    dsimp only [q1]
    rw [Nat.cast_pow, ← Real.rpow_natCast ((p + 1 : ℕ) : ℝ) r, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) r, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hpow2 : ∀ r : ℕ, (((p ^ r : ℕ) : ℝ) ^ ((-σ) : ℝ)) = q2 ^ r := fun r => by
    dsimp only [q2]
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (((p : ℝ) ^ ((-σ) : ℝ))) r, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hsum_even_m : Summable (fun m : ℕ => (q1 ^ (2 * m + 2) + q2 ^ (2 * m + 2)) / ((2 * m + 2 : ℕ) : ℝ)) := by
    have h := hsum_k.summable.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun m => 2 * m + 1))
    refine h.congr fun m => ?_
    dsimp only [Function.comp_apply]
    have hne : (-q2) ^ (2 * m + 1 + 1) = q2 ^ (2 * m + 2) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Even.neg_pow ⟨m + 1, by omega⟩]
    rw [hne]
  have hsum_odd_m : Summable (fun m : ℕ => (q1 ^ (2 * m + 1) - q2 ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ)) := by
    have h := hsum_k.summable.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun m => 2 * m))
    refine h.congr fun m => ?_
    dsimp only [Function.comp_apply]
    have hno : (-q2) ^ (2 * m + 1) = -(q2 ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ q2
    rw [hno, sub_eq_add_neg]
  have hsplit_eo : -Real.log (1 - q1) + -Real.log (1 + q2) =
      (∑' m : ℕ, (q1 ^ (2 * m + 2) + q2 ^ (2 * m + 2)) / ((2 * m + 2 : ℕ) : ℝ)) +
      (∑' m : ℕ, (q1 ^ (2 * m + 1) - q2 ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ)) := by
    rw [← hsum_k.tsum_eq, ← hsum_even_m.tsum_add hsum_odd_m]
    have hpart : ∀ K : ℕ,
        ∑ m ∈ Finset.range K, ((q1 ^ (2 * m + 2) + q2 ^ (2 * m + 2)) / ((2 * m + 2 : ℕ) : ℝ) +
          (q1 ^ (2 * m + 1) - q2 ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (2 * K), (q1 ^ (k + 1) + (-q2) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
          have hno : (-q2) ^ (2 * K + 1) = -(q2 ^ (2 * K + 1)) := Odd.neg_pow ⟨K, rfl⟩ q2
          have hne : (-q2) ^ (2 * K + 1 + 1) = q2 ^ (2 * K + 2) := by
            rw [show 2 * K + 1 + 1 = 2 * (K + 1) by omega, Even.neg_pow ⟨K + 1, by omega⟩]
          rw [hno, hne]; ring
    have ht1 := (hsum_even_m.add hsum_odd_m).hasSum.tendsto_sum_nat
    have ht2 := hsum_k.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (g := fun K : ℕ => 2 * K) (fun K => by dsimp only [id]; omega) Filter.tendsto_id)
    have ht1' : Filter.Tendsto (fun K => ∑ k ∈ Finset.range (2 * K), (q1 ^ (k + 1) + (-q2) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (∑' m : ℕ, ((q1 ^ (2 * m + 2) + q2 ^ (2 * m + 2)) / ((2 * m + 2 : ℕ) : ℝ) +
          (q1 ^ (2 * m + 1) - q2 ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ)))) :=
      ht1.congr hpart
    rw [hsum_k.tsum_eq]
    exact tendsto_nhds_unique ht2 ht1'
  simp_rw [hpow1, hpow2]
  rw [← hsplit_eo, show -Real.log (1 - q1) + -Real.log (1 + q2) = -(Real.log (1 - q1) + Real.log (1 + q2)) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith)]

private lemma log_pow_le (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ M : ℕ, 1 ≤ M → (Real.log (M : ℝ)) ^ k ≤ Ck * ((M : ℝ) ^ (η : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun M hM => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hM) hη.le
  · set α : ℝ := η / (k : ℝ)
    have hα : 0 < α := div_pos hη (by exact_mod_cast hk)
    refine ⟨(1 / α) ^ k, by positivity, fun M hM => ?_⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have h1 : Real.log (M : ℝ) ≤ (1 / α) * ((M : ℝ) ^ (α : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMpos α)
      rw [Real.log_rpow hMpos] at h
      rw [one_div_mul_eq_div, le_div_iff₀ hα]
      linarith
    calc (Real.log (M : ℝ)) ^ k ≤ ((1 / α) * ((M : ℝ) ^ (α : ℝ))) ^ k :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hM)) h1 k
      _ = (1 / α) ^ k * (((M : ℝ) ^ (α : ℝ))) ^ k := mul_pow _ _ k
      _ = (1 / α) ^ k * ((M : ℝ) ^ (η : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast (((M : ℝ) ^ (α : ℝ))) k, ← Real.rpow_mul hMpos.le]
          congr 1; dsimp only [α]; field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne']

/-! ### Part 8: Holomorphy of G, N, and P; abscissa of convergence σ0 -/

private lemma GFun_differentiableOn {U : ℕ → Bool} {θ C : ℝ} (hθ0 : 0 < θ) (hC0 : 0 < C)
    (hE_bd : ∀ x : ℕ, 1 ≤ x → |EFun U x| ≤ C * ((x : ℝ) ^ (θ : ℝ))) :
    DifferentiableOn ℂ (GFun U) {s : ℂ | θ < s.re} := by
  intro z hz
  have hre : θ < z.re := hz
  set r : ℝ := (z.re - θ) / 2
  have hr : 0 < r := by positivity
  have hsum_u : Summable (fun n : ℕ => if 1 ≤ n then C * (‖z‖ + r) * ((n : ℝ) ^ ((-1 - r) : ℝ)) else 0) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + r)) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + r)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) (hp.mul_left (C * (‖z‖ + r)))
    split_ifs with hn
    · rw [one_div, ← Real.rpow_neg (by positivity), show -(1 + r) = -1 - r by ring]
    · positivity
  have hdiff_ball : DifferentiableOn ℂ (GFun U) (Metric.ball z r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_u
      (fun n => by
        split_ifs
        · exact (((differentiable_expNeg n).sub (differentiable_expNeg (n + 1))).const_mul _).differentiableOn
        · exact differentiableOn_const 0)
      Metric.isOpen_ball fun n w hw => ?_
    split_ifs with hn
    · have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hw_re : θ + r ≤ w.re := by
        have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hdist)).1
        dsimp only [r] at this ⊢; linarith
      have hw_norm : ‖w‖ ≤ ‖z‖ + r := by
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (w - z) z
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hE_bd n hn
      have h2 := norm_expNeg_sub_le (s := w) hn (by linarith)
      have h3 : ((n : ℝ) ^ (θ : ℝ)) * ((n : ℝ) ^ ((-w.re - 1) : ℝ)) = ((n : ℝ) ^ ((θ - w.re - 1) : ℝ)) := by
        rw [← Real.rpow_add (by exact_mod_cast hn)]; congr 1; ring
      have h4 : ((n : ℝ) ^ ((θ - w.re - 1) : ℝ)) ≤ ((n : ℝ) ^ ((-1 - r) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      calc |EFun U n| * ‖expNeg n w - expNeg (n + 1) w‖
          ≤ (C * ((n : ℝ) ^ (θ : ℝ))) * (‖w‖ * ((n : ℝ) ^ ((-w.re - 1) : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C * ‖w‖ * (((n : ℝ) ^ (θ : ℝ)) * ((n : ℝ) ^ ((-w.re - 1) : ℝ))) := by ring
        _ ≤ C * (‖z‖ + r) * ((n : ℝ) ^ ((-1 - r) : ℝ)) := by
            rw [h3]; exact mul_le_mul (mul_le_mul_of_nonneg_left hw_norm hC0.le) h4 (by positivity) (by positivity)
    · simp
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma N_summable_norm {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    Summable (fun pm : ℕ × ℕ => if U pm.1 = true then R * ((pm.1 : ℝ) ^ ((-(((2 * pm.2 + 1 : ℕ) : ℝ) * δ) - 1) : ℝ)) else 0) := by
  rw [summable_prod_of_nonneg (fun pm => by split_ifs <;> positivity)]
  have hq_lt : ∀ p : ℕ, 3 ≤ p → ((p : ℝ) ^ ((-(2 * δ)) : ℝ)) < 1 := fun p hp => by
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p)) (by linarith))
  have hrow : ∀ p : ℕ, Summable (fun m : ℕ => if U p = true then R * ((p : ℝ) ^ ((-(((2 * m + 1 : ℕ) : ℝ) * δ) - 1) : ℝ)) else 0) := by
    intro p
    by_cases hu : U p = true
    · simp only [hu, ↓reduceIte]
      have hp3 : 3 ≤ p := (hU p hu).2
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hgeom := (summable_geometric_of_lt_one (Real.rpow_nonneg hppos.le _) (hq_lt p hp3)).mul_left
        (R * ((p : ℝ) ^ ((-δ - 1) : ℝ)))
      refine hgeom.congr fun m => ?_
      rw [← Real.rpow_natCast (((p : ℝ) ^ ((-(2 * δ)) : ℝ))) m, ← Real.rpow_mul hppos.le,
        mul_assoc, ← Real.rpow_add hppos]
      congr 2; push_cast; ring
    · have h0 : (fun m : ℕ => if U p = true then R * ((p : ℝ) ^ ((-(((2 * m + 1 : ℕ) : ℝ) * δ) - 1) : ℝ)) else 0) = fun _ => 0 := by
        ext m; simp [hu]
      rw [h0]; exact summable_zero
  refine ⟨hrow, ?_⟩
  have hp_sum : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ (1 + δ)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)
  have h3lt : ((3 : ℝ) ^ ((-(2 * δ)) : ℝ)) < 1 := hq_lt 3 le_rfl
  have hdom := hp_sum.mul_left (R * (1 - ((3 : ℝ) ^ ((-(2 * δ)) : ℝ)))⁻¹)
  refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun m => by split_ifs <;> positivity) (fun p => ?_) hdom
  by_cases hu : U p = true
  · simp only [hu, ↓reduceIte]
    have hp3 : 3 ≤ p := (hU p hu).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have heq : ∀ m : ℕ, R * ((p : ℝ) ^ ((-(((2 * m + 1 : ℕ) : ℝ) * δ) - 1) : ℝ)) =
        (R * ((p : ℝ) ^ ((-δ - 1) : ℝ))) * (((p : ℝ) ^ ((-(2 * δ)) : ℝ))) ^ m := fun m => by
      rw [← Real.rpow_natCast (((p : ℝ) ^ ((-(2 * δ)) : ℝ))) m, ← Real.rpow_mul hppos.le,
        mul_assoc, ← Real.rpow_add hppos]
      congr 2; push_cast; ring
    simp_rw [heq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hppos.le _) (hq_lt p hp3),
      one_div, ← Real.rpow_neg hppos.le, show -(1 + δ) = -δ - 1 by ring]
    have hq3 : ((p : ℝ) ^ ((-(2 * δ)) : ℝ)) ≤ ((3 : ℝ) ^ ((-(2 * δ)) : ℝ)) := by
      rw [Real.rpow_neg hppos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp3) (by linarith))
    have hinv : (1 - ((p : ℝ) ^ ((-(2 * δ)) : ℝ)))⁻¹ ≤ (1 - ((3 : ℝ) ^ ((-(2 * δ)) : ℝ)))⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    calc R * ((p : ℝ) ^ ((-δ - 1) : ℝ)) * (1 - ((p : ℝ) ^ ((-(2 * δ)) : ℝ)))⁻¹
        ≤ R * ((p : ℝ) ^ ((-δ - 1) : ℝ)) * (1 - ((3 : ℝ) ^ ((-(2 * δ)) : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = R * (1 - ((3 : ℝ) ^ ((-(2 * δ)) : ℝ)))⁻¹ * ((p : ℝ) ^ ((-δ - 1) : ℝ)) := by ring
  · have h0 : (fun m : ℕ => if U p = true then R * ((p : ℝ) ^ ((-(((2 * m + 1 : ℕ) : ℝ) * δ) - 1) : ℝ)) else 0) = fun _ => 0 := by
      ext m; simp [hu]
    rw [h0, tsum_zero]; positivity

private lemma Nf_differentiableOn {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p) :
    DifferentiableOn ℂ (Nf U) {s : ℂ | 0 < s.re} := by
  intro z hz
  have hre : 0 < z.re := hz
  set r : ℝ := z.re / 2
  have hr : 0 < r := by positivity
  have hdiff_ball : DifferentiableOn ℂ (Nf U) (Metric.ball z r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (N_summable_norm hU hr (by positivity : 0 ≤ ‖z‖ + r))
      (fun pm => by
        unfold Nterm; split_ifs
        · exact (((differentiable_expNeg _).sub (differentiable_expNeg _)).div_const _).differentiableOn
        · exact differentiableOn_const 0)
      Metric.isOpen_ball fun pm w hw => ?_
    unfold Nterm
    split_ifs with hu
    · have hp3 : 3 ≤ pm.1 := (hU pm.1 hu).2
      have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hw_re : r ≤ w.re := by
        have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hdist)).1
        dsimp only [r] at this ⊢; linarith
      have hw_norm : ‖w‖ ≤ ‖z‖ + r := by
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (w - z) z
        linarith
      have hbd := norm_expNeg_odd_sub_le (m := pm.2) hp3 (by linarith)
      have hmon : ((pm.1 : ℝ) ^ ((-(((2 * pm.2 + 1 : ℕ) : ℝ) * w.re) - 1) : ℝ)) ≤
          ((pm.1 : ℝ) ^ ((-(((2 * pm.2 + 1 : ℕ) : ℝ) * r) - 1) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ pm.1))
          (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * pm.2 + 1)])
      exact hbd.trans (mul_le_mul hw_norm hmon (by positivity) (by positivity))
    · simp
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma Nf_im_eq_zero {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {σ : ℝ} (hσ : 0 < σ) : (Nf U (σ : ℂ)).im = 0 := by
  have hsum : Summable (fun pm : ℕ × ℕ => Nterm U pm (σ : ℂ)) := by
    refine Summable.of_norm_bounded (N_summable_norm hU hσ (by positivity : 0 ≤ σ)) fun pm => ?_
    unfold Nterm; split_ifs with hu
    · have hp3 : 3 ≤ pm.1 := (hU pm.1 hu).2
      have hc := norm_expNeg_odd_sub_le (m := pm.2) hp3 (s := (σ : ℂ)) (by simpa using hσ.le)
      simpa [Complex.norm_real, Real.norm_of_nonneg hσ.le] using hc
    · simp
  change Complex.imCLM (∑' pm : ℕ × ℕ, Nterm U pm (σ : ℂ)) = 0
  rw [(Complex.imCLM.hasSum hsum.hasSum).tsum_eq.symm]
  have h0 : (fun pm : ℕ × ℕ => Complex.imCLM (Nterm U pm (σ : ℂ))) = fun _ => 0 := by
    ext pm
    unfold Nterm; dsimp only [Complex.imCLM_apply]
    split_ifs with hu
    · have hp3 : 3 ≤ pm.1 := (hU pm.1 hu).2
      rw [expNeg_ofReal (Nat.one_le_pow _ _ (by omega)), expNeg_ofReal (Nat.one_le_pow _ _ (by omega)),
        ← Complex.ofReal_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    · simp
  rw [h0, tsum_zero]

private lemma convSet_half {U : ℕ → Bool} (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {σ : ℝ} (hσ : 1 / 2 < σ) : σ ∈ convSet U := by
  refine ⟨by linarith, ?_⟩
  rw [summable_prod_of_nonneg (fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  have hq_lt : ∀ p : ℕ, 3 ≤ p → ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) < 1 := fun p hp => by
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p)) (by linarith))
  have hrow : ∀ p : ℕ, Summable (fun mb : ℕ × Bool => wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ))) := by
    intro p
    by_cases hu : U p = true
    · have hp3 : 3 ≤ p := (hU p hu).2
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [summable_prod_of_nonneg (fun mb => mul_nonneg (wP_nonneg U (p, mb)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
      refine ⟨fun m => (hasSum_fintype _).summable, ?_⟩
      have hdom := (summable_geometric_of_lt_one (Real.rpow_nonneg hppos.le _) (hq_lt p hp3)).mul_left
        (2 * ((p : ℝ) ^ ((-(2 * σ)) : ℝ)))
      refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun _ => mul_nonneg (wP_nonneg U _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (fun m => ?_) hdom
      rw [tsum_fintype, Fintype.sum_bool]
      have hle_b : ∀ b : Bool, wP U (p, m, b) * ((MP (p, m, b) : ℝ) ^ ((-σ) : ℝ)) ≤
          ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) * (((p : ℝ) ^ ((-(2 * σ)) : ℝ))) ^ m := by
        intro b
        unfold wP MP
        simp only [hu, ↓reduceIte]
        have hw1 : (1 : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * m + 2)
        have hpow_le : ((((if b then p + 1 else p : ℕ) ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) ≤
            (((p ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σ)
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_le_pow_left (by split_ifs <;> omega) _) (by linarith))
        have hpow_eq : (((p ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) =
            ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) * (((p : ℝ) ^ ((-(2 * σ)) : ℝ))) ^ m := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (2 * m + 2), ← Real.rpow_mul hppos.le,
            ← Real.rpow_natCast (((p : ℝ) ^ ((-(2 * σ)) : ℝ))) m, ← Real.rpow_mul hppos.le,
            ← Real.rpow_add hppos]
          congr 1; push_cast; ring
        rw [← hpow_eq]
        exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hw1).trans hpow_le
      linarith [hle_b true, hle_b false]
    · refine summable_zero.congr fun mb => ?_; unfold wP; simp [hu]
  refine ⟨hrow, ?_⟩
  have hp_sum : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ (2 * σ)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ)
  have h3lt : ((3 : ℝ) ^ ((-(2 * σ)) : ℝ)) < 1 := hq_lt 3 le_rfl
  have hdom := hp_sum.mul_left (2 * (1 - ((3 : ℝ) ^ ((-(2 * σ)) : ℝ)))⁻¹)
  refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun _ => mul_nonneg (wP_nonneg U _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun p => ?_) hdom
  by_cases hu : U p = true
  · have hp3 : 3 ≤ p := (hU p hu).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have htsum_eq := (hrow p).tsum_prod' (fun m => (hasSum_fintype _).summable)
    rw [htsum_eq]
    have hdom_m := (summable_geometric_of_lt_one (Real.rpow_nonneg hppos.le _) (hq_lt p hp3)).mul_left
      (2 * ((p : ℝ) ^ ((-(2 * σ)) : ℝ)))
    have hsum_m : Summable (fun m : ℕ => ∑' b : Bool, wP U (p, m, b) * ((MP (p, m, b) : ℝ) ^ ((-σ) : ℝ))) :=
      ((summable_prod_of_nonneg (fun mb => mul_nonneg (wP_nonneg U (p, mb)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))).mp (hrow p)).2
    have hle_m : ∀ m : ℕ, (∑' b : Bool, wP U (p, m, b) * ((MP (p, m, b) : ℝ) ^ ((-σ) : ℝ))) ≤
        2 * ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) * (((p : ℝ) ^ ((-(2 * σ)) : ℝ))) ^ m := by
      intro m
      rw [tsum_fintype, Fintype.sum_bool]
      have hle_b : ∀ b : Bool, wP U (p, m, b) * ((MP (p, m, b) : ℝ) ^ ((-σ) : ℝ)) ≤
          ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) * (((p : ℝ) ^ ((-(2 * σ)) : ℝ))) ^ m := by
        intro b
        unfold wP MP; simp only [hu, ↓reduceIte]
        have hw1 : (1 : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * m + 2)
        have hpow_le : ((((if b then p + 1 else p : ℕ) ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) ≤
            (((p ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σ)
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_le_pow_left (by split_ifs <;> omega) _) (by linarith))
        have hpow_eq : (((p ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) =
            ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) * (((p : ℝ) ^ ((-(2 * σ)) : ℝ))) ^ m := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (2 * m + 2), ← Real.rpow_mul hppos.le,
            ← Real.rpow_natCast (((p : ℝ) ^ ((-(2 * σ)) : ℝ))) m, ← Real.rpow_mul hppos.le,
            ← Real.rpow_add hppos]
          congr 1; push_cast; ring
        rw [← hpow_eq]
        exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hw1).trans hpow_le
      linarith [hle_b true, hle_b false]
    refine (hsum_m.tsum_le_tsum hle_m hdom_m).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hppos.le _) (hq_lt p hp3),
      one_div, ← Real.rpow_neg hppos.le]
    have hq3 : ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) ≤ ((3 : ℝ) ^ ((-(2 * σ)) : ℝ)) := by
      rw [Real.rpow_neg hppos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp3) (by linarith))
    have hinv : (1 - ((p : ℝ) ^ ((-(2 * σ)) : ℝ)))⁻¹ ≤ (1 - ((3 : ℝ) ^ ((-(2 * σ)) : ℝ)))⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    calc 2 * ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) * (1 - ((p : ℝ) ^ ((-(2 * σ)) : ℝ)))⁻¹
        ≤ 2 * ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) * (1 - ((3 : ℝ) ^ ((-(2 * σ)) : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * (1 - ((3 : ℝ) ^ ((-(2 * σ)) : ℝ)))⁻¹ * ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) := by ring
  · have h0 : (fun mb : ℕ × Bool => wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ))) = fun _ => 0 := by
      ext mb; unfold wP; simp [hu]
    rw [h0, tsum_zero]; positivity

private lemma convSet_ge_quarter {U : ℕ → Bool}
    (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    (hM : ∀ M : ℝ, ∃ x : ℕ, 2 ≤ x ∧
      M * Real.sqrt (x : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 x).filter (fun p : ℕ => U p = true), Real.log (p : ℝ))
    {σ : ℝ} (hσ : σ ∈ convSet U) : (1 / 4 : ℝ) ≤ σ := by
  by_contra hlt; push Not at hlt
  have hσ0 : 0 < σ := hσ.1
  have hsum := hσ.2
  set ε : ℝ := 1 / 2 - 2 * σ
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hlog_le : ∀ x : ℕ, 2 ≤ x → Real.log (x : ℝ) ≤ (1 / ε) * ((x : ℝ) ^ (ε : ℝ)) := by
    intro x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have h1 : Real.log (((x : ℝ) ^ (ε : ℝ))) ≤ ((x : ℝ) ^ (ε : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)
    rw [Real.log_rpow hxpos] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith
  set S : ℝ := ∑' i : ℕ × ℕ × Bool, wP U i * ((MP i : ℝ) ^ ((-σ) : ℝ))
  have hS_nn : 0 ≤ S := tsum_nonneg fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨x, hx2, hxM⟩ := hM ((2 * (S + 1)) / ε)
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  let F : Finset (ℕ × ℕ × Bool) := ((Finset.Icc 1 x).filter (fun p => U p = true)).image (fun p => (p, 0, false))
  have hsum_F_le : ∑ i ∈ F, wP U i * ((MP i : ℝ) ^ ((-σ) : ℝ)) ≤ S :=
    hsum.sum_le_tsum F fun i _ => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsum_F_eq : ∑ i ∈ F, wP U i * ((MP i : ℝ) ^ ((-σ) : ℝ)) =
      (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 x).filter (fun p => U p = true), ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) := by
    dsimp only [F]
    rw [Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hu : U p = true := (Finset.mem_filter.mp hp).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := (hU p hu).2; omega : 0 < p)
    unfold wP MP
    simp only [hu, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, Nat.cast_ofNat]
    congr 1
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hppos.le]
    congr 1; push_cast; ring
  have hsum_p_ge : (S + 1) ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 x).filter (fun p => U p = true), ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) := by
    have hterm : ∀ p ∈ (Finset.Icc 1 x).filter (fun p => U p = true),
        ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) / Real.log (x : ℝ) * Real.log (p : ℝ) ≤ ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) := by
      intro p hp
      have hpx : p ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := (hU p (Finset.mem_filter.mp hp).2).2; omega : 0 < p)
      have h1 : Real.log (p : ℝ) / Real.log (x : ℝ) ≤ 1 :=
        (div_le_one hlogx_pos).mpr (Real.log_le_log hppos (by exact_mod_cast hpx))
      have h2 : ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) ≤ ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) := by
        rw [Real.rpow_neg hxpos.le, Real.rpow_neg hppos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hppos _)
          (Real.rpow_le_rpow hppos.le (by exact_mod_cast hpx) (by linarith))
      calc ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) / Real.log (x : ℝ) * Real.log (p : ℝ)
          = ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) * (Real.log (p : ℝ) / Real.log (x : ℝ)) := by ring
        _ ≤ ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hxpos.le _)
        _ = ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) := mul_one _
        _ ≤ ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) := h2
    have hlow1 : ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) / Real.log (x : ℝ) *
        ∑ p ∈ (Finset.Icc 1 x).filter (fun p => U p = true), Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 x).filter (fun p => U p = true), ((p : ℝ) ^ ((-(2 * σ)) : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hlow2 : (((x : ℝ) ^ ((-(2 * σ)) : ℝ)) / Real.log (x : ℝ)) * (((2 * (S + 1)) / ε) * Real.sqrt (x : ℝ)) ≤
        ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) / Real.log (x : ℝ) *
        ∑ p ∈ (Finset.Icc 1 x).filter (fun p => U p = true), Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_left hxM (by positivity)
    have hpow_comb : ((x : ℝ) ^ ((-(2 * σ)) : ℝ)) * Real.sqrt (x : ℝ) = ((x : ℝ) ^ (ε : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]
      congr 1; dsimp only [ε]; ring
    have hrat : ε ≤ ((x : ℝ) ^ (ε : ℝ)) / Real.log (x : ℝ) := by
      rw [le_div_iff₀ hlogx_pos]
      have := hlog_le x hx2
      rw [one_div_mul_eq_div, le_div_iff₀ hε] at this
      linarith
    have hlow3 : 2 * (S + 1) ≤ (((x : ℝ) ^ ((-(2 * σ)) : ℝ)) / Real.log (x : ℝ)) * (((2 * (S + 1)) / ε) * Real.sqrt (x : ℝ)) := by
      have hEq : (((x : ℝ) ^ ((-(2 * σ)) : ℝ)) / Real.log (x : ℝ)) * (((2 * (S + 1)) / ε) * Real.sqrt (x : ℝ)) =
          (2 * (S + 1) / ε) * (((x : ℝ) ^ (ε : ℝ)) / Real.log (x : ℝ)) := by
        rw [← hpow_comb]; ring
      rw [hEq]
      have := mul_le_mul_of_nonneg_left hrat (show 0 ≤ 2 * (S + 1) / ε by positivity)
      have hcancel : 2 * (S + 1) / ε * ε = 2 * (S + 1) := div_mul_cancel₀ _ hε.ne'
      linarith
    linarith
  linarith

private lemma Pf_differentiableOn {U : ℕ → Bool}
    (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {σ0 : ℝ} (hconv_gt : ∀ σ : ℝ, σ0 < σ → σ ∈ convSet U) :
    DifferentiableOn ℂ (Pf U) {s : ℂ | σ0 < s.re} := by
  intro z hz
  have hre : σ0 < z.re := hz
  set r : ℝ := (z.re - σ0) / 2
  have hr : 0 < r := by positivity
  have hsum_r : Summable (fun i : ℕ × ℕ × Bool => wP U i * ((MP i : ℝ) ^ ((-(σ0 + r)) : ℝ))) :=
    (hconv_gt (σ0 + r) (by linarith)).2
  have hdiff_ball : DifferentiableOn ℂ (Pf U) (Metric.ball z r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_r
      (fun i => ((differentiable_expNeg (MP i)).const_mul _).differentiableOn)
      Metric.isOpen_ball fun i w hw => ?_
    by_cases hu : U i.1 = true
    · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
      have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hw_re : σ0 + r ≤ w.re := by
        have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hdist)).1
        dsimp only [r] at this ⊢; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wP_nonneg U i), norm_expNeg hM1]
      apply mul_le_mul_of_nonneg_left _ (wP_nonneg U i)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by linarith)
    · unfold wP; simp [hu]
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma Pf_ofReal_eq {U : ℕ → Bool}
    (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {σ : ℝ} :
    Pf U (σ : ℂ) = ((Preal U σ : ℝ) : ℂ) := by
  unfold Pf Preal
  rw [Complex.ofReal_tsum]
  congr 1; ext i
  by_cases hu : U i.1 = true
  · simp only [expNeg_ofReal (by have := MP_ge_nine hU i hu; omega : 1 ≤ MP i)]
    push_cast; rfl
  · unfold wP; simp [hu]

/-! ### Part 9: Real-line Dirichlet identity for σ > 1 -/

private lemma real_identity {U : ℕ → Bool} {θ C : ℝ}
    (hθ4 : θ < 1 / 4) (hC0 : 0 < C)
    (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    (hE_bd : ∀ x : ℕ, 1 ≤ x → |EFun U x| ≤ C * ((x : ℝ) ^ (θ : ℝ)))
    {σ : ℝ} (hσ : 1 < σ) :
    GFun U (σ : ℂ) = riemannZeta (σ : ℂ) * (Complex.exp (Pf U (σ : ℂ) + Nf U (σ : ℂ)) - 1) := by
  have hσ0 : 0 < σ := by linarith
  have hsumP_σ : Summable (fun i : ℕ × ℕ × Bool => wP U i * ((MP i : ℝ) ^ ((-σ) : ℝ))) :=
    (convSet_half hU (by linarith : 1 / 2 < σ)).2
  -- 1. Relate GFun(σ) to ∑ (a n - 1) n^(-σ) = ζ(σ) * (∑ h n * n^(-σ) - 1)
  have hsum_hAbs : Summable (fun n : ℕ => hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := hAbs_summable hU hσ
  have hsum_h_abs : Summable (fun n : ℕ => |(Int.cast (hFun U n) : ℝ)| * ((n : ℝ) ^ ((-σ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hPref_le_hAbs hU n n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hsum_hAbs
  have hsum_one : Summable (fun n : ℕ => |(if 1 ≤ n then (1 : ℝ) else 0)| * ((n : ℝ) ^ ((-σ) : ℝ))) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr hσ
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp
    split_ifs with hn
    · rw [abs_one, one_mul, one_div, ← Real.rpow_neg (by positivity)]
    · simp; positivity
  have hconv_a := tsum_dirMulR hσ0 (by simp [hFun, hPref_zero]) (by simp) hsum_h_abs hsum_one
  have ha_eq : ∀ n : ℕ, (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) else 0) =
      dirMulR (fun d => (Int.cast (hFun U d) : ℝ)) (fun m => if 1 ≤ m then (1 : ℝ) else 0) n := by
    intro n
    split_ifs with hn
    · unfold aFun dirMulR; push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      have hddvd := (Nat.mem_divisors.mp hd).1
      have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) (Nat.pos_of_dvd_of_pos hddvd (by omega))
      simp [hq]
    · have hn0 : n = 0 := by omega
      subst hn0; unfold dirMulR; simp
  have hsum_a : Summable (fun n : ℕ => (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) := by
    refine Summable.of_norm (hconv_a.1.congr fun n => ?_)
    rw [← ha_eq n, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hsum_1 : Summable (fun n : ℕ => (if 1 ≤ n then (1 : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) :=
    hsum_one.congr fun n => by split_ifs <;> simp
  have hzeta_real : riemannZeta (σ : ℂ) = ((∑' n : ℕ, (if 1 ≤ n then (1 : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ)) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), Complex.ofReal_tsum]
    congr 1; ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow (show (σ : ℂ) ≠ 0 by exact_mod_cast hσ0.ne')]
    · have hn1 : 1 ≤ n := hn
      simp only [hn1, ↓reduceIte, one_mul, one_div]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv]
  -- Telescoping Abel summation: GFun(σ) = ∑ (a n - 1) n^(-σ)
  have hG_real : GFun U (σ : ℂ) = (((∑' n : ℕ, ((if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ)))) : ℝ) : ℂ) := by
    have hG_sum : Summable (fun n : ℕ => if 1 ≤ n then EFun U n * (((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) else 0) := by
      have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + (σ - θ))) := by
        simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + (σ - θ))
      refine Summable.of_norm_bounded (hp.mul_left (C * σ)) fun n => ?_
      split_ifs with hn
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 := hE_bd n hn
        have h2 : |((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))| ≤ σ * ((n : ℝ) ^ ((-σ - 1) : ℝ)) := by
          have hc := norm_expNeg_sub_le hn (s := (σ : ℂ)) (by simpa using hσ0.le)
          rw [expNeg_ofReal hn, expNeg_ofReal (by omega), ← Complex.ofReal_sub,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ0.le, Complex.ofReal_re] at hc
          exact hc
        have h3 : ((n : ℝ) ^ (θ : ℝ)) * ((n : ℝ) ^ ((-σ - 1) : ℝ)) = (1 : ℝ) / (n : ℝ) ^ (1 + (σ - θ)) := by
          rw [← Real.rpow_add (by exact_mod_cast hn), one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
          congr 1; ring
        calc |EFun U n| * |((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))|
            ≤ (C * ((n : ℝ) ^ (θ : ℝ))) * (σ * ((n : ℝ) ^ ((-σ - 1) : ℝ))) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = C * σ * ((1 : ℝ) / (n : ℝ) ^ (1 + (σ - θ))) := by rw [← h3]; ring
      · simp; positivity
    have hG_cast : GFun U (σ : ℂ) = ((∑' n : ℕ, if 1 ≤ n then EFun U n * (((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) else 0 : ℝ) : ℂ) := by
      unfold GFun
      rw [Complex.ofReal_tsum]
      congr 1; ext n
      split_ifs with hn
      · simp only [expNeg_ofReal hn, expNeg_ofReal (by omega : 1 ≤ n + 1)]
        push_cast; rfl
      · simp
    rw [hG_cast]
    congr 1
    have hdiff_sum : Summable (fun n : ℕ => (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) := by
      refine (hsum_a.sub hsum_1).congr fun n => ?_
      split_ifs <;> ring
    have hpart : ∀ N : ℕ, 1 ≤ N →
        (∑ n ∈ Finset.range (N + 1), (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) =
        EFun U N * ((N : ℝ) ^ ((-σ) : ℝ)) +
        ∑ n ∈ Finset.range N, if 1 ≤ n then EFun U n * (((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) else 0 := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          simp [EFun, AFun, aFun, hFun, hPref_one]
      | succ k hk ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hstep : EFun U (k + 1) - EFun U k = (aFun U (k + 1) : ℝ) - 1 := by
            unfold EFun AFun
            have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            push_cast; ring
          simp only [show 1 ≤ k + 1 by omega, show 1 ≤ k by omega, ↓reduceIte]
          rw [← hstep]; ring
    have ht_lhs : Filter.Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range (N + 1), (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ)))
        Filter.atTop (nhds (∑' n : ℕ, (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ)))) :=
      hdiff_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have ht_err : Filter.Tendsto (fun N : ℕ => EFun U N * ((N : ℝ) ^ ((-σ) : ℝ))) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ => C * ((N : ℝ) ^ ((θ - σ) : ℝ))) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
        calc |EFun U N| * ((N : ℝ) ^ ((-σ) : ℝ)) ≤ C * ((N : ℝ) ^ (θ : ℝ)) * ((N : ℝ) ^ ((-σ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (hE_bd N hN) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          _ = C * ((N : ℝ) ^ ((θ - σ) : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hN), ← sub_eq_add_neg]
      · have h0 : Filter.Tendsto (fun x : ℝ => (x ^ ((θ - σ) : ℝ))) Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(θ - σ)) |>.congr fun x => by ring_nf
        have h1 := (h0.comp tendsto_natCast_atTop_atTop).const_mul C
        simpa using h1
    have ht_rhs : Filter.Tendsto (fun N : ℕ =>
        EFun U N * ((N : ℝ) ^ ((-σ) : ℝ)) +
        ∑ n ∈ Finset.range N, if 1 ≤ n then EFun U n * (((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) else 0)
        Filter.atTop (nhds (0 + ∑' n : ℕ, if 1 ≤ n then EFun U n * (((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) else 0)) :=
      ht_err.add hG_sum.hasSum.tendsto_sum_nat
    have ht_eq : Filter.Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range (N + 1), (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ)))
        Filter.atTop (nhds (∑' n : ℕ, if 1 ≤ n then EFun U n * (((n : ℝ) ^ ((-σ) : ℝ)) - (((n + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) else 0)) := by
      rw [zero_add] at ht_rhs
      exact ht_rhs.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact (hpart N hN).symm)
    exact tendsto_nhds_unique ht_eq ht_lhs
  -- 2. Relate ∑ (a n - 1) n^(-σ) to ζ(σ) * (∑ h n * n^(-σ) - 1)
  have hdiff_eq : (∑' n : ℕ, (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) =
      (∑' n : ℕ, (if 1 ≤ n then (1 : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) *
      ((∑' n : ℕ, (Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))) - 1) := by
    have hsub : (∑' n : ℕ, (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) - 1 else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) =
        (∑' n : ℕ, (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) -
        (∑' n : ℕ, (if 1 ≤ n then (1 : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) := by
      rw [← hsum_a.tsum_sub hsum_1]; congr 1; ext n; split_ifs <;> ring
    rw [hsub]
    have ha_tsum : (∑' n : ℕ, (if 1 ≤ n then (Int.cast (aFun U n) : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) =
        (∑' n : ℕ, (Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))) *
        (∑' n : ℕ, (if 1 ≤ n then (1 : ℝ) else 0) * ((n : ℝ) ^ ((-σ) : ℝ))) := by
      simp_rw [ha_eq]; exact hconv_a.2
    rw [ha_tsum]; ring
  rw [hG_real, hdiff_eq, hzeta_real]
  push_cast
  congr 1
  -- 3. Pass N → ∞ in hPref_tsum N hσ
  have hP_real_eq : Pf U (σ : ℂ) = ((Preal U σ : ℝ) : ℂ) := Pf_ofReal_eq hU
  let Nreal : ℝ := ∑' pm : ℕ × ℕ,
    if U pm.1 = true then
      (((((pm.1 + 1) ^ (2 * pm.2 + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
        (((pm.1 ^ (2 * pm.2 + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * pm.2 + 1 : ℕ) : ℝ)
    else 0
  have hN_sum_real : Summable (fun pm : ℕ × ℕ =>
      if U pm.1 = true then
        (((((pm.1 + 1) ^ (2 * pm.2 + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
          (((pm.1 ^ (2 * pm.2 + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * pm.2 + 1 : ℕ) : ℝ)
      else 0) := by
    refine Summable.of_norm_bounded (N_summable_norm hU hσ0 (by positivity : 0 ≤ σ)) fun pm => ?_
    split_ifs with hu
    · have hp3 : 3 ≤ pm.1 := (hU pm.1 hu).2
      have hc := norm_expNeg_odd_sub_le (m := pm.2) hp3 (s := (σ : ℂ)) (by simpa using hσ0.le)
      rw [expNeg_ofReal (Nat.one_le_pow _ _ (by omega)), expNeg_ofReal (Nat.one_le_pow _ _ (by omega)),
        ← Complex.ofReal_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ0.le, Complex.ofReal_re] at hc
      exact hc
    · simp
  have hN_real_eq : Nf U (σ : ℂ) = ((Nreal : ℝ) : ℂ) := by
    unfold Nf Nterm; dsimp only [Nreal]
    rw [Complex.ofReal_tsum]
    congr 1; ext pm
    split_ifs with hu
    · have hp3 : 3 ≤ pm.1 := (hU pm.1 hu).2
      have hp1 : 1 ≤ (pm.1 + 1) ^ (2 * pm.2 + 1) := Nat.one_le_pow (2 * pm.2 + 1) (pm.1 + 1) (by omega)
      have hp2 : 1 ≤ pm.1 ^ (2 * pm.2 + 1) := Nat.one_le_pow (2 * pm.2 + 1) pm.1 (by omega)
      simp only [expNeg_ofReal hp1, expNeg_ofReal hp2]
      push_cast; rfl
    · simp
  rw [hP_real_eq, hN_real_eq, ← Complex.ofReal_add, ← Complex.ofReal_exp,
    show (∑' a : ℕ, (hFun U a : ℂ) * (((a : ℝ) ^ ((-σ) : ℝ) : ℝ) : ℂ)) =
        ((∑' a : ℕ, (Int.cast (hFun U a) : ℝ) * ((a : ℝ) ^ ((-σ) : ℝ)) : ℝ) : ℂ) by
      rw [Complex.ofReal_tsum]; congr 1; ext a; push_cast; rfl]
  apply congrArg (fun x : ℝ => (x : ℂ) - 1)
  have ht_lhs : Filter.Tendsto (fun N : ℕ => ∑' n : ℕ, (Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)))
      Filter.atTop (nhds (∑' n : ℕ, (Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)))
        Filter.atTop (nhds (∑' n : ℕ, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)))) :=
      hsum_hAbs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    rcases (Metric.tendsto_atTop.mp htail) (ε / 2) (by positivity) with ⟨N0, hN0⟩
    refine ⟨N0, fun N hN => ?_⟩
    have hsum_pref : Summable (fun n : ℕ => (Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))) :=
      Summable.of_norm_bounded hsum_hAbs fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        exact mul_le_mul_of_nonneg_right (hPref_le_hAbs hU N n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hsum_h : Summable (fun n : ℕ => (Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))) :=
      Summable.of_norm (hsum_h_abs.congr fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)])
    rw [Real.dist_eq, ← hsum_pref.tsum_sub hsum_h]
    have hbd_n : ∀ n : ℕ, |((Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)) -
        (Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)))| ≤
        if n ≤ N then 0 else 2 * (hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
      intro n
      split_ifs with hle
      · rcases Nat.eq_zero_or_pos n with rfl | hn1
        · simp [hFun, hPref_zero]
        · rw [hPref_stab hU hn1 hle]; simp [hFun]
      · calc |((Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)) -
              (Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)))|
            ≤ |(Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))| +
              |(Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))| := abs_sub _ _
          _ ≤ hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) + hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
              exact add_le_add (mul_le_mul_of_nonneg_right (hPref_le_hAbs hU N n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
                (mul_le_mul_of_nonneg_right (hPref_le_hAbs hU n n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
          _ = 2 * (hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := by ring
    have hsum_tail : Summable (fun n : ℕ => if n ≤ N then (0 : ℝ) else 2 * (hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)))) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (mul_nonneg (hAbsPref_nonneg U n n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))])
        (fun n => by split_ifs <;> [exact mul_nonneg (by norm_num) (mul_nonneg (hAbsPref_nonneg U n n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)); exact le_rfl])
        (hsum_hAbs.mul_left 2)
    have hle1 : |∑' n : ℕ, ((Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)) -
        (Int.cast (hFun U n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)))| ≤
        ∑' n : ℕ, (if n ≤ N then (0 : ℝ) else 2 * (hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)))) := by
      refine (norm_tsum_le_tsum_norm (hsum_pref.sub hsum_h).norm).trans ?_
      exact (hsum_pref.sub hsum_h).norm.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hbd_n n) hsum_tail
    have htail_eq : (∑' n : ℕ, if n ≤ N then (0 : ℝ) else 2 * (hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)))) =
        2 * ((∑' n : ℕ, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) - ∑ n ∈ Finset.range (N + 1), hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
      have hsplit : (∑' n : ℕ, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) =
          (∑ n ∈ Finset.range (N + 1), hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) +
          (∑' n : ℕ, if n ≤ N then (0 : ℝ) else hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
        have hs1 : Summable (fun n : ℕ => if n ≤ N then hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) else 0) :=
          summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
            simp only [Finset.mem_range, not_lt] at hn
            have : ¬ n ≤ N := by omega
            simp [this]
        have hs2 : Summable (fun n : ℕ => if n ≤ N then (0 : ℝ) else hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hAbsPref_nonneg U n n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)])
            (fun n => by split_ifs <;> [exact mul_nonneg (hAbsPref_nonneg U n n) (Real.rpow_nonneg (Nat.cast_nonneg n) _); exact le_rfl])
            hsum_hAbs
        have hsum_eq : (∑' n : ℕ, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) =
            (∑' n : ℕ, if n ≤ N then hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) else 0) +
            (∑' n : ℕ, if n ≤ N then (0 : ℝ) else hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
          rw [← hs1.tsum_add hs2]; congr 1; ext n; split_ifs <;> ring
        rw [hsum_eq]; congr 1
        rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn => by
          simp only [Finset.mem_range, not_lt] at hn
          have hnot : ¬ n ≤ N := by omega
          simp only [hnot, ↓reduceIte])]
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_range] at hn
        have hleN : n ≤ N := by omega
        simp only [hleN, ↓reduceIte]
      have h2eq : (∑' n : ℕ, if n ≤ N then (0 : ℝ) else 2 * (hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)))) =
          2 * (∑' n : ℕ, if n ≤ N then (0 : ℝ) else hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
        rw [← tsum_mul_left]; congr 1; ext n; split_ifs <;> ring
      rw [h2eq]; linarith
    have hN0_bd := hN0 N hN
    rw [Real.dist_eq, abs_sub_comm] at hN0_bd
    have hdiff_nn : 0 ≤ (∑' n : ℕ, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ))) -
        ∑ n ∈ Finset.range (N + 1), hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) := by
      have hle_sum : ∑ n ∈ Finset.range (N + 1), hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) ≤
          ∑' n : ℕ, hAbs U n * ((n : ℝ) ^ ((-σ) : ℝ)) :=
        hsum_hAbs.sum_le_tsum (Finset.range (N + 1)) fun n _ =>
          mul_nonneg (hAbsPref_nonneg U n n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      linarith
    rw [abs_of_nonneg hdiff_nn] at hN0_bd
    linarith
  have hsum_P_p : Summable (fun p : ℕ => ∑' mb : ℕ × Bool, wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ))) :=
    ((summable_prod_of_nonneg (fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))).mp hsumP_σ).2
  have hN_abs := N_summable_norm hU hσ0 (by positivity : 0 ≤ σ)
  have hN_row_sum : ∀ p : ℕ, Summable (fun m : ℕ =>
      if U p = true then
        (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
          (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)
      else 0) := fun p =>
    Summable.of_norm_bounded (((summable_prod_of_nonneg (fun pm => by split_ifs <;> positivity)).mp hN_abs).1 p) fun m => by
      split_ifs with hu
      · have hp3 : 3 ≤ p := (hU p hu).2
        have hc := norm_expNeg_odd_sub_le (m := m) hp3 (s := (σ : ℂ)) (by simpa using hσ0.le)
        rw [expNeg_ofReal (Nat.one_le_pow _ _ (by omega)), expNeg_ofReal (Nat.one_le_pow _ _ (by omega)),
          ← Complex.ofReal_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ0.le, Complex.ofReal_re] at hc
        exact hc
      · simp
  have hsum_N_p : Summable (fun p : ℕ => ∑' m : ℕ,
      if U p = true then
        (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
          (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)
      else 0) := by
    have hN_outer := ((summable_prod_of_nonneg (fun pm => by split_ifs <;> positivity)).mp hN_abs).2
    refine Summable.of_norm_bounded hN_outer fun p => ?_
    refine (norm_tsum_le_tsum_norm (hN_row_sum p).norm).trans ?_
    exact (hN_row_sum p).norm.tsum_le_tsum (fun m => by
      split_ifs with hu
      · have hp3 : 3 ≤ p := (hU p hu).2
        have hc := norm_expNeg_odd_sub_le (m := m) hp3 (s := (σ : ℂ)) (by simpa using hσ0.le)
        rw [expNeg_ofReal (Nat.one_le_pow _ _ (by omega)), expNeg_ofReal (Nat.one_le_pow _ _ (by omega)),
          ← Complex.ofReal_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ0.le, Complex.ofReal_re] at hc
        exact hc
      · simp) (((summable_prod_of_nonneg (fun pm => by split_ifs <;> positivity)).mp hN_abs).1 p)
  have hPreal_split : Preal U σ = ∑' p : ℕ, ∑' mb : ℕ × Bool, wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ)) :=
    hsumP_σ.tsum_prod' (((summable_prod_of_nonneg (fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))).mp hsumP_σ).1)
  have hNreal_split : Nreal = ∑' p : ℕ, ∑' m : ℕ,
      if U p = true then
        (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
          (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)
      else 0 :=
    hN_sum_real.tsum_prod' hN_row_sum
  have hfin_prod : ∀ N : ℕ,
      (∏ p ∈ (Finset.Icc 1 N).filter (fun p => U p = true),
        ((1 - (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) * (1 + ((p : ℝ) ^ ((-σ) : ℝ))))⁻¹) =
      Real.exp ((∑ p ∈ Finset.range (N + 1), ∑' mb : ℕ × Bool, wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ))) +
        (∑ p ∈ Finset.range (N + 1), ∑' m : ℕ,
          if U p = true then
            (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
              (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)
          else 0)) := by
    intro N
    rw [← Finset.sum_add_distrib, Real.exp_sum]
    have hfilt : (Finset.Icc 1 N).filter (fun p => U p = true) =
        (Finset.range (N + 1)).filter (fun p => U p = true) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hpN⟩, hu⟩; exact ⟨by omega, hu⟩
      · rintro ⟨hpN, hu⟩; exact ⟨⟨by have := (hU p hu).2; omega, by omega⟩, hu⟩
    rw [hfilt, ← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (fun p => U p = true)]
    have hnot1 : ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ U p = true),
        Real.exp ((∑' mb : ℕ × Bool, wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ))) +
          (∑' m : ℕ, if U p = true then
            (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
              (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)
          else 0)) = 1 := by
      apply Finset.prod_eq_one; intro p hp
      have hnu : U p ≠ true := (Finset.mem_filter.mp hp).2
      have h1 : (fun mb : ℕ × Bool => wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ))) = fun _ => 0 := by
        ext mb; unfold wP; simp [hnu]
      have h2 : (fun m : ℕ => if U p = true then
          (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
            (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)
        else 0) = fun _ => 0 := by
        ext m; simp [hnu]
      rw [h1, h2, tsum_zero, tsum_zero, zero_add, Real.exp_zero]
    rw [hnot1, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hu : U p = true := (Finset.mem_filter.mp hp).2
    rw [log_local_factor_eq (hU p hu).2 hσ0]
    congr 1
    have hP_row : (∑' mb : ℕ × Bool, wP U (p, mb) * ((MP (p, mb) : ℝ) ^ ((-σ) : ℝ))) =
        ∑' m : ℕ, (((((p + 1) ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ)) +
          (((p ^ (2 * m + 2) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 2 : ℕ) : ℝ) := by
      have hrow := ((summable_prod_of_nonneg (fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))).mp hsumP_σ).1 p
      rw [hrow.tsum_prod' (fun m => (hasSum_fintype _).summable)]
      congr 1; ext m
      rw [tsum_fintype, Fintype.sum_bool]
      unfold wP MP; simp only [hu, ↓reduceIte, Bool.false_eq_true]; ring
    have hN_row : (∑' m : ℕ, if U p = true then
          (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
            (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ)
        else 0) =
        ∑' m : ℕ, (((((p + 1) ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ)) -
          (((p ^ (2 * m + 1) : ℕ) : ℝ) ^ ((-σ) : ℝ))) / ((2 * m + 1 : ℕ) : ℝ) := by
      congr 1; ext m; simp [hu]
    rw [hP_row, hN_row]
  have ht_rhs : Filter.Tendsto (fun N : ℕ => ∑' n : ℕ, (Int.cast (hPref U N n) : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ)))
      Filter.atTop (nhds (Real.exp (Preal U σ + Nreal))) := by
    have ht_sum := ((hsum_P_p.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).add
      (hsum_N_p.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)))
    have ht_exp := (Real.continuous_exp.tendsto _).comp ht_sum
    rw [← hPreal_split, ← hNreal_split] at ht_exp
    refine ht_exp.congr fun N => ?_
    dsimp only [Function.comp_apply, Pi.add_apply]
    rw [(hPref_tsum hU N hσ).2.2, hfin_prod N]
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-! ### Part 10: Termwise iterated derivatives of Pf -/

private lemma Pf_iteratedDeriv {U : ℕ → Bool}
    (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    {σ0 : ℝ} (hconv_gt : ∀ σ : ℝ, σ0 < σ → σ ∈ convSet U)
    (k : ℕ) (z : ℂ) (hz : σ0 < z.re) :
    iteratedDeriv k (Pf U) z =
      ∑' i : ℕ × ℕ × Bool, (wP U i : ℂ) * (-(Real.log (MP i : ℝ) : ℂ)) ^ k * expNeg (MP i) z := by
  induction k generalizing z with
  | zero => simp [Pf]
  | succ k ih =>
      rw [iteratedDeriv_succ]
      set η : ℝ := (z.re - σ0) / 4
      have hη : 0 < η := by positivity
      have hU_sub : Metric.ball z η ⊆ {w : ℂ | σ0 + 3 * η < w.re} := fun w hw => by
        have hdist : ‖w - z‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hdist)).1
        dsimp only [Set.mem_ofPred_eq, η] at this ⊢; linarith
      have heq_U : Set.EqOn (iteratedDeriv k (Pf U))
          (fun w => ∑' i : ℕ × ℕ × Bool, (wP U i : ℂ) * (-(Real.log (MP i : ℝ) : ℂ)) ^ k * expNeg (MP i) w)
          (Metric.ball z η) := fun w hw => ih w (by have := hU_sub hw; dsimp only [Set.mem_ofPred_eq] at this; linarith)
      have hderiv_eq : deriv (iteratedDeriv k (Pf U)) z =
          deriv (fun w => ∑' i : ℕ × ℕ × Bool, (wP U i : ℂ) * (-(Real.log (MP i : ℝ) : ℂ)) ^ k * expNeg (MP i) w) z :=
        Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη)) heq_U)
      rw [hderiv_eq]
      obtain ⟨Ck, hCk_nn, hCk⟩ := log_pow_le k hη
      have hsum_dom : Summable (fun i : ℕ × ℕ × Bool => Ck * (wP U i * ((MP i : ℝ) ^ ((-(σ0 + 2 * η)) : ℝ)))) :=
        (hconv_gt (σ0 + 2 * η) (by linarith)).2.mul_left Ck
      have hhs := Complex.hasSum_deriv_of_summable_norm hsum_dom
        (fun i => ((differentiable_expNeg (MP i)).const_mul ((wP U i : ℂ) * (-(Real.log (MP i : ℝ) : ℂ)) ^ k)).differentiableOn)
        Metric.isOpen_ball
        (fun i w hw => by
          by_cases hu : U i.1 = true
          · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
            have hMpos : (0 : ℝ) < (MP i : ℝ) := by exact_mod_cast hM1
            have hw_re : σ0 + 3 * η < w.re := hU_sub hw
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wP_nonneg U i),
              norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hM1)),
              norm_expNeg hM1]
            have h1 := hCk (MP i) hM1
            have h2 : ((MP i : ℝ) ^ ((-w.re) : ℝ)) ≤ ((MP i : ℝ) ^ ((-(σ0 + 3 * η)) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by linarith)
            have h3 : ((MP i : ℝ) ^ (η : ℝ)) * ((MP i : ℝ) ^ ((-(σ0 + 3 * η)) : ℝ)) =
                ((MP i : ℝ) ^ ((-(σ0 + 2 * η)) : ℝ)) := by
              rw [← Real.rpow_add hMpos]; congr 1; ring
            calc wP U i * Real.log (MP i : ℝ) ^ k * ((MP i : ℝ) ^ ((-w.re) : ℝ))
                ≤ wP U i * (Ck * ((MP i : ℝ) ^ (η : ℝ))) * ((MP i : ℝ) ^ ((-(σ0 + 3 * η)) : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (wP_nonneg U i)) h2 (by positivity)
                    (mul_nonneg (wP_nonneg U i) (mul_nonneg hCk_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
              _ = Ck * (wP U i * (((MP i : ℝ) ^ (η : ℝ)) * ((MP i : ℝ) ^ ((-(σ0 + 3 * η)) : ℝ)))) := by ring
              _ = Ck * (wP U i * ((MP i : ℝ) ^ ((-(σ0 + 2 * η)) : ℝ))) := by rw [h3]
          · unfold wP; simp [hu])
        (Metric.mem_ball_self hη)
      rw [← hhs.tsum_eq]
      congr 1; ext i
      have hd : HasDerivAt (fun w : ℂ => (wP U i : ℂ) * (-(Real.log (MP i : ℝ) : ℂ)) ^ k * expNeg (MP i) w)
          ((wP U i : ℂ) * (-(Real.log (MP i : ℝ) : ℂ)) ^ k * (-(Real.log (MP i : ℝ) : ℂ) * expNeg (MP i) z)) z :=
        (hasDerivAt_expNeg (MP i) z).const_mul _
      rw [hd.deriv, pow_succ]; ring

private lemma summable_finset_sum_real {ι α : Type*} (F : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ F, Summable (f i)) : Summable (fun a : α => ∑ i ∈ F, f i a) := by
  induction F using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact summable_zero
  | @insert x s hx ih =>
      have h1 : Summable (f x) := hf x (Finset.mem_insert_self x s)
      have h2 : Summable (fun a => ∑ i ∈ s, f i a) := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).congr fun a => ?_
      exact (Finset.sum_insert hx).symm

/-! ### Part 11: Main refutation via analytic continuation and Landau's theorem -/

private lemma main_refutation
    (U : ℕ → Bool) (θ C : ℝ)
    (hθ0 : 0 < θ) (hθ4 : θ < 1 / 4) (hC0 : 0 < C)
    (hU : ∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p)
    (hM : ∀ M : ℝ, ∃ x : ℕ, 2 ≤ x ∧
      M * Real.sqrt (x : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 x).filter (fun p : ℕ => U p = true), Real.log (p : ℝ))
    (hE : ∀ x : ℕ, 2 ≤ x →
      let hP : ℕ → (ℕ → ℤ) := fun N =>
        Nat.rec (fun n => if n = 1 then (1 : ℤ) else 0)
          (fun k acc => if U (k + 1) = true then dirMul acc (localH (k + 1)) else acc) N
      |(∑ n ∈ Finset.Icc 1 x, (Int.cast (hP x n) : ℝ) * ((x / n : ℕ) : ℝ)) - (x : ℝ)|
        ≤ C * ((x : ℝ) ^ (θ : ℝ))) :
    False := by
  have hE_bd : ∀ x : ℕ, 1 ≤ x → |EFun U x| ≤ C * ((x : ℝ) ^ (θ : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx2
    · rw [EFun_one, abs_zero]; positivity
    · have h := hE x hx2
      dsimp only at h
      have hA : ∑ n ∈ Finset.Icc 1 x, (Int.cast (hPref U x n) : ℝ) * ((x / n : ℕ) : ℝ) = AFun U x :=
        AFun_eq_sum_hPref hU x
      change |∑ n ∈ Finset.Icc 1 x, (Int.cast (hPref U x n) : ℝ) * ((x / n : ℕ) : ℝ) - (x : ℝ)| ≤ _ at h
      rw [hA] at h
      exact h
  have hG_diff : DifferentiableOn ℂ (GFun U) {s : ℂ | θ < s.re} := GFun_differentiableOn hθ0 hC0 hE_bd
  have hN_diff : DifferentiableOn ℂ (Nf U) {s : ℂ | 0 < s.re} := Nf_differentiableOn hU
  set σ0 : ℝ := sInf (convSet U)
  have hconv_ne : (convSet U).Nonempty := ⟨1, convSet_half hU (by norm_num)⟩
  have hconv_bdd : BddBelow (convSet U) := ⟨1 / 4, fun _ h => convSet_ge_quarter hU hM h⟩
  have hσ0_ge : (1 / 4 : ℝ) ≤ σ0 := le_csInf hconv_ne fun _ h => convSet_ge_quarter hU hM h
  have hσ0_le : σ0 ≤ 1 / 2 := by
    by_contra hgt; push Not at hgt
    have hmid : (1 / 2 + σ0) / 2 ∈ convSet U := convSet_half hU (by linarith)
    have := csInf_le hconv_bdd hmid
    linarith
  have hconv_gt : ∀ σ : ℝ, σ0 < σ → σ ∈ convSet U := by
    intro σ hσ
    rcases exists_lt_of_csInf_lt hconv_ne hσ with ⟨σ1, hσ1_mem, hσ1_lt⟩
    refine ⟨by linarith [hσ1_mem.1], ?_⟩
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun i => ?_) hσ1_mem.2
    by_cases hu : U i.1 = true
    · apply mul_le_mul_of_nonneg_left _ (wP_nonneg U i)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := MP_ge_nine hU i hu; omega : 1 ≤ MP i)) (by linarith)
    · unfold wP; simp [hu]
  have hP_diff : DifferentiableOn ℂ (Pf U) {s : ℂ | σ0 < s.re} := Pf_differentiableOn hU hconv_gt
  -- Analytic continuation of GFun(s) = riemannZeta(s) * (exp(Pf(s) + Nf(s)) - 1) on {s | σ0 < s.re} \ {1}
  set Ω : Set ℂ := {s : ℂ | σ0 < s.re} \ {(1 : ℂ)}
  have hΩ_open : IsOpen Ω := isOpen_halfPlane_sdiff_one σ0
  have hΩ_conn : IsPreconnected Ω := isPreconnected_halfPlane_sdiff_one (by linarith)
  have hG_an : AnalyticOnNhd ℂ (GFun U) Ω :=
    (hG_diff.mono (fun z hz => by show θ < z.re; have : σ0 < z.re := hz.1; linarith)).analyticOnNhd hΩ_open
  let rhs : ℂ → ℂ := fun s => riemannZeta s * (Complex.exp (Pf U s + Nf U s) - 1)
  have hrhs_an : AnalyticOnNhd ℂ rhs Ω := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hΩ_open
    have h1 := differentiableAt_riemannZeta hs.2
    have h2 := hP_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1)
    have h3 := hN_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 0 < s.re by have : σ0 < s.re := hs.1; linarith))
    exact (h1.mul (((h2.add h3).cexp).sub (differentiableAt_const 1))).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), GFun U z = rhs z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    rcases hS with ⟨V, hVopen, h2V, hVS⟩
    rcases Metric.isOpen_iff.mp hVopen 2 h2V with ⟨ε, hε, hball⟩
    set t : ℝ := 2 + ε / 2
    refine ⟨(t : ℂ), hVS ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show (t : ℂ) - 2 = ((ε / 2 : ℝ) : ℂ) by dsimp only [t]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro h; have := congrArg Complex.re h; simp [t] at this; linarith
    · exact real_identity hθ4 hC0 hU hE_bd (by dsimp only [t]; linarith)
  have hid_Ω : Set.EqOn (GFun U) rhs Ω :=
    hG_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hΩ_conn ⟨by norm_num; linarith, by norm_num⟩ hfreq
  -- Local analytic continuation of Pf across σ0
  let Φ : ℂ → ℂ := fun s => 1 + GFun U s / riemannZeta s
  have hζ_ne : riemannZeta (σ0 : ℂ) ≠ 0 := riemannZeta_ne_zero_of_Ioo (by linarith) (by linarith)
  have hΦ_diff_σ0 : DifferentiableAt ℂ Φ (σ0 : ℂ) := by
    have hG_at : DifferentiableAt ℂ (GFun U) (σ0 : ℂ) :=
      hG_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show θ < σ0; linarith))
    have hζ_at : DifferentiableAt ℂ riemannZeta (σ0 : ℂ) :=
      differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)
    exact (differentiableAt_const 1).add (hG_at.div hζ_at hζ_ne)
  have hN_at_σ0 : DifferentiableAt ℂ (Nf U) (σ0 : ℂ) :=
    hN_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show 0 < σ0; linarith))
  have hΦ_re_pos : 0 < (Φ (σ0 : ℂ)).re := by
    let seq : ℕ → ℝ := fun n => σ0 + 1 / ((n + 4 : ℕ) : ℝ)
    have hseq_gt : ∀ n, σ0 < seq n := fun n => by dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n + 4 : ℕ) : ℝ) by positivity]
    have hseq_lt1 : ∀ n, seq n < 1 := fun n => by
      dsimp only [seq]
      have : (1 : ℝ) / ((n + 4 : ℕ) : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) by exact_mod_cast (by omega : 4 ≤ n + 4)]
      linarith
    have hseq_t : Filter.Tendsto (fun n => (seq n : ℂ)) Filter.atTop (nhds (σ0 : ℂ)) := by
      have ht0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 4 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 3) |>.congr fun n => by
          dsimp only [Function.comp_apply]; push_cast; ring_nf
      have ht1 := ht0.const_add σ0
      rw [add_zero] at ht1
      exact (Complex.continuous_ofReal.tendsto σ0).comp ht1
    have hΦ_t := (Complex.continuous_re.tendsto _).comp ((hΦ_diff_σ0.continuousAt.tendsto).comp hseq_t)
    have hN_t := (Real.continuous_exp.tendsto _).comp
      ((Complex.continuous_re.tendsto _).comp ((hN_at_σ0.continuousAt.tendsto).comp hseq_t))
    have hge : ∀ n : ℕ, Real.exp ((Nf U (seq n : ℂ)).re) ≤ (Φ (seq n : ℂ)).re := by
      intro n
      have hmem : (seq n : ℂ) ∈ Ω :=
        ⟨by simpa using hseq_gt n, fun h => by have := congrArg Complex.re h; simp at this; linarith [hseq_lt1 n]⟩
      have hζn : riemannZeta (seq n : ℂ) ≠ 0 := riemannZeta_ne_zero_of_Ioo (by linarith [hseq_gt n]) (hseq_lt1 n)
      have hΦeq : Φ (seq n : ℂ) = Complex.exp (Pf U (seq n : ℂ) + Nf U (seq n : ℂ)) := by
        dsimp only [Φ]
        have h1 := hid_Ω hmem
        dsimp only [rhs] at h1
        rw [h1, mul_div_cancel_left₀ _ hζn]; ring
      have hPre : Pf U (seq n : ℂ) = ((Preal U (seq n) : ℝ) : ℂ) := Pf_ofReal_eq hU
      have hNreal_eq : Nf U (seq n : ℂ) = (((Nf U (seq n : ℂ)).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [Nf_im_eq_zero hU (show 0 < seq n by linarith [hseq_gt n])]
      rw [hΦeq, hPre, hNreal_eq, ← Complex.ofReal_add, ← Complex.ofReal_exp, Complex.ofReal_re]
      apply Real.exp_le_exp.mpr
      have hPnn : 0 ≤ Preal U (seq n) := tsum_nonneg fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    have hlim_le := le_of_tendsto_of_tendsto hN_t hΦ_t (Filter.Eventually.of_forall hge)
    exact lt_of_lt_of_le (Real.exp_pos _) hlim_le
  have hball_exists : ∃ r : ℝ, 0 < r ∧ r < (σ0 - θ) / 2 ∧ r < (1 - σ0) / 2 ∧
      DifferentiableOn ℂ Φ (Metric.ball (σ0 : ℂ) r) ∧
      ∀ z ∈ Metric.ball (σ0 : ℂ) r, 0 < (Φ z).re := by
    have hζ_cont : ContinuousAt riemannZeta (σ0 : ℂ) :=
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt
    have hζ_ev : ∀ᶠ z in 𝓝 (σ0 : ℂ), riemannZeta z ≠ 0 := hζ_cont.eventually_ne hζ_ne
    have hΦ_ev : ∀ᶠ z in 𝓝 (σ0 : ℂ), 0 < (Φ z).re :=
      (Complex.continuous_re.continuousAt.comp hΦ_diff_σ0.continuousAt).eventually
        (isOpen_lt continuous_const continuous_id |>.mem_nhds hΦ_re_pos)
    rcases Metric.eventually_nhds_iff.mp (hζ_ev.and hΦ_ev) with ⟨r0, hr0_pos, hr0⟩
    set r : ℝ := min r0 (min ((σ0 - θ) / 4) ((1 - σ0) / 4))
    have hr_pos : 0 < r := by dsimp only [r]; exact lt_min hr0_pos (lt_min (by linarith) (by linarith))
    have hr_lt1 : r < (σ0 - θ) / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have hr_lt2 : r < (1 - σ0) / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    refine ⟨r, hr_pos, hr_lt1, hr_lt2, ?_, ?_⟩
    · intro z hz
      have hdist : dist z (σ0 : ℂ) < r := Metric.mem_ball.mp hz
      have hdist_norm : ‖z - (σ0 : ℂ)‖ < r := by simpa [dist_eq_norm] using hdist
      have hdist0 : dist z (σ0 : ℂ) < r0 := lt_of_lt_of_le hdist (min_le_left _ _)
      have hz_re_gt : θ < z.re := by
        have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (σ0 : ℂ))) hdist_norm)).1
        linarith
      have hz_re_lt1 : z.re < 1 := by
        have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (σ0 : ℂ))) hdist_norm)).2
        linarith
      have hz_ne1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have hG_at : DifferentiableAt ℂ (GFun U) z :=
        hG_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_re_gt)
      have hζ_at : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz_ne1
      exact ((differentiableAt_const 1).add (hG_at.div hζ_at (hr0 hdist0).1)).differentiableWithinAt
    · intro z hz
      exact (hr0 (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))).2
  obtain ⟨r, hr_pos, hr_θ, hr_1, hΦ_diff, hΦ_re⟩ := hball_exists
  let Ψ : ℂ → ℂ := fun z => Complex.log (Φ z) - Nf U z
  have hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball (σ0 : ℂ) r) := by
    intro z hz
    have hΦ_at : DifferentiableAt ℂ Φ z := hΦ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hlog_at : DifferentiableAt ℂ Complex.log (Φ z) := Complex.differentiableAt_log (Or.inl (hΦ_re z hz))
    have hz_re_pos : 0 < z.re := by
      have hdist_norm : ‖z - (σ0 : ℂ)‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (σ0 : ℂ))) hdist_norm)).1
      linarith
    have hN_at : DifferentiableAt ℂ (Nf U) z :=
      hN_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_re_pos)
    exact ((hlog_at.comp z hΦ_at).sub hN_at).differentiableWithinAt
  set δ : ℝ := r / 8
  have hδ_pos : 0 < δ := by positivity
  set s1 : ℝ := σ0 + δ
  have hs1_gt : σ0 < s1 := by dsimp only [s1]; linarith
  have hball_s1_sub_r : Metric.closedBall (s1 : ℂ) (3 * δ) ⊆ Metric.ball (σ0 : ℂ) r := by
    intro z hz
    have h1 : ‖z - (s1 : ℂ)‖ ≤ 3 * δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have h2 : ‖(s1 : ℂ) - (σ0 : ℂ)‖ = δ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [s1]; linarith)]
      dsimp only [s1]; ring
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖z - (σ0 : ℂ)‖ ≤ ‖z - (s1 : ℂ)‖ + ‖(s1 : ℂ) - (σ0 : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - (s1 : ℂ)) ((s1 : ℂ) - (σ0 : ℂ))
    dsimp only [δ] at h1 h2 htri ⊢; linarith
  have hball_s1_right : Metric.ball (s1 : ℂ) (δ / 2) ⊆ Metric.ball (σ0 : ℂ) r ∩ {z : ℂ | σ0 < z.re} := by
    intro z hz
    have hdist : ‖z - (s1 : ℂ)‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨hball_s1_sub_r (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith), ?_⟩
    have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (s1 : ℂ))) hdist)).1
    dsimp only [Set.mem_ofPred_eq, s1] at this ⊢; linarith
  have hΨ_eq_P_ball : Set.EqOn Ψ (Pf U) (Metric.ball (s1 : ℂ) (δ / 2)) := by
    have hΨ_an : AnalyticOnNhd ℂ Ψ (Metric.ball (s1 : ℂ) (δ / 2)) :=
      (hΨ_diff.mono fun z hz => (hball_s1_right hz).1).analyticOnNhd Metric.isOpen_ball
    have hP_an : AnalyticOnNhd ℂ (Pf U) (Metric.ball (s1 : ℂ) (δ / 2)) :=
      (hP_diff.mono fun z hz => (hball_s1_right hz).2).analyticOnNhd Metric.isOpen_ball
    have hfreq_s1 : ∃ᶠ z in 𝓝[≠] (s1 : ℂ), Ψ z = Pf U z := by
      rw [Filter.frequently_iff]
      intro S hS
      rw [mem_nhdsWithin] at hS
      rcases hS with ⟨V, hVopen, hs1V, hVS⟩
      rcases Metric.isOpen_iff.mp hVopen (s1 : ℂ) hs1V with ⟨ε, hε, hball⟩
      set t : ℝ := s1 + min (ε / 2) (δ / 4)
      have ht_gt : σ0 < t := by dsimp only [t, s1]; linarith [lt_min (show 0 < ε / 2 by positivity) (show 0 < δ / 4 by positivity)]
      have ht_lt1 : t < 1 := by
        have : t ≤ σ0 + δ + δ / 4 := by dsimp only [t, s1]; linarith [min_le_right (ε / 2) (δ / 4)]
        dsimp only [δ] at this; linarith
      have ht_ne : (t : ℂ) ≠ (s1 : ℂ) := fun h => by
        have := congrArg Complex.re h; simp [t] at this
        linarith [lt_min (show 0 < ε / 2 by positivity) (show 0 < δ / 4 by positivity)]
      have ht_in_V : (t : ℂ) ∈ V := hball (by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by dsimp only [t]; linarith [lt_min (show 0 < ε / 2 by positivity) (show 0 < δ / 4 by positivity)])]
        dsimp only [t]; linarith [min_le_left (ε / 2) (δ / 4)])
      refine ⟨(t : ℂ), hVS ⟨ht_in_V, ht_ne⟩, ?_⟩
      have ht_mem_Ω : (t : ℂ) ∈ Ω := ⟨by simpa using ht_gt, fun h => by have := congrArg Complex.re h; simp at this; linarith⟩
      have hζt : riemannZeta (t : ℂ) ≠ 0 := riemannZeta_ne_zero_of_Ioo (by linarith) ht_lt1
      have hΦt : Φ (t : ℂ) = Complex.exp (Pf U (t : ℂ) + Nf U (t : ℂ)) := by
        dsimp only [Φ]
        have h1 := hid_Ω ht_mem_Ω; dsimp only [rhs] at h1
        rw [h1, mul_div_cancel_left₀ _ hζt]; ring
      have hPt : Pf U (t : ℂ) = ((Preal U t : ℝ) : ℂ) := Pf_ofReal_eq hU
      have hNt : Nf U (t : ℂ) = (((Nf U (t : ℂ)).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [Nf_im_eq_zero hU (show 0 < t by linarith)]
      dsimp only [Ψ]
      rw [hΦt, hPt, hNt, ← Complex.ofReal_add, ← Complex.ofReal_exp,
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      push_cast; ring
    exact hΨ_an.eqOn_of_preconnected_of_frequently_eq hP_an (convex_ball (s1 : ℂ) (δ / 2)).isPreconnected
      (Metric.mem_ball_self (by positivity)) hfreq_s1
  -- Cauchy estimate on Ψ at s1 with radius R = 3 * δ
  set R : ℝ := 3 * δ
  have hR_pos : 0 < R := by positivity
  have hΨ_diffCont : DiffContOnCl ℂ Ψ (Metric.ball (s1 : ℂ) R) := by
    refine ⟨hΨ_diff.mono (fun z hz => hball_s1_sub_r (Metric.ball_subset_closedBall hz)), ?_⟩
    rw [closure_ball (s1 : ℂ) hR_pos.ne']
    exact (hΨ_diff.mono hball_s1_sub_r).continuousOn
  have hcomp : IsCompact (Metric.sphere (s1 : ℂ) R) := isCompact_sphere (s1 : ℂ) R
  have hcont_norm : ContinuousOn (fun z => ‖Ψ z‖) (Metric.sphere (s1 : ℂ) R) :=
    continuous_norm.comp_continuousOn ((hΨ_diff.mono (Metric.sphere_subset_closedBall.trans hball_s1_sub_r)).continuousOn)
  obtain ⟨CΨ, hCΨ_bd⟩ := hcomp.exists_bound_of_continuousOn hcont_norm
  set MΨ : ℝ := max CΨ 0
  have hMΨ_nn : 0 ≤ MΨ := le_max_right _ _
  have hCauchy : ∀ k : ℕ, ‖iteratedDeriv k Ψ (s1 : ℂ)‖ ≤ (k.factorial : ℝ) * MΨ / R ^ k := fun k =>
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hΨ_diffCont fun z hz => by
      have h1 := hCΨ_bd z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
  have hderiv_eq_s1 : ∀ k : ℕ, iteratedDeriv k (Pf U) (s1 : ℂ) = iteratedDeriv k Ψ (s1 : ℂ) := by
    intro k
    have hev : Pf U =ᶠ[𝓝 (s1 : ℂ)] Ψ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (show 0 < δ / 2 by positivity)))
        hΨ_eq_P_ball.symm
    exact Filter.EventuallyEq.iteratedDeriv_eq k hev
  -- Bound ∑_{i ∈ F} wP i * (log (MP i))^k * (MP i)^(-s1) ≤ k! * MΨ / R^k
  have hterm_k_bd : ∀ (k : ℕ) (F : Finset (ℕ × ℕ × Bool)),
      ∑ i ∈ F, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)) ≤
        (k.factorial : ℝ) * MΨ / R ^ k := by
    intro k F
    obtain ⟨Ck, hCk_nn, hCk⟩ := log_pow_le k (show 0 < δ / 2 by positivity)
    have hsum_real : Summable (fun i : ℕ × ℕ × Bool => wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ))) := by
      have hdom := (hconv_gt (σ0 + δ / 2) (by linarith)).2.mul_left Ck
      refine Summable.of_nonneg_of_le (fun i => by
        by_cases hu : U i.1 = true
        · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
          exact mul_nonneg (mul_nonneg (wP_nonneg U i) (pow_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) k))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · unfold wP; simp [hu]) (fun i => ?_) hdom
      by_cases hu : U i.1 = true
      · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
        have hMpos : (0 : ℝ) < (MP i : ℝ) := by exact_mod_cast hM1
        have h1 := hCk (MP i) hM1
        have hcomb : ((MP i : ℝ) ^ ((δ / 2) : ℝ)) * ((MP i : ℝ) ^ ((-s1) : ℝ)) =
            ((MP i : ℝ) ^ ((-(σ0 + δ / 2)) : ℝ)) := by
          rw [← Real.rpow_add hMpos]; congr 1; dsimp only [s1]; ring
        calc wP U i * Real.log (MP i : ℝ) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ))
            ≤ wP U i * (Ck * ((MP i : ℝ) ^ ((δ / 2) : ℝ))) * ((MP i : ℝ) ^ ((-s1) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (wP_nonneg U i)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = Ck * (wP U i * (((MP i : ℝ) ^ ((δ / 2) : ℝ)) * ((MP i : ℝ) ^ ((-s1) : ℝ)))) := by ring
          _ = Ck * (wP U i * ((MP i : ℝ) ^ ((-(σ0 + δ / 2)) : ℝ))) := by rw [hcomb]
      · unfold wP; simp [hu]
    have htsum_norm : ∑' i : ℕ × ℕ × Bool, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)) =
        ‖iteratedDeriv k (Pf U) (s1 : ℂ)‖ := by
      rw [Pf_iteratedDeriv hU hconv_gt k (s1 : ℂ) (by simpa using hs1_gt)]
      have hterm_eq : ∀ i : ℕ × ℕ × Bool,
          (wP U i : ℂ) * (-(Real.log (MP i : ℝ) : ℂ)) ^ k * expNeg (MP i) (s1 : ℂ) =
            ((-1 : ℂ) ^ k) * ((wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)) : ℝ) : ℂ) := by
        intro i
        by_cases hu : U i.1 = true
        · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
          rw [expNeg_ofReal hM1, neg_eq_neg_one_mul, mul_pow]
          push_cast; ring
        · unfold wP; simp [hu]
      simp_rw [hterm_eq, tsum_mul_left, ← Complex.ofReal_tsum]
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun i => by
          by_cases hu : U i.1 = true
          · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
            exact mul_nonneg (mul_nonneg (wP_nonneg U i) (pow_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) k))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · unfold wP; simp [hu])]
    have hF_le : ∑ i ∈ F, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)) ≤
        ∑' i : ℕ × ℕ × Bool, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)) :=
      hsum_real.sum_le_tsum F fun i _ => by
        by_cases hu : U i.1 = true
        · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
          exact mul_nonneg (mul_nonneg (wP_nonneg U i) (pow_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) k))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · unfold wP; simp [hu]
    rw [htsum_norm, hderiv_eq_s1 k] at hF_le
    exact hF_le.trans (hCauchy k)
  -- Final Landau contradiction at s2 = σ0 - δ < σ0
  set s2 : ℝ := σ0 - δ
  have hs2_pos : 0 < s2 := by dsimp only [s2, δ]; linarith
  have hs2_lt : s2 < σ0 := by dsimp only [s2]; linarith
  have hs2_summable : Summable (fun i : ℕ × ℕ × Bool => wP U i * ((MP i : ℝ) ^ ((-s2) : ℝ))) := by
    refine summable_of_sum_le (fun i => mul_nonneg (wP_nonneg U i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (c := 3 * MΨ) fun F => ?_
    have hexp_term : ∀ i ∈ F, wP U i * ((MP i : ℝ) ^ ((-s2) : ℝ)) =
        ∑' k : ℕ, ((2 * δ) ^ k / (k.factorial : ℝ)) * (wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ))) := by
      intro i _
      by_cases hu : U i.1 = true
      · have hM1 : 1 ≤ MP i := by have := MP_ge_nine hU i hu; omega
        have hMpos : (0 : ℝ) < (MP i : ℝ) := by exact_mod_cast hM1
        have hpow : ((MP i : ℝ) ^ ((-s2) : ℝ)) = ((MP i : ℝ) ^ ((-s1) : ℝ)) * Real.exp ((2 * δ) * Real.log (MP i : ℝ)) := by
          rw [Real.rpow_def_of_pos hMpos, Real.rpow_def_of_pos hMpos, ← Real.exp_add]
          congr 1; dsimp only [s1, s2]; ring
        rw [hpow, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        dsimp only
        rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1; ext k
        rw [mul_pow]; ring
      · unfold wP; simp [hu]
    have hsum_k_i : ∀ i ∈ F, Summable (fun k : ℕ =>
        ((2 * δ) ^ k / (k.factorial : ℝ)) * (wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)))) := by
      intro i _
      have h1 : Summable (fun k : ℕ => ((2 * δ) * Real.log (MP i : ℝ)) ^ k / (k.factorial : ℝ)) :=
        Real.summable_pow_div_factorial _
      refine (h1.mul_left (wP U i * ((MP i : ℝ) ^ ((-s1) : ℝ)))).congr fun k => ?_
      rw [mul_pow]; ring
    have hswap : ∑ i ∈ F, wP U i * ((MP i : ℝ) ^ ((-s2) : ℝ)) =
        ∑' k : ℕ, ((2 * δ) ^ k / (k.factorial : ℝ)) *
          (∑ i ∈ F, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ))) := by
      rw [Finset.sum_congr rfl hexp_term, ← Summable.tsum_finsetSum hsum_k_i]
      congr 1; ext k; rw [Finset.mul_sum]
    rw [hswap]
    have hdom : Summable (fun k : ℕ => MΨ * (2 / 3 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left MΨ
    have hsum_lhs : Summable (fun k : ℕ => ((2 * δ) ^ k / (k.factorial : ℝ)) *
        (∑ i ∈ F, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)))) := by
      refine (summable_finset_sum_real F hsum_k_i).congr fun k => ?_
      rw [Finset.mul_sum]
    have hterm_le : ∀ k : ℕ,
        ((2 * δ) ^ k / (k.factorial : ℝ)) *
          (∑ i ∈ F, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ))) ≤
        MΨ * (2 / 3 : ℝ) ^ k := by
      intro k
      have h1 := mul_le_mul_of_nonneg_left (hterm_k_bd k F) (show 0 ≤ (2 * δ) ^ k / (k.factorial : ℝ) by positivity)
      refine h1.trans_eq ?_
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hR_eq : R ^ k = (3 : ℝ) ^ k * δ ^ k := by dsimp only [R]; rw [mul_pow]
      have h2d_eq : (2 * δ) ^ k = (2 : ℝ) ^ k * δ ^ k := mul_pow 2 δ k
      rw [hR_eq, h2d_eq, div_pow (2 : ℝ) 3 k]
      have hδ_ne : δ ^ k ≠ 0 := pow_ne_zero k hδ_pos.ne'
      have h3_ne : (3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [hfac_ne, hδ_ne, h3_ne]
    calc ∑' k : ℕ, ((2 * δ) ^ k / (k.factorial : ℝ)) *
            (∑ i ∈ F, wP U i * (Real.log (MP i : ℝ)) ^ k * ((MP i : ℝ) ^ ((-s1) : ℝ)))
        ≤ ∑' k : ℕ, MΨ * (2 / 3 : ℝ) ^ k := hsum_lhs.tsum_le_tsum hterm_le hdom
      _ = MΨ * (1 - 2 / 3 : ℝ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 3 * MΨ := by ring
  have hs2_mem : s2 ∈ convSet U := ⟨hs2_pos, hs2_summable⟩
  have hle_sInf : σ0 ≤ s2 := csInf_le hconv_bdd hs2_mem
  linarith

end RefuteP043

theorem Conjectures.Cuts.Refutee347985ef91f34f4efab65d6 : ¬ (∃ (U : ℕ → Bool) (θ C : ℝ),
  0 < θ ∧ θ < 1 / 4 ∧ 0 < C ∧
  (∀ p : ℕ, U p = true → Nat.Prime p ∧ 2 < p) ∧
  (∀ M : ℝ, ∃ x : ℕ, 2 ≤ x ∧
    M * Real.sqrt (x : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 x).filter (fun p : ℕ => U p = true), Real.log (p : ℝ)) ∧
  let dirMul : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → ℤ) := fun f g n =>
    ∑ k ∈ Nat.divisors n, f k * g (n / k)
  let localH : ℕ → (ℕ → ℤ) := fun p n =>
    let f1 : ℕ → ℤ := fun m => if 1 ≤ m ∧ m = (p + 1) ^ (Nat.log (p + 1) m) then 1 else 0
    let f2 : ℕ → ℤ := fun m => if 1 ≤ m ∧ m = p ^ (Nat.log p m) then (-1 : ℤ) ^ (Nat.log p m) else 0
    dirMul f1 f2 n
  let hPref : ℕ → (ℕ → ℤ) := fun N =>
    Nat.rec (fun n => if n = 1 then (1 : ℤ) else 0)
      (fun k acc => if U (k + 1) = true then dirMul acc (localH (k + 1)) else acc) N
  (∀ x : ℕ, 2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 x, (Int.cast (hPref x n) : ℝ) * ((x / n : ℕ) : ℝ)) - (x : ℝ)|
      ≤ C * Real.rpow (x : ℝ) θ)) := by
  rintro ⟨U, θ, C, hθ0, hθ4, hC0, hU, hM, hE⟩
  exact RefuteP043.main_refutation U θ C hθ0 hθ4 hC0 hU hM hE
