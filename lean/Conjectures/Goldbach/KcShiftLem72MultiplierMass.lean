import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

namespace KcLem72Hunt

open Finset

theorem pi_injective {k : ℕ} (Pf : Fin k → Finset ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Pf i) (Pf j)) (f : Fin k → ℕ)
    (hf : ∀ i, f i ∈ Pf i) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have h1 := hf i
  have h2 := hf j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (hdisj i j hne) h1 h2

theorem primeFactors_prod_fin {k : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (hp : ∀ i, (f i).Prime) : (∏ i, f i).primeFactors = Finset.univ.image f := by
  have h1 : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [h1, Nat.primeFactors_prod]
  intro p hpm
  rw [Finset.mem_image] at hpm
  obtain ⟨i, -, rfl⟩ := hpm
  exact hp i

theorem sum_image_prod {k : ℕ} (Pf : Fin k → Finset ℕ) (hprime : ∀ i, ∀ p ∈ Pf i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Pf i) (Pf j)) (g : ℕ → ℝ) :
    ∑ a ∈ (Fintype.piFinset Pf).image (fun f => ∏ i, f i),
        (1 / ((a : ℕ) : ℝ)) * ∏ p ∈ a.primeFactors, g p
      = ∏ i, ∑ p ∈ Pf i, (1 / (p : ℝ)) * g p := by
  have hmem : ∀ f ∈ Fintype.piFinset Pf, ∀ i, f i ∈ Pf i :=
    fun f hf => Fintype.mem_piFinset.mp hf
  have hinj : ∀ f ∈ Fintype.piFinset Pf, Function.Injective f :=
    fun f hf => pi_injective Pf hdisj f (hmem f hf)
  have hpf : ∀ f ∈ Fintype.piFinset Pf, (∏ i, f i).primeFactors = Finset.univ.image f :=
    fun f hf => primeFactors_prod_fin f (hinj f hf) (fun i => hprime i _ (hmem f hf i))
  have hprodinj : ∀ f ∈ Fintype.piFinset Pf, ∀ f' ∈ Fintype.piFinset Pf,
      ∏ i, f i = ∏ i, f' i → f = f' := by
    intro f hf f' hf' heq
    have himg : Finset.univ.image f = Finset.univ.image f' := by
      rw [← hpf f hf, ← hpf f' hf', heq]
    funext i
    have hmi : f i ∈ Finset.univ.image f' := by
      rw [← himg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    rw [Finset.mem_image] at hmi
    obtain ⟨j, -, hj⟩ := hmi
    by_cases hij : i = j
    · subst hij
      exact hj.symm
    · exfalso
      have h1 := hmem f hf i
      have h2 := hmem f' hf' j
      rw [hj] at h2
      exact Finset.disjoint_left.mp (hdisj i j hij) h1 h2
  rw [Finset.sum_image (fun f hf f' hf' h => hprodinj f hf f' hf' h), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [hpf f hf, Finset.prod_image (fun a _ b _ h => hinj f hf h), Nat.cast_prod, one_div,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [one_div]

/-! ## A product of nearly equal factors -/

theorem prod_close_finset {ι : Type} (s : Finset ι) (σ : ι → ℝ) (c e : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (h : ∀ i ∈ s, |σ i - c| ≤ e) :
    |∏ i ∈ s, σ i - c ^ s.card| ≤ (s.card : ℝ) * 2 ^ s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have iha := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hσa := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have e1 : σ a * ∏ i ∈ s, σ i - c ^ (s.card + 1)
        = σ a * (∏ i ∈ s, σ i - c ^ s.card) + (σ a - c) * c ^ s.card := by ring
    rw [e1]
    have hσabs : |σ a| ≤ 2 := by
      have h' := abs_le.mp hσa
      rw [abs_le]
      constructor <;> linarith
    have hcn : |c ^ s.card| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hc0 _)]
      exact pow_le_one₀ hc0 hc1
    have h2n : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    have h3 : e ≤ 2 ^ s.card * e := le_mul_of_one_le_left he0 h2n
    have t1 : |σ a * (∏ i ∈ s, σ i - c ^ s.card)| ≤ 2 * ((s.card : ℝ) * 2 ^ s.card * e) := by
      rw [abs_mul]
      exact mul_le_mul hσabs iha (abs_nonneg _) (by norm_num)
    have t2 : |(σ a - c) * c ^ s.card| ≤ e * 1 := by
      rw [abs_mul]
      exact mul_le_mul hσa hcn (abs_nonneg _) he0
    have t3 := abs_add_le (σ a * (∏ i ∈ s, σ i - c ^ s.card)) ((σ a - c) * c ^ s.card)
    have t4 : 2 * ((s.card : ℝ) * 2 ^ s.card * e) + e * 1
        ≤ ((s.card + 1 : ℕ) : ℝ) * 2 ^ (s.card + 1) * e := by
      push_cast
      rw [pow_succ]
      nlinarith [h3]
    linarith

theorem prod_close {k : ℕ} (σ : Fin k → ℝ) (c e : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (h : ∀ i, |σ i - c| ≤ e) :
    |∏ i, σ i - c ^ k| ≤ (k : ℝ) * 2 ^ k * e := by
  have := prod_close_finset (Finset.univ : Finset (Fin k)) σ c e hc0 hc1 he0 he1
    (fun i _ => h i)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem pow_card_le_prod_real {ι : Type} (s : Finset ι) (f : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, b ≤ f i) : b ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) (pow_nonneg hb _)
      (hb.trans (h a (Finset.mem_insert_self a s)))


/-! ## Prime sums between `y` and `y ^ 2` under the Riemann hypothesis -/

noncomputable def twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1

theorem twin_unit (n : ℕ) : 0 ≤ twin n ∧ twin n ≤ 1 := by
  unfold twin
  split_ifs with h
  · have hh : 2 < (n:ℝ) := by exact_mod_cast h.2
    constructor
    · have hpos : 0 < ((n:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
      have hle : 1 / ((n:ℝ)-1)^2 ≤ 1 := (div_le_iff₀ hpos).mpr (by nlinarith)
      linarith
    · have := sq_nonneg ((n:ℝ)-1)
      linarith [one_div_nonneg.mpr this]
  · norm_num

private theorem range_lower (k : ℕ) :
    ((k:ℝ)+2)/(2*((k:ℝ)+1)) ≤ ∏ n ∈ range (k+3), twin n := by
  induction k with
  | zero => norm_num [Finset.prod_range_succ, twin]
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, prod_range_succ]
    have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    let a : ℝ := (k:ℝ)+2
    have ap : 0 < a := by dsimp [a]; linarith
    have lo : 1-1/a^2 ≤ twin (k+3) := by
      unfold twin
      split_ifs
      · push_cast
        have eqn : (k:ℝ)+3-1 = a := by dsimp [a]; ring
        rw [eqn]
      · linarith [one_div_nonneg.mpr (sq_nonneg a)]
    have first : 0 ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by positivity
    have factor : 0 ≤ 1-1/a^2 := by
      have h1 : 1 ≤ a^2 := by dsimp [a]; nlinarith [sq_nonneg (k:ℝ)]
      linarith [(div_le_iff₀ (sq_pos_of_pos ap)).mpr (by linarith : (1:ℝ) ≤ 1*a^2)]
    calc
      _ = (((k:ℝ)+2)/(2*((k:ℝ)+1))) * (1-1/a^2) := by
        dsimp [a]
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih lo factor (first.trans ih)

theorem twin_convergence :
    Multipliable twin ∧ (1/2:ℝ) ≤ ∏' n, twin n := by
  let F := fun (s : Finset ℕ) => ∏ i ∈ s, twin i
  have anti : Antitone F := Finset.prod_anti_set_of_le_one₀
    (fun n => (twin_unit n).1) (fun n => (twin_unit n).2)
  have lower (s : Finset ℕ) : (1/2:ℝ) ≤ F s := by
    let k := s.sup id
    have inc : s ⊆ range (k+3) := by
      intro n hn
      have hk : n ≤ k := Finset.le_sup (f := id) hn
      exact mem_range.mpr (by omega)
    have hfrac : (1/2:ℝ) ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact hfrac.trans ((range_lower k).trans (anti inc))
  have bd : BddBelow (Set.range F) := ⟨1/2,fun _ ⟨s,hs⟩ => hs ▸ lower s⟩
  have hprod : HasProd twin (⨅ s, F s) := tendsto_atTop_ciInf anti bd
  exact ⟨hprod.multipliable, hprod.tprod_eq ▸ le_ciInf lower⟩

theorem band_bound : ∃ D : ℝ, 0 < D ∧ ∀ y : ℝ, 4 ≤ y → ∀ Pf : Finset ℕ,
    (∀ p : ℕ, p ∈ Pf ↔ Nat.Prime p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y ^ 2) →
    |(∑ p ∈ Pf, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2|
      ≤ D / Real.log y := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨6 * C + 2, by linarith, ?_⟩
  intro y hy Pf hmem
  have hy0 : (0:ℝ) < y := by linarith
  have hy2 : (2:ℝ) ≤ y := by linarith
  have hyz : y ≤ y ^ 2 := by nlinarith
  have hly1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  have hly : 0 < Real.log y := by linarith
  have hlz : Real.log (y ^ 2) = 2 * Real.log y := by
    rw [Real.log_pow]; norm_num
  have hllz : Real.log (Real.log (y ^ 2)) = Real.log 2 + Real.log (Real.log y) := by
    rw [hlz, Real.log_mul (by norm_num) hly.ne']
  have hsub : ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊ ⊆
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ := by
    intro p hp
    simp only [ErdosStraus.PrimeEstimates.Mertens.primesUpTo, mem_filter, mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.succ_le_succ (Nat.floor_le_floor hyz)), hp.2⟩
  have hPf : Pf = ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y ^ 2⌋₊ \
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊y⌋₊ := by
    ext p
    rw [hmem, mem_sdiff]
    simp only [ErdosStraus.PrimeEstimates.Mertens.primesUpTo, mem_filter, mem_range,
      Nat.lt_succ_iff]
    rw [Nat.le_floor_iff (by positivity), Nat.le_floor_iff hy0.le]
    constructor
    · rintro ⟨hp, h1, h2⟩
      exact ⟨⟨h2, hp⟩, fun h => absurd h.1 (not_le.mpr h1)⟩
    · rintro ⟨⟨h2, hp⟩, h3⟩
      exact ⟨hp, lt_of_not_ge (fun h => h3 ⟨h, hp⟩), h2⟩
  have hVeq : ∑ p ∈ Pf, (1 / (p : ℝ)) =
      ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊y ^ 2⌋₊
      - ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊y⌋₊ := by
    have := Finset.sum_sdiff hsub (f := fun p : ℕ => 1 / (p : ℝ))
    simp only [ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum]
    rw [hPf]
    linarith
  have h1 := hM y hy2
  have h2 := hM (y ^ 2) (by nlinarith)
  rw [hlz, Real.log_mul (by norm_num) hly.ne'] at h2
  have e1 : C / (2 * Real.log y) ≤ C / Real.log y :=
    div_le_div_of_nonneg_left hC.le hly (by linarith)
  have hVl : |∑ p ∈ Pf, (1 / (p : ℝ)) - Real.log 2| ≤ 2 * C / Real.log y := by
    rw [hVeq]
    have e2 : 2 * C / Real.log y = C / Real.log y + C / Real.log y := by ring
    rw [e2]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hterm : ∀ p ∈ Pf, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))
      = 1 / (p : ℝ) + (1 / (p : ℝ)) * (1 / ((p : ℝ) - 2)) := by
    intro p hp
    have hp4 : 4 < (p : ℝ) := lt_of_le_of_lt hy ((hmem p).mp hp).2.1
    have hpa : (p : ℝ) ≠ 0 := by linarith
    have hpb : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hsplit : ∑ p ∈ Pf, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))
      = ∑ p ∈ Pf, (1 / (p : ℝ)) + ∑ p ∈ Pf, (1 / (p : ℝ)) * (1 / ((p : ℝ) - 2)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hW0 : 0 ≤ ∑ p ∈ Pf, (1 / (p : ℝ)) * (1 / ((p : ℝ) - 2)) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp4 : 4 < (p : ℝ) := lt_of_le_of_lt hy ((hmem p).mp hp).2.1
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity
  have hW1 : ∑ p ∈ Pf, (1 / (p : ℝ)) * (1 / ((p : ℝ) - 2))
      ≤ (∑ p ∈ Pf, (1 / (p : ℝ))) * (1 / (y - 2)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have hpy := ((hmem p).mp hp).2.1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hV0 : 0 ≤ ∑ p ∈ Pf, (1 / (p : ℝ)) := Finset.sum_nonneg (fun p _ => by positivity)
  have hy2' : 1 / (y - 2) ≤ 2 / Real.log y := by
    have hlog := Real.log_le_sub_one_of_pos hy0
    rw [div_le_div_iff₀ (by linarith) hly]
    linarith
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hsplit]
  set W := ∑ p ∈ Pf, (1 / (p : ℝ)) * (1 / ((p : ℝ) - 2)) with hW
  set V := ∑ p ∈ Pf, (1 / (p : ℝ)) with hV
  set t := 1 / Real.log y with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hly]; exact hly1
  have e2 : 2 * C / Real.log y = 2 * C * t := by rw [ht]; ring
  have e3 : 2 / Real.log y = 2 * t := by rw [ht]; ring
  have e4 : (6 * C + 2) / Real.log y = (6 * C + 2) * t := by rw [ht]; ring
  rw [e2] at hVl
  rw [e3] at hy2'
  rw [e4]
  have hVub : V ≤ 1 + 2 * C := by
    rw [abs_le] at hVl
    nlinarith
  have hW2 : W ≤ (1 + 2 * C) * (2 * t) :=
    hW1.trans (mul_le_mul hVub hy2' (by positivity) (by linarith))
  rw [abs_le] at hVl ⊢
  constructor <;> nlinarith

theorem tail_bounds {k : ℕ} (hk : 1 ≤ k) (σ : Fin k → ℝ) (SN D ℓ : ℝ) (hS1 : 1 ≤ SN)
    (hD : 0 < D) (hℓ : 0 < ℓ)
    (he1 : D / ℓ ≤ 1 / 6) (hσ : ∀ i, |σ i - Real.log 2| ≤ D / ℓ) :
    |SN * ∏ i, σ i - (Real.log 2) ^ k * SN|
        ≤ ((k : ℝ) * 2 ^ k * D / (Real.log 2) ^ k) * (Real.log 2) ^ k * SN / ℓ ∧
      ((2 : ℝ) ^ (-(k : ℝ)) ≤ SN * ∏ i, σ i ∧ SN * ∏ i, σ i ≤ 2 * SN) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2a := Real.log_two_lt_d9
  have hl2b := Real.log_two_gt_d9
  have he0 : 0 ≤ D / ℓ := by positivity
  have hS0 : 0 ≤ SN := by linarith
  have hb : ∀ i, 1 / 2 ≤ σ i ∧ σ i ≤ 1 := by
    intro i
    have := abs_le.mp (hσ i)
    constructor <;> linarith [this.1, this.2]
  refine ⟨?_, ?_, ?_⟩
  · have hpc := prod_close σ (Real.log 2) (D / ℓ) hlog2.le (by linarith) he0 (by linarith) hσ
    rw [show SN * ∏ i, σ i - Real.log 2 ^ k * SN = SN * (∏ i, σ i - Real.log 2 ^ k) by ring,
      abs_mul, abs_of_nonneg hS0]
    have hl2k : (Real.log 2) ^ k ≠ 0 := (pow_pos hlog2 k).ne'
    calc SN * |∏ i, σ i - Real.log 2 ^ k| ≤ SN * ((k : ℝ) * 2 ^ k * (D / ℓ)) :=
          mul_le_mul_of_nonneg_left hpc hS0
      _ = _ := by field_simp
  · have hp : (1 / 2 : ℝ) ^ k ≤ ∏ i, σ i := by
      have := pow_card_le_prod_real (Finset.univ : Finset (Fin k)) σ (1 / 2) (by norm_num)
        (fun i _ => (hb i).1)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have h2 : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2 : ℝ) ^ k := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div_pow, one_div]
    rw [h2]
    have hp0 : 0 ≤ ∏ i, σ i := Finset.prod_nonneg (fun i _ => by linarith [(hb i).1])
    nlinarith
  · have hp1 : ∏ i, σ i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => by linarith [(hb i).1]) (fun i _ => (hb i).2)
    nlinarith

end KcLem72Hunt

theorem Conjectures.Goldbach.KcShiftLem72MultiplierMass : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Pi := fun (k : ℕ) (B x : ℝ) (i : Fin k) => (Finset.Icc 1 (Nat.ceil ((Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)))).filter (fun p : ℕ => Nat.Prime p ∧ (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧ (p : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)); ∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 2 ≤ B → ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    (∑ a ∈ mset k B x, Sa N a / (a : ℝ) = S N * ∏ i : Fin k, ∑ p ∈ Pi k B x i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2))) ∧
    (|∑ a ∈ mset k B x, Sa N a / (a : ℝ) - (Real.log 2) ^ k * S N| ≤ C * (Real.log 2) ^ k * S N / Real.log (Real.log x)) ∧
    ((2 : ℝ) ^ (-(k : ℝ)) ≤ ∑ a ∈ mset k B x, Sa N a / (a : ℝ) ∧ ∑ a ∈ mset k B x, Sa N a / (a : ℝ) ≤ 2 * S N)) := by
  intro mult mset S Sa Pi k hk B hB N hN0 hNe
  obtain ⟨D, hD, hband⟩ := KcLem72Hunt.band_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS1 : 1 ≤ S N := by
    have hT := KcLem72Hunt.twin_convergence.2
    unfold KcLem72Hunt.twin at hT
    have hf : 1 ≤ ∏ p ∈ N.natAbs.primeFactors,
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      apply Finset.one_le_prod₀
      intro p hp
      split_ifs with h
      · have hh : 2 < (p : ℝ) := by exact_mod_cast h
        rw [le_div_iff₀ (by linarith)]
        linarith
      · exact le_refl 1
    have hm := mul_le_mul hT hf (by norm_num) (by linarith)
    simp only [S]
    nlinarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(k : ℝ) * 2 ^ k * D / (Real.log 2) ^ k,
    div_pos (mul_pos (mul_pos hk0 (by positivity)) hD) (pow_pos hlog2 k),
    Real.exp (Real.exp (6 * D + 100)), ?_, ?_⟩
  · have h1 := Real.add_one_le_exp (Real.exp (6 * D + 100))
    have h2 := Real.add_one_le_exp (6 * D + 100)
    linarith
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLA : Real.exp (6 * D + 100) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hL10 : 10 ≤ Real.log x := by
    have := Real.add_one_le_exp (6 * D + 100); linarith
  have hL0 : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hlL : 6 * D + 100 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLA
  have hlL0 : 0 < Real.log (Real.log x) := by linarith
  have he1 : D / Real.log (Real.log x) ≤ 1 / 6 := by
    rw [div_le_iff₀ hlL0]; linarith
  have hexp : ∀ i : ℕ, (2 : ℝ) ≤ (7 : ℝ) ^ i * B := by
    intro i
    have : (1 : ℝ) ≤ 7 ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  have hgap : ∀ i j : ℕ, i < j → 2 * (7 : ℝ) ^ i * B ≤ (7 : ℝ) ^ j * B := by
    intro i j hij
    have h1 : (7 : ℝ) ^ (i + 1) ≤ 7 ^ j := pow_le_pow_right₀ (by norm_num) hij
    rw [pow_succ] at h1
    have : (0 : ℝ) < 7 ^ i := by positivity
    nlinarith
  have hyL : ∀ i : ℕ, Real.log x ≤ Real.log x ^ ((7 : ℝ) ^ i * B) := by
    intro i
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ (7 : ℝ) ^ i * B by
      linarith [hexp i])
    rwa [Real.rpow_one] at h
  have hmemPi : ∀ (i : Fin k) (p : ℕ), p ∈ Pi k B x i ↔ Nat.Prime p ∧
      Real.log x ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.log x ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
    intro i p
    simp only [Pi, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨⟨h.1.one_le, Nat.cast_le.mp (h.2.2.trans (Nat.le_ceil _))⟩, h⟩
  have hprime : ∀ i, ∀ p ∈ Pi k B x i, p.Prime := fun i p hp => ((hmemPi i p).mp hp).1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pi k B x i) (Pi k B x j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (hmemPi i p).mp hpi
    have hj := (hmemPi j p).mp hpj
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hi.2.2, hj.2.1]
    · have := Real.rpow_le_rpow_of_exponent_le hL1 (hgap _ _ hlt)
      linarith [hj.2.2, hi.2.1]
  have hmset : mset k B x =
      (Fintype.piFinset (fun i => Pi k B x i)).image (fun f => ∏ i, f i) := by
    ext a
    simp only [mset, mult, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, f, hfp, hfI, rfl⟩
      exact ⟨f, fun i => (hmemPi i (f i)).mpr ⟨hfp i, hfI i⟩, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      have hfi := fun i => (hmemPi i (f i)).mp (hf i)
      refine ⟨?_, f, fun i => (hfi i).1, fun i => (hfi i).2, rfl⟩
      apply Nat.lt_succ_of_le
      have hb : ((∏ i, f i : ℕ) : ℝ) ≤ Real.log x ^ (((7 : ℝ) ^ k - 1) * B / 3) := by
        rw [Nat.cast_prod]
        calc ∏ i, ((f i : ℕ) : ℝ) ≤ ∏ i : Fin k, Real.log x ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
              Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfi i).2.2)
          _ = Real.log x ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) :=
              (Real.rpow_sum_of_pos hL0 _ _).symm
          _ = _ := by
              congr 1
              rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
                ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
              ring
      exact_mod_cast hb.trans (Nat.le_ceil _)
  have hpf2 : ∀ a ∈ (Fintype.piFinset (fun i => Pi k B x i)).image (fun f => ∏ i, f i),
      ∀ p ∈ a.primeFactors, 2 < p := by
    intro a ha p hp
    rw [Finset.mem_image] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    rw [Fintype.mem_piFinset] at hf
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd
    have hfi := (hmemPi i (f i)).mp (hf i)
    have heq : p = f i := (Nat.prime_dvd_prime_iff_eq hpp hfi.1).mp hi
    have : (2 : ℝ) < p := by
      rw [heq]; linarith [hfi.2.1, hyL (i : ℕ)]
    exact_mod_cast this
  have hsumeq : ∑ a ∈ mset k B x, Sa N a / (a : ℝ) = S N * ∏ i : Fin k,
      ∑ p ∈ Pi k B x i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) := by
    rw [hmset]
    have h1 : ∀ a ∈ (Fintype.piFinset (fun i => Pi k B x i)).image (fun f => ∏ i, f i),
        Sa N a / (a : ℝ) = S N * ((1 / (a : ℝ)) *
          ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      intro a ha
      have hc : ∏ p ∈ a.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
          = ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        Finset.prod_congr rfl (fun p hp => if_pos (hpf2 a ha p hp))
      simp only [Sa]
      rw [hc]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      KcLem72Hunt.sum_image_prod _ hprime hdisj]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => Finset.sum_congr rfl (fun p _ => ?_))
    rw [div_mul_div_comm, one_mul]
  have hσ : ∀ i : Fin k, |(∑ p ∈ Pi k B x i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)))
      - Real.log 2| ≤ D / Real.log (Real.log x) := by
    intro i
    have hy4 : 4 ≤ Real.log x ^ ((7 : ℝ) ^ (i : ℕ) * B) := by linarith [hyL (i : ℕ)]
    have hsq : (Real.log x ^ ((7 : ℝ) ^ (i : ℕ) * B)) ^ 2
        = Real.log x ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL0.le]
      congr 1
      ring
    have hb := hband _ hy4 (Pi k B x i) (fun p => by rw [hsq, hmemPi i p])
    have hconv : ∑ p ∈ Pi k B x i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2))
        = ∑ p ∈ Pi k B x i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [div_mul_div_comm, one_mul]
    rw [hconv]
    refine hb.trans ?_
    rw [Real.log_rpow hL0]
    apply div_le_div_of_nonneg_left hD.le hlL0
    nlinarith [hexp (i : ℕ)]
  have ht := KcLem72Hunt.tail_bounds hk
    (fun i : Fin k => ∑ p ∈ Pi k B x i, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)))
    (S N) D (Real.log (Real.log x)) hS1 hD hlL0 he1 hσ
  rw [hsumeq]
  exact ⟨rfl, ht.1, ht.2⟩
