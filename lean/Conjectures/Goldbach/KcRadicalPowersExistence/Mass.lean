import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcRadicalPowersExistence.Moment
import Conjectures.Goldbach.KcRadicalPowersExistence.Endpoint
/- Seven-band factors and finite-sum lemmas adapted from Apache-2.0 KcTargetThm113Powers, commit 9d7c816543267e73ed4fd1811d920c8b506267dd. -/
/- Source of the following finite-sum lemmas: Conjectures/Goldbach/KcTargetLem105MainTerm.lean
   in the project baseline ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
   They are replayed here directly to keep the analytic inputs elementary. -/
namespace GoldbachPowers113.SevenMass
open Finset

private lemma kc_sqf_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab)
  · intro i hi
    exact (hs i hi).prime.irreducible.squarefree

private lemma kc_comb (k N : ℕ) (P : Fin k → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N) (F : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)), F a)
      = ∑ f ∈ Fintype.piFinset P, F (∏ i, f i) := by
  -- facts on f in piFinset
  have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hi := Fintype.mem_piFinset.mp hf i
    have hj := Fintype.mem_piFinset.mp hf j
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
  have hprime : ∀ f ∈ Fintype.piFinset P, ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro f hf p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hP i _ (Fintype.mem_piFinset.mp hf i)
  have hprodeq : ∀ f ∈ Fintype.piFinset P, ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    intro f hf
    rw [Finset.prod_image (fun x _ y _ h => hinj f hf h)]
  have hpf : ∀ f ∈ Fintype.piFinset P, (∏ i, f i).primeFactors = Finset.univ.image f := by
    intro f hf
    rw [hprodeq f hf, Nat.primeFactors_prod (hprime f hf)]
  have hfilt : ∀ f ∈ Fintype.piFinset P, ∀ i, (Finset.univ.image f).filter (fun ℓ => ℓ ∈ P i) = {f i} := by
    intro f hf i
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      by_contra hne
      have hji : j ≠ i := fun h => hne (h ▸ rfl)
      exact Finset.disjoint_left.mp (hdisj j i hji) (Fintype.mem_piFinset.mp hf j) hj
    · rintro rfl
      exact ⟨⟨i, rfl⟩, Fintype.mem_piFinset.mp hf i⟩
  symm
  refine Finset.sum_nbij' (fun f => ∏ i, f i)
    (fun a i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hbound f hf'⟩, ?_, ?_, ?_⟩
    · rw [hprodeq f hf']
      exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime f hf' p hp).ne_zero))
    · rw [hprodeq f hf']; exact kc_sqf_prod _ (hprime f hf')
    · rw [hpf f hf', Finset.card_image_of_injective _ (hinj f hf')]; simp
    · intro i; rw [hpf f hf', hfilt f hf' i]; simp
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (ha.2.2.2 i)
    rw [hx, Finset.sum_singleton]
    have : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
    exact (Finset.mem_filter.mp this).2
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    funext i
    show (∑ p ∈ (∏ i, f i).primeFactors.filter (fun ℓ => ℓ ∈ P i), p) = f i
    rw [hpf f hf', hfilt f hf' i, Finset.sum_singleton]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨-, hsq, hcard, hone⟩ := ha
    set g : Fin k → ℕ := fun i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p with hg
    have hgmem : ∀ i, g i ∈ a.primeFactors ∧ g i ∈ P i := by
      intro i
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hone i)
      have hxm : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
      have : g i = x := by simp only [hg]; rw [hx, Finset.sum_singleton]
      rw [this]; exact Finset.mem_filter.mp hxm
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h1 := (hgmem i).2
      rw [hij] at h1
      exact Finset.disjoint_left.mp (hdisj i j hne) h1 (hgmem j).2
    have himg : Finset.univ.image g = a.primeFactors := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact (hgmem i).1
      · rw [Finset.card_image_of_injective _ hginj, hcard]; simp
    show ∏ i, g i = a
    rw [show ∏ i, g i = ∏ p ∈ Finset.univ.image g, p from (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun x _ y _ h => hginj h)).symm, himg, Nat.prod_primeFactors_of_squarefree hsq]
  · intro f hf
    rfl

private lemma kc_single (N : ℕ) (hN : 1 ≤ N) (y : ℝ) (hy : 3 ≤ y) (hyN : y ^ 2 ≤ (N : ℝ)) :
    |(∑ p ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ)) - Real.log 2|
      ≤ |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2|
        + Real.log N / (y * Real.log y) + 6 / y := by
  set Q := (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) with hQ
  set P := (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2) with hPdef
  have hy0 : 0 < y := by linarith
  have hy2 : 0 ≤ y ^ 2 := by positivity
  have hPQ : P = Q.filter (fun p => ¬ p ∣ N) := by
    ext p
    simp only [hPdef, hQ, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hp, hd, hlt, hle⟩
      exact ⟨⟨⟨h1, Nat.le_floor hle⟩, hp, hlt⟩, hd⟩
    · rintro ⟨⟨⟨h1, hfl⟩, hp, hlt⟩, hd⟩
      have hle : (p : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff hy2).mp hfl
      refine ⟨⟨h1, ?_⟩, hp, hd, hlt, hle⟩
      exact_mod_cast hle.trans hyN
  have hge3 : ∀ p ∈ Q, (3 : ℝ) < p := by
    intro p hp
    exact lt_of_le_of_lt hy (Finset.mem_filter.mp hp).2.2
  have hsplit : ∀ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    rw [hPQ] at hp
    have h3 := hge3 p (Finset.mem_filter.mp hp).1
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hQs : ∑ p ∈ Q, (1 : ℝ) / p = ∑ p ∈ P, (1 : ℝ) / p + ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p := by
    rw [hPQ, add_comm]; exact (Finset.sum_filter_add_sum_filter_not Q _ _).symm
  -- divisor part
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hdiv : 0 ≤ ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ∧
      ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ≤ Real.log N / (y * Real.log y) := by
    constructor
    · apply Finset.sum_nonneg; intro p hp; positivity
    have h1 : ∀ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ≤ Real.log p / (y * Real.log y) := by
      intro p hp
      have hpQ := (Finset.mem_filter.mp hp).1
      have hyp : y < p := (Finset.mem_filter.mp hpQ).2.2
      have hlog : Real.log y ≤ Real.log p := Real.log_le_log hy0 hyp.le
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      calc 1 * (y * Real.log y) ≤ (p : ℝ) * Real.log p := by
            rw [one_mul]; exact mul_le_mul hyp.le hlog hlogy.le (by linarith)
        _ = Real.log p * p := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : Q.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
      intro p hp
      have hpQ := (Finset.mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpQ).2.1, (Finset.mem_filter.mp hp).2, by omega⟩
    calc ∑ p ∈ Q.filter (fun p => p ∣ N), Real.log p ≤ ∑ p ∈ N.primeFactors, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p _ _; exact Real.log_natCast_nonneg p
      _ = Real.log (∏ p ∈ N.primeFactors, p : ℕ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log N := by
          apply Real.log_le_log
          · exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
          · exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  -- square part
  have hsq : 0 ≤ ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ∧ ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 6 / y := by
    have hP3 : ∀ p ∈ P, (3 : ℝ) < p := by
      intro p hp; rw [hPQ] at hp; exact hge3 p (Finset.mem_filter.mp hp).1
    constructor
    · apply Finset.sum_nonneg; intro p hp
      have := hP3 p hp
      apply div_nonneg zero_le_one; apply mul_nonneg <;> linarith
    have hb : ∀ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have := hP3 p hp
      rw [div_le_iff₀ (by nlinarith)]
      field_simp
      nlinarith
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    have hsub : P ⊆ Finset.Ioo (Nat.floor y) (N + 1) := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      rw [Finset.mem_Ioo]
      refine ⟨?_, by have := (Finset.mem_Icc.mp hm.1).2; omega⟩
      exact (Nat.floor_lt hy0.le).mpr hm.2.2.2.1
    have h2 := sum_Ioo_inv_sq_le (α := ℝ) (Nat.floor y) (N + 1)
    have h3 : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Finset.Ioo (Nat.floor y) (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h4 : 2 / ((Nat.floor y : ℝ) + 1) ≤ 2 / y := by
      apply div_le_div_of_nonneg_left (by norm_num) hy0 (Nat.lt_floor_add_one y).le
    calc 3 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 3 * (2 / y) := by linarith
      _ = 6 / y := by ring
  have hQs' : ∑ p ∈ P, (1 : ℝ) / p = ∑ p ∈ Q, (1 : ℝ) / p - ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p := by
    linarith
  rw [hQs']
  rw [abs_le]
  constructor
  · have h := neg_abs_le (∑ p ∈ Q, (1 : ℝ) / p - Real.log 2)
    linarith [hdiv.1, hdiv.2, hsq.1, hsq.2]
  · have h := le_abs_self (∑ p ∈ Q, (1 : ℝ) / p - Real.log 2)
    linarith [hdiv.1, hdiv.2, hsq.1, hsq.2]

private lemma kc_prodpert (c ε : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, |x i - c| ≤ ε) →
      |∏ i, x i - c ^ n| ≤ n * 2 ^ n * ε := by
  intro n
  induction n with
  | zero => intro x _; rw [Fin.prod_univ_zero]; simp
  | succ n ih =>
    intro x hx
    rw [Fin.prod_univ_succ, pow_succ]
    have h0 := hx 0
    have hrest := ih (fun i => x i.succ) (fun i => hx i.succ)
    have hx0 : |x 0| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (x 0) c
      rw [abs_of_nonneg hc0] at this; linarith
    have hcn : |c ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hc0 n)]; exact pow_le_one₀ hc0 hc1
    have key : x 0 * ∏ i : Fin n, x i.succ - c ^ n * c
        = x 0 * (∏ i : Fin n, x i.succ - c ^ n) + c ^ n * (x 0 - c) := by ring
    rw [key]
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc |x 0 * (∏ i : Fin n, x i.succ - c ^ n) + c ^ n * (x 0 - c)|
        ≤ |x 0| * |∏ i : Fin n, x i.succ - c ^ n| + |c ^ n| * |x 0 - c| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ 2 * (n * 2 ^ n * ε) + 1 * ε := by
          gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * ε := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by positivity : (0:ℝ) ≤ 2 ^ n)) he0]

private lemma kc_eval (k : ℕ) (f : Fin k → ℕ) (hinj : Function.Injective f) (hp : ∀ i, (f i).Prime) (S : ℝ) :
    S * (∏ p ∈ (∏ i, f i).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / ((∏ i, f i : ℕ) : ℝ)
      = S * ∏ i, (((f i : ℝ) - 1) / ((f i : ℝ) - 2) / (f i : ℝ)) := by
  have hprime : ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro p hp'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact hp i
  have hprodeq : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    rw [Finset.prod_image (fun x _ y _ h => hinj h)]
  have hpf : (∏ i, f i).primeFactors = Finset.univ.image f := by
    rw [hprodeq, Nat.primeFactors_prod hprime]
  rw [hpf, Finset.prod_image (fun x _ y _ h => hinj h), Nat.cast_prod, mul_div_assoc,
    ← Finset.prod_div_distrib]

open ErdosStraus.PrimeEstimates.Mertens Filter

private noncomputable def raw (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), 1 / (p : ℝ)

private theorem raw_eq {y : ℝ} (hy : 2 ≤ y) :
    raw y = primeReciprocalSum ⌊y ^ 2⌋₊ - primeReciprocalSum ⌊y⌋₊ := by
  have hss : primesUpTo ⌊y⌋₊ ⊆ primesUpTo ⌊y ^ 2⌋₊ := by
    intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, hp.2.trans (Nat.floor_mono (by nlinarith))⟩
  have hset : (Finset.Icc 1 ⌊y^2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)) =
      primesUpTo ⌊y^2⌋₊ \ primesUpTo ⌊y⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · rintro ⟨⟨_, hu⟩, hp, hl⟩
      exact ⟨⟨hp,hu⟩, fun h => (Nat.floor_lt (by linarith : 0 ≤ y)).2 hl |>.not_ge h.2⟩
    · rintro ⟨⟨hp,hu⟩,hn⟩
      refine ⟨⟨hp.pos,hu⟩,hp,(Nat.floor_lt (by linarith : 0 ≤ y)).1 ?_⟩
      exact lt_of_not_ge (fun hc => hn ⟨hp,hc⟩)
  rw [raw, hset, primeReciprocalSum, primeReciprocalSum, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hss

/-- The constant in Mertens' second theorem cancels between endpoints. -/
private theorem raw_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    |raw y - Real.log 2| ≤ 2 * C / Real.log y := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  refine ⟨C,hC,fun y hy => ?_⟩
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h1 := hM y hy
  have h2 := hM (y ^ 2) (by nlinarith)
  rw [Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  rw [Real.log_mul (by norm_num) hly.ne'] at h2
  have hdiv : C / (2 * Real.log y) ≤ C / Real.log y :=
    div_le_div_of_nonneg_left hC.le hly (by linarith)
  rw [raw_eq hy, abs_le]
  have h₁ := abs_le.mp h1
  have h₂ := abs_le.mp h2
  constructor <;> linarith [show 2 * C / Real.log y = 2 * (C / Real.log y) by ring]

/-- For the seven marked intervals, the multiplier mass is within one eighth
of its main term. The assertion is uniform in any positive normalization S. -/
theorem seven_mass_ratio :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let P := fun i : Fin 7 => (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ ¬p ∣ N ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ)))
      let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = 7 ∧
        ∀ i : Fin 7, (a.primeFactors.filter (· ∈ P i)).card = 1
      ∀ S : ℝ, 0 < S →
        let mass := ∑ a ∈ (Finset.Icc 1 N).filter inA,
          S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)
        1 - 1 / 8 ≤ mass / ((Real.log 2) ^ 7 * S) ∧
          mass / ((Real.log 2) ^ 7 * S) ≤ 1 + 1 / 8 := by
  classical
  let k : ℕ := 7
  let B : ℝ := 22776 + 1 / 4
  have hk : 1 ≤ k := by decide
  have hB : 2 ≤ B := by norm_num [B]
  have hB0 : 0 < B := by linarith
  obtain ⟨C,hC,hraw⟩ := raw_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let ε := (Real.log 2)^7 / (8 * (7 * 2^7) : ℝ)
  have he : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε ≤ 1 := by
    have hp : Real.log 2 ^ 7 ≤ 1 := pow_le_one₀ hlog2.le hlog21
    dsimp [ε]; norm_num; linarith
  set c : ℝ := 2 * k * (7 : ℝ) ^ k * B with hc
  have hc0 : 0 ≤ c := by positivity
  let M := max 3 (max (4 * c ^ 2) (max (14 / ε) (Real.exp (4 * C / ε))))
  refine ⟨max 3 ⌈Real.exp M⌉₊,?_⟩
  intro N hN L P inA S hS mass
  have hN3 : 3 ≤ N := (le_max_left ..).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLM : M ≤ L := by
    apply (Real.le_log_iff_exp_le hNpos).2
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈Real.exp M⌉₊).trans hN)
  have hL3 : 3 ≤ L := (le_max_left ..).trans hLM
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hbig : max (14 / ε) (Real.exp (4 * C / ε)) ≤ L :=
    (le_max_right ..).trans ((le_max_right ..).trans hLM)
  have h14 : 14 ≤ ε * L := by
    have := (div_le_iff₀ he).mp ((le_max_left ..).trans hbig)
    linarith
  have h4 : 4 * C ≤ ε * Real.log L := by
    have hlog := (Real.le_log_iff_exp_le hL0).2 ((le_max_right ..).trans hbig)
    linarith [(div_le_iff₀ he).mp hlog]
  have hLc : L ^ c ≤ (N : ℝ) := by
    have hsq : 2 * c ≤ Real.sqrt L := by
      have h4 : 4 * c ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLM
      rw [show 2 * c = Real.sqrt ((2 * c) ^ 2) by rw [Real.sqrt_sq (by positivity)] ]
      apply Real.sqrt_le_sqrt; nlinarith
    have hlogL : Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hL0.le (by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlogL
    have hsqrtL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have hcl : c * Real.log L ≤ L := by
      have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
      calc c * Real.log L ≤ c * (Real.sqrt L / (1 / 2)) := mul_le_mul_of_nonneg_left hlogL hc0
        _ = (2 * c) * Real.sqrt L := by ring
        _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right hsq hs0
        _ = L := hsqrtL
    rw [Real.rpow_def_of_pos hL0]
    calc Real.exp (Real.log L * c) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = N := by simp only [L]; exact Real.exp_log hNpos
  set a : Fin k → ℝ := fun i => (7 : ℝ) ^ ((i : ℕ) : ℝ) * B with ha
  have ha_lo : ∀ i, B ≤ a i := by
    intro i
    have : (1 : ℝ) ≤ (7 : ℝ) ^ ((i : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
    simp only [ha]; nlinarith
  have ha_hi : ∀ i, a i ≤ (7 : ℝ) ^ k * B := by
    intro i
    have : (7 : ℝ) ^ ((i : ℕ) : ℝ) ≤ 7 ^ k := by
      rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) i.isLt.le
    simp only [ha]; nlinarith
  set y : Fin k → ℝ := fun i => L ^ (a i) with hy
  have hy_ge : ∀ i, L ≤ y i := by
    intro i
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ a i by linarith [ha_lo i])
    rwa [Real.rpow_one] at this
  have hy3 : ∀ i, 3 ≤ y i := fun i => le_trans hL3 (hy_ge i)
  have hy2 : ∀ i : Fin k, L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) = (y i) ^ 2 := by
    intro i
    simp only [hy, ha]
    rw [show 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) * 2 by ring,
      Real.rpow_mul hL0.le, Real.rpow_two]
  have hy2N : ∀ i, (y i) ^ 2 ≤ (N : ℝ) := by
    intro i
    rw [← hy2 i]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hL1 ?_) hLc
    have := ha_hi i
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = 2 * a i := by simp only [ha]; ring
    rw [this, hc]; nlinarith
  have hPi : ∀ i, P i = (Finset.Icc 1 N).filter
      (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y i < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ (y i) ^ 2) := by
    intro i
    simp only [P]
    rw [hy2 i]
  -- single factor estimate
  set T : Fin k → ℝ := fun i => ∑ p ∈ P i, ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ) with hT
  have hTi : ∀ i, |T i - Real.log 2| ≤ ε := by
    intro i
    have h1 := kc_single N (by omega) (y i) (hy3 i) (hy2N i)
    rw [← hPi i] at h1
    have hy0 : 0 < y i := by linarith [hy3 i]
    have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
    have hlogy : Real.log L ≤ Real.log (y i) := Real.log_le_log hL0 (hy_ge i)
    have hlogone : 1 ≤ Real.log (y i) := by
      apply (Real.le_log_iff_exp_le hy0).2
      exact Real.exp_one_lt_d9.le.trans (by linarith [hy3 i])
    have hysq : L ^ 2 ≤ y i := by
      change L ^ 2 ≤ L ^ (a i)
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (hB.trans (ha_lo i))
    have ha : |raw (y i) - Real.log 2| ≤ ε / 2 := by
      apply (hraw (y i) (by linarith [hy3 i])).trans
      apply (div_le_iff₀ (hlogL.trans_le hlogy)).2
      nlinarith [mul_le_mul_of_nonneg_left hlogy he.le]
    have hb : L / (y i * Real.log (y i)) ≤ 1 / L := by
      rw [div_le_div_iff₀ (mul_pos hy0 (hlogL.trans_le hlogy)) hL0]
      nlinarith [mul_le_mul_of_nonneg_left hlogone hy0.le]
    have hd : 6 / y i ≤ 6 / L := div_le_div_of_nonneg_left (by norm_num) hL0 (hy_ge i)
    have ht : 7 / L ≤ ε / 2 := by rw [div_le_iff₀ hL0]; nlinarith
    change |T i - Real.log 2| ≤ |raw (y i) - Real.log 2| + L / (y i * Real.log (y i)) + 6 / y i at h1
    linarith [show (1 : ℝ) / L + 6 / L = 7 / L by ring]
  -- the combinatorial identity
  have hPprime : ∀ i, ∀ p ∈ P i, p.Prime := by
    intro i p hp; exact (Finset.mem_filter.mp hp).2.1
  have hPlt : ∀ i j : Fin k, (i : ℕ) < j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [hPi i] at hpi
    rw [hPi j] at hpj
    have h1 := (Finset.mem_filter.mp hpi).2.2.2.2
    have h2 := (Finset.mem_filter.mp hpj).2.2.2.1
    have h3 : (y i) ^ 2 ≤ y j := by
      rw [← hy2 i]
      simp only [hy, ha]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [Real.rpow_natCast, Real.rpow_natCast]
      have : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ 7 ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) hij
      rw [pow_succ] at this
      have h7 : (0 : ℝ) ≤ 7 ^ (i : ℕ) := by positivity
      nlinarith
    linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hPlt i j h
    · exact (hPlt j i h).symm
  have hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N := by
    intro f hf
    have hfi : ∀ i, (f i : ℝ) ≤ L ^ (2 * a i) := by
      intro i
      have hm := Fintype.mem_piFinset.mp hf i
      have := (Finset.mem_filter.mp hm).2.2.2.2
      have e2 : 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = 2 * a i := by simp only [ha]; ring
      rwa [e2] at this
    have hprod : ((∏ i, f i : ℕ) : ℝ) ≤ L ^ (∑ i, 2 * a i) := by
      rw [Real.rpow_sum_of_pos hL0, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfi i)
    have hsum : ∑ i : Fin k, 2 * a i ≤ c := by
      calc ∑ i : Fin k, 2 * a i ≤ ∑ _i : Fin k, 2 * ((7 : ℝ) ^ k * B) :=
            Finset.sum_le_sum (fun i _ => by linarith [ha_hi i])
        _ = c := by simp [hc]; ring
    have := hprod.trans ((Real.rpow_le_rpow_of_exponent_le hL1 hsum).trans hLc)
    exact_mod_cast this
  have hcomb := kc_comb k N P hPprime hdisj hbound
    (fun a => S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ))
  have hsumeq : (∑ a ∈ (Finset.Icc 1 N).filter inA, S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ))
      = S * ∏ i, T i := by
    rw [show (Finset.Icc 1 N).filter inA = (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)) from rfl, hcomb]
    have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
      intro f hf i j hij
      by_contra hne
      have hi := Fintype.mem_piFinset.mp hf i
      have hj := Fintype.mem_piFinset.mp hf j
      rw [hij] at hi
      exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
    rw [Finset.sum_congr rfl (fun f hf => kc_eval k f (hinj f hf)
      (fun i => hPprime i (f i) (Fintype.mem_piFinset.mp hf i)) S)]
    rw [← Finset.mul_sum]
    congr 1
    simp only [hT]
    rw [Finset.prod_univ_sum]
  have hp := kc_prodpert (Real.log 2) ε hlog2.le hlog21 he.le he1 k T hTi
  change |∏ i, T i - (Real.log 2)^7| ≤ (7 * 2^7 : ℝ) * ε at hp
  have hp' : |∏ i, T i - (Real.log 2)^7| ≤ (Real.log 2)^7 / 8 := by
    simpa only [ε, show ∀ z : ℝ, (7 * 2^7 : ℝ) * (z / (8*(7*2^7))) = z/8 by intro z; ring] using hp
  have hm : mass = S * ∏ i, T i := hsumeq
  rw [hm]
  have hlogpow : 0 < Real.log 2 ^ 7 := pow_pos hlog2 7
  have hr : S * (∏ i, T i) / (Real.log 2 ^ 7 * S) = (∏ i, T i) / Real.log 2 ^ 7 := by field_simp
  rw [hr, le_div_iff₀ hlogpow, div_le_iff₀ hlogpow]
  constructor <;> linarith [(abs_le.mp hp').1, (abs_le.mp hp').2]

end GoldbachPowers113.SevenMass
