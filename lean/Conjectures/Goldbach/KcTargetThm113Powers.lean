import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcTargetThm113Powers.SevenMoment
import Conjectures.Goldbach.KcTargetThm113Powers.VaughanEndpoint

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

namespace GoldbachPowers113

private abbrev SevenPrimeRepresentation (N : ℕ) : Prop :=
  ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
    N = p + (∏ i : Fin 7, r i) * q

/-- The small-radical estimate at its single exponent `1` suffices. -/
private theorem powers_of_small_radical_one
    (h : ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ((N.primeFactors.prod (fun p => p) : ℕ) : ℝ) ≤ Real.log (N : ℝ) →
      SevenPrimeRepresentation N) :
    ∃ N₀ : ℕ, (∀ j : ℕ, N₀ ≤ 2 ^ j → SevenPrimeRepresentation (2 ^ j)) ∧
      (∀ j : ℕ, N₀ ≤ 10 ^ j → SevenPrimeRepresentation (10 ^ j)) := by
  obtain ⟨T, hT⟩ := h
  let N₀ : ℕ := max T (max 2 ⌈Real.exp 10⌉₊)
  have hT₀ : T ≤ N₀ := le_max_left ..
  have h2₀ : 2 ≤ N₀ := (le_max_left ..).trans (le_max_right ..)
  have hexp₀ : ⌈Real.exp 10⌉₊ ≤ N₀ := (le_max_right ..).trans (le_max_right ..)
  have for_base (b : ℕ) (hb : Even b) (hrad : b.primeFactors.prod id ≤ 10)
      (j : ℕ) (hj : N₀ ≤ b ^ j) : SevenPrimeRepresentation (b ^ j) := by
    have h2N : 2 ≤ b ^ j := h2₀.trans hj
    have hjpos : j ≠ 0 := by
      rintro rfl
      simp at h2N
    have hNpos : (0 : ℝ) < (b ^ j : ℕ) := by exact_mod_cast (by omega : 0 < b ^ j)
    have hlog : (10 : ℝ) ≤ Real.log ((b ^ j : ℕ) : ℝ) := by
      apply (Real.le_log_iff_exp_le hNpos).2
      exact (Nat.le_ceil (Real.exp 10)).trans (by exact_mod_cast hexp₀.trans hj)
    apply hT _ (hT₀.trans hj) (hb.pow_of_ne_zero hjpos)
    rw [Nat.primeFactors_pow b hjpos]
    exact (by exact_mod_cast hrad : ((b.primeFactors.prod id : ℕ) : ℝ) ≤ 10).trans hlog
  refine ⟨N₀, for_base 2 (by decide) ?_, for_base 10 (by decide) ?_⟩
  · simp [Nat.prime_two.primeFactors]
  · have hfac : (10 : ℕ).primeFactors = {2, 5} := by
      change (2 * 5 : ℕ).primeFactors = _
      rw [Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_five.primeFactors]
      rfl
    norm_num [hfac, Finset.prod_insert]



private theorem seven_factors (a : ℕ) (hs : Squarefree a) (hc : a.primeFactors.card = 7) :
    ∃ r : Fin 7 → ℕ, (∀ i, Nat.Prime (r i)) ∧ Function.Injective r ∧
      (∏ i, r i) = a := by
  classical
  let e : Fin 7 ≃ ↥a.primeFactors := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  refine ⟨fun i => (e i : ℕ), fun i => Nat.prime_of_mem_primeFactors (e i).property,
    Subtype.val_injective.comp e.injective, ?_⟩
  calc
    (∏ i, (e i : ℕ)) = ∏ u : ↥a.primeFactors, (u : ℕ) :=
      e.prod_comp fun u => (u : ℕ)
    _ = ∏ u ∈ a.primeFactors, u := Finset.prod_coe_sort a.primeFactors id
    _ = a := Nat.prod_primeFactors_of_squarefree hs

private theorem of_positive_weighted_count (N : ℕ) (A : Finset ℕ) (x y : ℝ)
    (hs : ∀ a ∈ A, Squarefree a) (hc : ∀ a ∈ A, a.primeFactors.card = 7)
    (hb : ∀ a ∈ A, (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ))
    (hpos : 0 < ∑ a ∈ A, ∑ p ∈ (Finset.Icc 1 N).filter (fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) :
    ∃ (p q : ℕ) (r : Fin 7 → ℕ), Nat.Prime p ∧ Nat.Prime q ∧
      (∀ i, Nat.Prime (r i)) ∧ Function.Injective r ∧
      (∏ i, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
      N = p + (∏ i, r i) * q := by
  classical
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨hpI, hp', _, _, hd, hq⟩ := Finset.mem_filter.mp hp
  obtain ⟨r, hr, hi, hprod⟩ := seven_factors a (hs a ha) (hc a ha)
  refine ⟨p, (N - p) / a, r, hp', hq, hr, hi, ?_, ?_⟩
  · rw [← Nat.cast_prod, hprod]
    exact hb a ha
  · rw [hprod, Nat.mul_div_cancel' hd, Nat.add_sub_of_le (Finset.mem_Icc.mp hpI).2]

-- Seven upper endpoints in the geometric sequence of prime ranges.
private theorem seven_range_exponent :
    (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * (22776 + 1 / 4 : ℝ)) ≤ 6300000000 := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ]

private theorem seven_range_product_bound {L B : ℝ} (hL : 1 ≤ L)
    (hB : B ≤ 22776 + 1 / 4) (r : Fin 7 → ℕ)
    (hr : ∀ i, (r i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (∏ i, (r i : ℝ)) ≤ L ^ (6300000000 : ℝ) := by
  calc
    _ ≤ ∏ i : Fin 7, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hr i)
    _ = L ^ (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [Real.rpow_sum_of_pos (by linarith : 0 < L)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) seven_range_exponent
      exact mul_le_mul_of_nonneg_left hB (by positivity)

private theorem range_lt_of_index_lt {L B : ℝ} (hL : 1 < L) (hB : 0 < B)
    {i j : Fin 7} (hij : i < j) :
    L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) < L ^ ((7 : ℝ) ^ (j : ℕ) * B) := by
  apply (Real.rpow_lt_rpow_left_iff hL).2
  apply mul_lt_mul_of_pos_right _ hB
  have hi : (i : ℕ) + 1 ≤ (j : ℕ) := hij
  calc
    2 * (7 : ℝ) ^ (i : ℕ) < (7 : ℝ) ^ ((i : ℕ) + 1) := by
      rw [pow_succ]
      linarith [show 0 < (7 : ℝ) ^ (i : ℕ) by positivity]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hi

-- Each marked band contributes one factor; no factor can occur in two bands.
private theorem multiplier_bound_of_marked_factors {N a : ℕ} {B : ℝ}
    (hL : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hBmax : B ≤ 22776 + 1 / 4)
    (hs : Squarefree a) (hc : a.primeFactors.card = 7)
    (marks : ∀ i : Fin 7, ∃ p ∈ a.primeFactors,
      (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
  classical
  choose r hmem hlo hhi using marks
  have hmono : StrictMono r := by
    intro i j hij
    exact_mod_cast (hhi i).trans_lt ((range_lt_of_index_lt hL hB hij).trans (hlo j))
  let e : Fin 7 ↪ ℕ := ⟨r, hmono.injective⟩
  have he : Finset.univ.map e = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      exact hmem i
    · simp [hc]
  have hprod : (∏ i : Fin 7, r i) = a := by
    have H := Nat.prod_primeFactors_of_squarefree hs
    rw [← he, Finset.prod_map] at H
    simpa [e] using H
  have bound := seven_range_product_bound hL.le hBmax r hhi
  rwa [← Nat.cast_prod, hprod] at bound

private noncomputable def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private theorem twinProduct_pos : 0 < ∏' p : ℕ, twinFactor p := by
  let f (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ major
    · intro p
      unfold f
      split_ifs <;> positivity
    · intro p
      simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
      unfold f
      split_ifs <;> first | exact le_rfl | positivity
  have hfactor (p : ℕ) : twinFactor p = 1 + -f p := by
    simp only [twinFactor, f]
    split_ifs <;> ring
  have hpos (p : ℕ) : 0 < twinFactor p := by
    unfold twinFactor
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    · norm_num
  rw [← Real.rexp_tsum_eq_tprod hpos]
  · exact Real.exp_pos _
  · simpa only [hfactor] using Real.summable_log_one_add_of_summable hf.neg

private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twinFactor p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N := by
  unfold singularSeries
  refine mul_pos (mul_pos (by norm_num) twinProduct_pos) (Finset.prod_pos fun p hp => ?_)
  have h : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

private def band (N : ℕ) (i : Fin 7) (p : ℕ) : Prop :=
  p.Prime ∧ ¬p ∣ N ∧
    (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ)) < (p : ℝ) ∧
    (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ))

private noncomputable def markedPrimes (N : ℕ) (i : Fin 7) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (band N i)

private noncomputable def family (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun a =>
    Squarefree a ∧ a.primeFactors.card = 7 ∧
    ∀ i : Fin 7, (a.primeFactors.filter (· ∈ markedPrimes N i)).card = 1

private noncomputable def count (N : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ family N, ∑ p ∈ (Finset.Icc 1 N).filter (fun p =>
    Nat.Prime p ∧ (N : ℝ) / 4 ≤ p ∧ (p : ℝ) ≤ 3 * N / 4 ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

private theorem family_bound {N a : ℕ} (hL : 1 < Real.log (N : ℝ))
    (ha : a ∈ family N) : (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
  classical
  obtain ⟨_, hs, hc, marks⟩ := Finset.mem_filter.mp ha
  apply multiplier_bound_of_marked_factors (B := (22776 + 1 / 4 : ℝ)) hL
    (by norm_num) le_rfl hs hc
  intro i
  have hcard := marks i
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
  obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
  have hb : band N i p := (Finset.mem_filter.mp hm).2
  exact ⟨p, hp, by simpa only [Real.rpow_natCast] using hb.2.2⟩

private theorem marked_eq {N : ℕ} (hL : 0<Real.log (N:ℝ)) (i : Fin 7) :
    markedPrimes N i = KcThm26.markSet N 7 (markLam N) i := by
  classical
  let L := Real.log (N:ℝ)
  have lo : Real.exp (markLam N (i.val+1)) = L^((7:ℝ)^((i.val:ℕ):ℝ)*(22776+1/4:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam,Nat.add_sub_cancel]
    congr 1; ring
  have hi : Real.exp (2*markLam N (i.val+1)) = L^(2*(7:ℝ)^((i.val:ℕ):ℝ)*(22776+1/4:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam,Nat.add_sub_cancel]
    congr 1; ring
  ext p
  simp only [markedPrimes,Finset.mem_filter,band,KcThm26.markSet,lo,hi,L]

private theorem family_mem {N a : ℕ} (hL : 0<Real.log (N:ℝ)) :
    a ∈ family N ↔ (1≤a ∧ a≤N) ∧ KcThm26.InA N 7 (markLam N) a := by
  classical
  simp only [family,Finset.mem_filter,Finset.mem_Icc,KcThm26.InA,marked_eq hL]

private theorem family_coprime {N a : ℕ} (hL : 1<Real.log (N:ℝ)) (ha : a∈family N) : a.Coprime N := by
  classical
  obtain ⟨ha0,_,hc,marks⟩ := Finset.mem_filter.mp ha
  have hall (i : Fin 7) : ∃ p ∈ a.primeFactors, band N i p := by
    have hi := marks i
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<(a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
    have h := Finset.mem_filter.mp hp
    exact ⟨p,h.1,(Finset.mem_filter.mp h.2).2⟩
  choose r hmem hr using hall
  have rmono : StrictMono r := by
    intro i j hij
    have h := range_lt_of_index_lt hL (by norm_num : (0:ℝ)<22776+1/4) hij
    simp only [band,Real.rpow_natCast] at hr
    exact_mod_cast ((hr i).2.2.2.trans_lt (h.trans (hr j).2.2.1))
  let e : Fin 7 ↪ ℕ := ⟨r,rmono.injective⟩
  have he : Finset.univ.map e = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
      exact hmem i
    · simp [hc]
  apply Nat.coprime_of_dvd
  intro p hp hpa hpN
  have he' : p∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpa,by have := (Finset.mem_Icc.mp ha0).1; omega⟩
  rw [←he] at he'
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he'
  exact (hr i).2.1 hpN

private theorem representation_of_count_pos (N : ℕ) (hL : 1 < Real.log (N : ℝ))
    (hcount : 0 < count N) : SevenPrimeRepresentation N := by
  classical
  apply of_positive_weighted_count N (family N) ((N : ℝ) / 4) (3 * (N : ℝ) / 4) _ _ _ hcount
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.1
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.2.1
  · exact fun a ha => family_bound hL ha


open Finset Filter

private noncomputable abbrev mang (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def badMang (n : ℕ) : ℝ :=
  if n.Prime then 0 else mang n

private theorem badMang_nonneg (n : ℕ) : 0 ≤ badMang n := by
  unfold badMang
  split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg

private theorem badMang_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 0 N, badMang n ≤ 2 * Real.sqrt N * Real.log N := by
  have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  have h2 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at h1
  have hd : Icc 0 N = insert 0 (Ioc 0 N) := by ext n; simp
  rw [hd, Finset.sum_insert (by simp)]
  simp only [badMang, Nat.not_prime_zero, ↓reduceIte, ArithmeticFunction.map_zero, zero_add]
  simp_rw [← ite_not (Nat.Prime _) (mang _) 0]
  rw [← Finset.sum_filter]
  linarith

private theorem mang_le_log_of_le {n N : ℕ} (hne : n ≤ N) (hN : 1 ≤ N) :
    mang n ≤ Real.log N := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hne))

private theorem mang_pair_le {p q N : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hq : q ≤ N) :
    mang p * mang q ≤
      (if p.Prime ∧ q.Prime then Real.log p * Real.log q else 0) +
      Real.log N * badMang p + Real.log N * badMang q := by
  have hl := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left (mang_le_log_of_le hq hN)
    (ArithmeticFunction.vonMangoldt_nonneg (n := p))
  have h₂ := mul_le_mul_of_nonneg_right (mang_le_log_of_le hp hN)
    (ArithmeticFunction.vonMangoldt_nonneg (n := q))
  by_cases a : p.Prime <;> by_cases b : q.Prime
  · simp [a, b, badMang, mang, ArithmeticFunction.vonMangoldt_apply_prime]
  · simpa [a, b, badMang] using h₂
  · simpa [a, b, badMang, mul_comm] using h₁
  · have := mul_nonneg hl (ArithmeticFunction.vonMangoldt_nonneg (n := q))
    simp only [badMang, a, b, false_and, ↓reduceIte, zero_add]
    linarith [mul_comm (mang p) (Real.log N)]

private theorem prime_power_loss (N a : ℕ) (hN : 1 ≤ N) (I : Finset ℕ)
    (hI : ∀ p ∈ I, p ≤ N ∧ a ∣ (N-p)) :
    ∑ p ∈ I, mang p * mang ((N-p)/a) ≤
      (∑ p ∈ I.filter (fun p => p.Prime ∧ ((N-p)/a).Prime),
        Real.log p * Real.log ((N-p)/a : ℕ)) + 4 * Real.sqrt N * (Real.log N)^2 := by
  classical
  let q (p : ℕ) := (N-p)/a
  have hq (p : ℕ) : q p ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have inj : Set.InjOn q ↑I := by
    intro p hp t ht he
    have hp' := hI p hp
    have ht' := hI t ht
    have he' := congrArg (fun x : ℕ => x * a) he
    simp only [q, Nat.div_mul_cancel hp'.2, Nat.div_mul_cancel ht'.2] at he'
    omega
  have sum_bound (J : Finset ℕ) (hJ : ∀ p ∈ J, p ≤ N) :
      ∑ p ∈ J, badMang p ≤ 2 * Real.sqrt N * Real.log N :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hJ p hp⟩)
      (fun p _ _ => badMang_nonneg p)).trans (badMang_sum_le N hN)
  have hs := sum_bound I (fun p hp => (hI p hp).1)
  have ht := sum_bound (I.image q) (by
    intro t ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    exact hq p)
  rw [Finset.sum_image inj] at ht
  have H := Finset.sum_le_sum (s := I)
    (fun p hp => mang_pair_le hN (hI p hp).1 (hq p))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at H
  have hl := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  change _ ≤ (∑ p ∈ I.filter (fun p => p.Prime ∧ (q p).Prime),
    Real.log p * Real.log (q p)) + _
  linarith [mul_le_mul_of_nonneg_left hs hl, mul_le_mul_of_nonneg_left ht hl]


private noncomputable def multiplierMass (N : ℕ) : ℝ :=
  ∑ a ∈ family N, singularSeries N *
    (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)

private noncomputable def centered (N a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun p => (N : ℝ)/4 ≤ p ∧ (p : ℝ) ≤ 3*N/4 ∧ a ∣ N-p)

private noncomputable def mangCount (N : ℕ) : ℝ :=
  ∑ a ∈ family N, ∑ p ∈ centered N a, mang p * mang ((N-p)/a)

private theorem total_prime_power_loss (N : ℕ) (hN : 1 ≤ N) :
    mangCount N ≤ count N + (family N).card * (4 * Real.sqrt N * (Real.log N)^2) := by
  classical
  have one (a : ℕ) := prime_power_loss N a hN (centered N a) (fun p hp =>
    ⟨(mem_Icc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.2.2⟩)
  have H := sum_le_sum (s := family N) (fun a _ => one a)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at H
  unfold mangCount count
  convert H using 2
  apply sum_congr rfl
  intro a _
  congr 1
  ext p
  simp [centered, and_comm, and_left_comm, and_assoc]

private theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c ≤ multiplierMass N := by
  let C : ℝ := 2 * ∏' p : ℕ, twinFactor p
  have hC : 0 < C := mul_pos (by norm_num) twinProduct_pos
  have hS (N : ℕ) : C ≤ singularSeries N := by
    change C ≤ C * _
    apply le_mul_of_one_le_right hC.le
    have ones : (∏ _p ∈ N.primeFactors.filter (2 < ·), (1:ℝ)) = 1 := by simp
    apply ones.symm.le.trans
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => ?_)
    have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).2 (by linarith)
  let k : ℝ := (7/8) * (Real.log 2)^7
  have hk : 0 < k := mul_pos (by norm_num) (pow_pos (Real.log_pos (by norm_num)) _)
  refine ⟨k*C, mul_pos hk hC, ?_⟩
  obtain ⟨T, hT⟩ := SevenMass.seven_mass_ratio
  filter_upwards [eventually_ge_atTop T] with N hN
  have h : 1 - 1 / 8 ≤ multiplierMass N / ((Real.log 2)^7 * singularSeries N) := by
    simpa [multiplierMass, family, markedPrimes, band] using (hT N hN _ (singularSeries_pos N)).1
  have hd := mul_pos (pow_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) 7) (singularSeries_pos N)
  have h' := (le_div_iff₀ hd).mp h
  calc k*C ≤ k*singularSeries N := mul_le_mul_of_nonneg_left (hS N) hk.le
       _ ≤ multiplierMass N := by dsimp [k]; linarith

private theorem negligible_prime_power_loss (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (family N).card * (4 * Real.sqrt N * (Real.log N)^2) ≤ ε*N := by
  have hε' : 0 < ε / 4 := by linarith
  have bound := (isLittleO_log_rpow_rpow_atTop (6300000002 : ℝ)
    (show (0 : ℝ) < 1/2 by norm_num)).bound hε'
  have hlog : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound, hlog,
    eventually_ge_atTop (1:ℕ)] with N h hL hN
  have hV : (family N).card ≤ ⌊(Real.log (N:ℝ))^(6300000000:ℝ)⌋₊ := by
    have hs : family N ⊆ Icc 1 ⌊(Real.log (N:ℝ))^(6300000000:ℝ)⌋₊ := by
      intro a ha
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, Nat.le_floor (family_bound hL ha)⟩
    simpa using card_le_card hs
  have hc : ((family N).card : ℝ) ≤ (Real.log (N:ℝ))^(6300000000:ℝ) :=
    (show ((family N).card : ℝ) ≤ (⌊_⌋₊ : ℕ) by exact_mod_cast hV).trans
      (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hr := Real.sq_sqrt hN0
  have hm : (Real.log (N:ℝ))^(6300000002:ℝ) ≤ (ε/4) * Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hN0 _), Real.sqrt_eq_rpow] using h
  have hsum : (Real.log (N:ℝ))^(6300000000:ℝ) * (Real.log (N:ℝ))^2 =
      (Real.log (N:ℝ))^(6300000002:ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add (by linarith : 0 < Real.log (N:ℝ))]
    norm_num
  calc
    _ ≤ (Real.log (N:ℝ))^(6300000000:ℝ) * (4 * Real.sqrt N * (Real.log N)^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (4 * Real.sqrt N) * (Real.log (N:ℝ))^(6300000002:ℝ) := by rw [← hsum]; ring
    _ ≤ (4 * Real.sqrt N) * ((ε/4) * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ε*N := by linear_combination ε * hr

private theorem count_pos_of_mang_lower
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ Real.log (N : ℝ) →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ Real.log (N : ℝ) → 0 < count N := by
  obtain ⟨T, hT⟩ := H
  obtain ⟨c, hc, hmass⟩ := mass_lower
  have hLoss := negligible_prime_power_loss (c/8) (by linarith)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1:ℕ), hmass, hLoss] with N hT' hN hm hl
  intro he hr
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/4 by positivity)
  have H' := hT N hT' he hr
  nlinarith [total_prime_power_loss N hN, mul_pos hc hpos]

private noncomputable def localFactor (N a : ℕ) : ℝ :=
  singularSeries N * ∏ p ∈ a.primeFactors, ((p:ℝ)-1) / ((p:ℝ)-2)

private noncomputable def primeMain (N : ℕ) : ℝ :=
  ∑ a ∈ family N, localFactor N a *
    (Chebyshev.theta (3 * ((N:ℝ)/(4*a))) - Chebyshev.theta ((N:ℝ)/(4*a)))

/-- The undistorted prime sum in Proposition 10.4 is uniform in all seven marks. -/
private theorem primeMain_lower : ∀ᶠ N : ℕ in atTop,
    (3/8:ℝ) * N * multiplierMass N ≤ primeMain N := by
  classical
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h₁ := ht.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have h₂ := ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 9/8))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h₁.and h₂)
  have hpow := (isLittleO_log_rpow_rpow_atTop (6300000000:ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).bound zero_lt_one
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * max 1 Y)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpow, hs, hlog] with N hp hs hL
  change 1 < Real.log (N:ℝ) at hL
  change 4 * max 1 Y ≤ Real.sqrt N at hs
  have hNN := Nat.cast_nonneg (α := ℝ) N
  have hsize : (Real.log (N:ℝ))^(6300000000:ℝ) ≤ Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hNN _), one_mul, Real.sqrt_eq_rpow] using hp
  unfold primeMain multiplierMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hapos : (0:ℝ) < a := by
    have := (mem_Icc.mp (mem_filter.mp ha).1).1
    exact_mod_cast (by omega : 0 < a)
  have ha' := (family_bound hL ha).trans hsize
  let x := (N:ℝ)/(4*a)
  have hx : max 1 Y ≤ x := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*a)).2
    have hmx : (0:ℝ) ≤ max 1 Y := le_trans zero_le_one (le_max_left ..)
    have h1 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left ha' hmx
    nlinarith [Real.sq_sqrt hNN]
  have hx' : Y ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hx)
  have h₃ := (lt_div_iff₀ (show 0 < 3*x by positivity)).mp (hY (3*x) (by linarith)).1
  have h₄ := (div_lt_iff₀ hxpos).mp (hY x hx').2
  have hdiff : 3 / 2 * x ≤ Chebyshev.theta (3*x) - Chebyshev.theta x := by linarith
  have hloc : 0 ≤ localFactor N a := by
    unfold localFactor
    refine mul_nonneg (singularSeries_pos N).le (prod_nonneg fun p hpp => ?_)
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpp).two_le
    exact div_nonneg (by linarith) (by linarith)
  calc _ = localFactor N a * (3/2*x) := by dsimp [localFactor, x]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hloc

private theorem mang_lower_of_comparison
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ Real.log (N : ℝ) →
      primeMain N - mangCount N ≤ (N:ℝ)/8 * multiplierMass N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ Real.log (N : ℝ) →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N := by
  obtain ⟨T, hT⟩ := H
  apply eventually_atTop.mp
  filter_upwards [primeMain_lower, eventually_ge_atTop T] with N hm hN
  intro he hr
  linarith [hT N hN he hr]

private theorem small_radical_of_count_pos
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ Real.log (N : ℝ) →
      0 < count N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ Real.log (N : ℝ) →
      SevenPrimeRepresentation N := by
  obtain ⟨T, hT⟩ := H
  refine ⟨max T (⌈Real.exp 2⌉₊ + 1), ?_⟩
  intro N hN he hr
  have hceil : ⌈Real.exp 2⌉₊ + 1 ≤ N := (le_max_right ..).trans hN
  have hpos : 0 < N := by omega
  have hlog : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast hpos)).2
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp 2⌉₊ ≤ N))
  exact representation_of_count_pos N (by linarith)
    (hT N ((le_max_left ..).trans hN) he hr)

open GoldbachPreparation.VaughanClosure

private theorem powers_comparison_of_seven_moment (hmo : sevenMoment) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N →
      primeMain N-mangCount N ≤ (N:ℝ)/8 * multiplierMass N := by
  classical
  have grows := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1
  have hmem : ∀ᶠ N : ℕ in atTop, ∀ a, a∈family N ↔
      (1≤a ∧ a≤N) ∧ KcThm26.InA N 7 (markLam N) a := by
    filter_upwards [grows] with N hl
    exact fun _ => family_mem (lt_trans zero_lt_one hl)
  have hf : ∀ᶠ N : ℕ in atTop, ∀ a∈family N, 0<a ∧ a.Coprime N ∧
      (a:ℝ)≤(Real.log N)^(6300000000:ℝ) := by
    filter_upwards [grows] with N hl
    intro a hm
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,family_coprime hl hm,family_bound hl hm⟩
  have identities : ∀ᶠ N : ℕ in atTop, Even N →
      finiteMain N (family N) = primeMain N ∧ massWeight N (family N) = multiplierMass N := by
    filter_upwards [hf,eventually_ge_atTop (2:ℕ)] with N hs hN
    intro he
    have eq a (hm : a∈family N) :
        KcOmegaTargetModmV2.PrincipalMuPhi.S0 (N*a) = localFactor N a :=
      KcOmegaTargetModmV2.PrincipalRoughBounds.S0_mul_coprime hN he (hs a hm).1 (hs a hm).2.1
    exact ⟨Finset.sum_congr rfl (fun a hm => by rw [eq a hm]),
      Finset.sum_congr rfl (fun a hm => by rw [eq a hm]; rfl)⟩
  obtain ⟨c,hc,hm⟩ := mass_lower
  have positive : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, Even N → c ≤ massWeight N (family N) := by
    refine ⟨c,hc,?_⟩
    filter_upwards [hm,identities] with N hN ei
    intro he; rw [(ei he).2]; exact hN
  obtain ⟨T,h⟩ := GoldbachPreparation.VaughanEndpoint.seven_comparison hmo family hmem hf positive
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T,identities] with N hn ei
  intro he hr
  have e := h N hn he hr
  rw [(ei he).1,(ei he).2] at e
  exact e

end GoldbachPowers113

theorem Conjectures.Goldbach.KcTargetThm113Powers : (∃ N₀ : ℕ,
  (∀ j : ℕ, N₀ ≤ 2 ^ j → ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log ((2 ^ j : ℕ) : ℝ)) ^ (6300000000 : ℝ) ∧
    2 ^ j = p + (∏ i : Fin 7, r i) * q) ∧
  (∀ j : ℕ, N₀ ≤ 10 ^ j → ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log ((10 ^ j : ℕ) : ℝ)) ^ (6300000000 : ℝ) ∧
    10 ^ j = p + (∏ i : Fin 7, r i) * q)) := by
  apply GoldbachPowers113.powers_of_small_radical_one
  apply GoldbachPowers113.small_radical_of_count_pos
  apply GoldbachPowers113.count_pos_of_mang_lower
  apply GoldbachPowers113.mang_lower_of_comparison
  -- Fixed-target estimate in Theorem 1.20(iv), via Sections 16 and 17.
  exact GoldbachPowers113.powers_comparison_of_seven_moment GoldbachAppendixC.seven_moment
