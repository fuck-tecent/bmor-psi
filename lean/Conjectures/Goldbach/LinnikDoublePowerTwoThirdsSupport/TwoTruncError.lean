import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurDyad
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps

/- TwoTruncExpand -/
section

/-! Exact extraction of one least prime, including square divisors and prime inputs. -/
noncomputable section
namespace Lin2.Trunc
open Finset LinnikK3Outside.SteppedVariance

private def lost (N X : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => n ≠ 1 ∧ y N ≤ n.minFac ∧ n.minFac < X

private theorem sift_min {n : ℕ} (hn : 0 < n) (z : ℕ) :
    sift z n = if n = 1 ∨ z ≤ n.minFac then 1 else 0 := by
  have hi : (∀ p ∈ n.primeFactors, z ≤ p) ↔ n = 1 ∨ z ≤ n.minFac := by
    rw [Nat.le_minFac]
    exact ⟨fun h p hp hd => h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩),
      fun h p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  simp only [sift, hi]

private theorem lost_eq {N X : ℕ} (hy : y N ≤ X) (g : ℕ → ℝ) (x : ℝ) :
    sharpSum N (fun n => g n * sift (y N) n) x -
    sharpSum N (fun n => g n * sift X n) x =
      ∑ n ∈ lost N X, (g n : ℂ) * phase ((n : ℝ)*x) := by
  rw [sharpSum, sharpSum, ← sum_sub_distrib, lost, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < n := (mem_Icc.mp hn).1
  rw [sift_min hn', sift_min hn']
  split_ifs <;> first | omega | simp

private def rows (N X Z : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (N/Z)) ×ˢ primes N X Z).filter fun u => u.1 * u.2 ≤ limit N u.1

private def triples (N X : ℕ) := (blocks N X).sigma fun Z => rows N X Z

private theorem box_eq (N X Z : ℕ) (g : ℕ → ℝ) (x : ℝ) :
    box N X Z g x =
      ∑ u ∈ rows N X Z, (g u.1 : ℂ) * phase (((u.1*u.2 : ℕ) : ℝ)*x) := by
  rw [rows, sum_filter, sum_product]
  rfl

private theorem prime_of_limit {N m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (h : m*p ≤ limit N m) : (m*p).minFac = p := by
  have h1 := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hm)
  have hl : p ≤ least N m := Nat.le_of_mul_le_mul_left (le_min_iff.mp h).2 hm
  have hm' : m = 1 ∨ p ≤ m.minFac := by
    by_cases hu : m = 1
    · exact Or.inl hu
    · exact Or.inr (by simpa [least,hu] using hl)
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left _ _))
  refine (Nat.le_minFac.mpr ?_).resolve_left h1.ne'
  intro q hq hd
  rcases hq.dvd_mul.mp hd with hqm | hqp
  · exact Nat.le_minFac.mp hm' q hq hqm
  · simpa only [hp.minFac_eq] using Nat.minFac_le_of_dvd hq.two_le hqp

private theorem limit_of_prime {N m p : ℕ} (hm : 0 < m) (h : m*p ≤ N)
    (he : (m*p).minFac = p) : m*p ≤ limit N m := by
  refine le_min h (Nat.mul_le_mul_left _ ?_)
  by_cases ht : m = 1
  · simp only [least, ht, ite_true]
    exact (Nat.le_mul_of_pos_left p hm).trans (h.trans (Nat.le_succ _))
  rw [least, ite_eq_right ht, ← he]
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime ht).two_le
    ((Nat.minFac_dvd m).trans (dvd_mul_right _ _))

private theorem recover {N X : ℕ} {u : Σ _ : ℕ, ℕ × ℕ} (hu : u ∈ triples N X) :
    u.2.1 * u.2.2 ∈ lost N X ∧ (u.2.1*u.2.2).minFac = u.2.2 ∧
      2^Nat.log 2 u.2.2 = u.1 := by
  obtain ⟨hZ,hu'⟩ := mem_sigma.mp hu
  obtain ⟨hm,hp,hlim⟩ := (show _ ∧ _ ∧ _ by
    simpa only [rows, mem_filter, mem_product, and_assoc] using hu')
  have hm₀ : 0 < u.2.1 := (mem_Icc.mp hm).1
  obtain ⟨hI,hpr,hlo,hhi⟩ := mem_filter.mp hp
  have he := prime_of_limit hm₀ hpr hlim
  have h1 := hpr.one_lt.trans_le (Nat.le_mul_of_pos_left u.2.2 hm₀)
  have hN : u.2.1 * u.2.2 ≤ N := (le_min_iff.mp hlim).1
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.le,hN⟩,h1.ne',he.symm ▸ hlo,he.symm ▸ hhi⟩,he,?_⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp hZ).1
  rw [← hi] at hI ⊢
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hI).1
    (by rw [pow_succ']; exact (mem_Ico.mp hI).2)
  rw [hlog]


private theorem triple_bij {N X : ℕ} {n : ℕ} (hn : n ∈ lost N X) :
    ∃ u ∈ triples N X, u.2.1 * u.2.2 = n := by
  obtain ⟨hI,h1,hlo,hhi⟩ := mem_filter.mp hn
  have hn' : 0 < n := (mem_Icc.mp hI).1
  let p := n.minFac
  let m := n/p
  let Z := 2^Nat.log 2 p
  have hp : p.Prime := Nat.minFac_prime h1
  have hpn : p ≤ n := Nat.minFac_le hn'
  have hN : p ≤ N := hpn.trans (mem_Icc.mp hI).2
  have hm : 0 < m := Nat.div_pos hpn hp.pos
  have he : m*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hmp : m*p ≤ N := he.le.trans (mem_Icc.mp hI).2
  have hZ : 0 < Z := pow_pos (by decide) _
  have hZp : Z ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
  have hpZ : p < 2*Z := by
    simpa only [Z,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hbl : Z ∈ blocks N X := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨Nat.log 2 p, mem_range.mpr ?_, rfl⟩,
      hZp.trans hN,hlo.trans hpZ.le,lt_of_le_of_lt hZp hhi⟩
    exact Nat.lt_succ_of_le (Nat.log_mono_right hN)
  have hmZ : m ≤ N/Z := (Nat.le_div_iff_mul_le hZ).mpr ((Nat.mul_le_mul_left m hZp).trans hmp)
  refine ⟨⟨Z,m,p⟩, mem_sigma.mpr ⟨hbl,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hm,hmZ⟩,mem_filter.mpr ⟨mem_Ico.mpr ⟨hZp,hpZ⟩,hp,hlo,hhi⟩⟩,?_⟩⟩,he⟩
  exact limit_of_prime hm hmp (by rw [he])

private theorem triple_inj {N X : ℕ} {u v : Σ _ : ℕ, ℕ × ℕ} (hu : u ∈ triples N X)
    (hv : v ∈ triples N X) (he : u.2.1*u.2.2 = v.2.1*v.2.2) : u = v := by
  have ha := (recover hu).2
  have hb := (recover hv).2
  have hp : u.2.2 = v.2.2 := by rw [← ha.1, he, hb.1]
  have hZ : u.1 = v.1 := by rw [← ha.2,hp,hb.2]
  have hp' := (primes_spec (mem_product.mp (mem_filter.mp (mem_sigma.mp hv).2).1).2).1.pos
  rw [hp] at he
  have hm := Nat.eq_of_mul_eq_mul_right hp' he
  exact Sigma.ext hZ (heq_of_eq (Prod.ext hm hp))

theorem expand {N X : ℕ} (hy : y N ≤ X) (g : ℕ → ℝ)
    (hg : ∀ p : ℕ, p.Prime → y N ≤ p → p < X → ∀ m : ℕ, g (p*m) = g m) (x : ℝ) :
    sharpSum N (fun n => g n * sift X n) x =
      sharpSum N (fun n => g n * sift (y N) n) x - ∑ Z ∈ blocks N X, box N X Z g x := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, lost_eq hy]
  simp_rw [box_eq]
  rw [sum_sigma']
  refine sum_bij (fun u _ => u.2.1 * u.2.2) (fun u hu => (recover hu).1)
    (fun u hu v hv he => triple_inj hu hv he)
    (fun n hn => by obtain ⟨u,hu,he⟩ := triple_bij hn; exact ⟨u,hu,he⟩) ?_
  intro u hu
  obtain ⟨hp,hlo,hhi⟩ := (mem_filter.mp
    (mem_product.mp (mem_filter.mp (mem_sigma.mp hu).2).1).2).2
  have he : g (u.2.1 * u.2.2) = g u.2.1 := by
    rw [mul_comm]; exact hg _ hp hlo hhi _
  simp only [he]

end Lin2.Trunc
end

end

/- TwoTruncError -/
section

/-! Combining exact extraction with the Fourier transform of the small-prime remainder.
The sharp Fourier sum and phase are those of LinnikK3GrhOutsideL2Mass
and BlueLinnikSubpowerTripleVariance. -/
namespace Lin2.Trunc
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Topology ComplexConjugate
noncomputable section

def rem (N : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  g n * (sift (y N) n - partialSum (y N) (j N) n)
theorem expand_error {N X : ℕ} (hy : y N ≤ X) (g : ℕ → ℝ)
    (hg : ∀ p : ℕ, p.Prime → y N ≤ p → p < X → ∀ m : ℕ, g (p*m) = g m) (x : ℝ) :
    sharpSum N (fun n => g n * sift X n) x =
      sharpSum N (fun n => g n * partialSum (y N) (j N) n) x -
        (∑ Z ∈ blocks N X, box N X Z g x) + sharpSum N (rem N g) x := by
  rw [expand hy g hg]
  simp only [sharpSum, rem, mul_sub, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  abel

private theorem int_sq {A : Set ℝ} (ha : A ⊆ line) {f : ℝ → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x => ‖f x‖^2) A :=
  (hf.norm.pow 2).integrableOn_Icc.mono_set (ha.trans Set.Ioc_subset_Icc_self)

private theorem dual_sq {A : Set ℝ} (ha : A ⊆ line) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖∫ x in A, conj (f x) * g x‖^2 ≤
      (∫ x in A, ‖f x‖^2) * (∫ x in A, ‖g x‖^2) := by
  have hp {u : ℝ → ℂ} (hu : Continuous u) :
      MemLp (fun x => ‖u x‖) (ENNReal.ofReal 2) (volume.restrict A) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hu.norm.aestronglyMeasurable).mpr (int_sq ha hu)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => norm_nonneg (f x)) (ae_of_all _ fun x => norm_nonneg (g x))
    (hp hf) (hp hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have hn := norm_integral_le_integral_norm (μ := volume.restrict A)
    (fun x => conj (f x) * g x)
  simp only [norm_mul, Complex.norm_conj] at hn
  refine (pow_le_pow_left₀ (norm_nonneg _) (hn.trans h) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem sharp_sq {A : Set ℝ} (ha : A ⊆ line) (N : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    (∫ x in A, ‖sharpSum N w (x+t)‖^2) ≤ ∑ n ∈ Icc 1 N, w n ^ 2 := by
  have h1 (r : ℕ) : phase r = 1 := by
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I (r : ℤ) using 2
    push_cast
    ring
  have hper : Function.Periodic (fun x : ℝ => ‖sharpSum N w x‖ ^ 2) 1 := by
    intro x
    simp only [sharpSum, mul_add, mul_one, phase_add, h1]
  calc
    _ ≤ ∫ x in line, ‖sharpSum N w (x+t)‖^2 :=
      integral_mono_measure (Measure.restrict_mono ha le_rfl)
        (ae_of_all _ fun _ => sq_nonneg _)
        (int_sq (Set.Subset.refl line) ((continuous_sharpSum N w).comp
          (continuous_id'.add continuous_const)))
    _ = ∫ x in line, ‖sharpSum N w x‖^2 := by
      rw [line, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one]
      rw [intervalIntegral.integral_comp_add_right (fun x => ‖sharpSum N w x‖ ^ 2)]
      simpa only [zero_add, add_comm 1 t] using hper.intervalIntegral_add_eq t 0
    _ = _ := by
      have h := parseval 2 N w
      simpa [mass,mean,energy] using h.symm

theorem test_sq {A : Set ℝ} (hA : MeasurableSet A) (ha : A ⊆ line) {N H : ℕ} {D : ℝ}
    {f : ℝ → ℂ} (hf : Continuous f)
    (hs : ∀ x ∈ A, ‖f x‖ ≤ D * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) :
    (∫ x in A, ‖f x‖ ^ 2) ≤ D^2 * (H : ℝ)^2 * N * (Real.log N)^2 := by
  let v (i : ℕ) (x : ℝ) := ‖SΛ N (x+(i:ℝ)/H)‖
  have hint (i : ℕ) : IntegrableOn (fun x => v i x ^ 2) A :=
    int_sq ha ((continuous_sharpSum N _).comp (continuous_id'.add continuous_const))
  have hsq (x : ℝ) (hx : x ∈ A) :
      ‖f x‖^2 ≤ D^2 * H * ∑ i ∈ range H, v i x ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hs x hx) 2
    rw [mul_pow] at hh
    refine hh.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range, v]
      using sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) (fun i => v i x)
  have hpt (i : ℕ) : (∫ x in A, v i x ^ 2) ≤ N * (Real.log N)^2 := by
    refine (sharp_sq ha N ArithmeticFunction.vonMangoldt ((i:ℝ)/H)).trans ?_
    calc
      _ ≤ ∑ _n ∈ Icc 1 N, (Real.log N)^2 := by
        refine sum_le_sum fun n hn => pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)) _
        · exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
        · exact_mod_cast (mem_Icc.mp hn).2
      _ = _ := by simp [Nat.card_Icc]
  refine (setIntegral_mono_on (int_sq ha hf)
    ((integrable_finsetSum (range H) fun i _ => hint i).const_mul (D^2 * (H:ℝ))) hA hsq).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hint i)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpt i) (by positivity)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

private def err (N n : ℕ) : ℝ :=
  sift (y N) n - partialSum (y N) (j N) n

private theorem rem_sq {A : Set ℝ} (ha : A ⊆ line) {N : ℕ} (hN : 0 < N)
    {g : ℕ → ℝ} {F : ℝ} (hg : ∀ n ∈ Icc 1 N, |g n| ≤ F) (t : ℝ) :
    (∫ x in A, ‖sharpSum N (rem N g) (x+t)‖^2) ≤ F^2 * N * mass N N (err N) / 2 := by
  refine (sharp_sq ha N (rem N g) t).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 N, F^2 * err N n ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      rw [rem, mul_pow, ← sq_abs (g n)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg n hn) 2)
        (sq_nonneg _)
    _ = _ := by
      have hn : 0 < (N : ℝ) := by exact_mod_cast hN
      rw [← mul_sum, mass, mean]
      field_simp

private theorem cheap (H : ℕ) (D F : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, D^2 * (H:ℝ)^2 * F^2 * Real.log N^2 * (logScale N^k)^2 *
      mass N N (err N) ≤ 2 := by
  have h := (mass_tendsto (2 + k*2)).const_mul (D^2 * (H:ℝ)^2 * F^2 * (4:ℝ)^(k*2))
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 2), eventually_gt_atTop (0:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with N hb hn hl
  refine le_trans ?_ hb
  change 1 ≤ Real.log (N : ℝ) at hl
  have hs : logScale N ≤ 4 * Real.log N := by linarith [logScale_le hn]
  have hs' := zero_le_one.trans (one_le_logScale hn)
  have he : 0 ≤ mass N N (err N) := by unfold mass mean; positivity
  calc
    _ ≤ D^2 * (H:ℝ)^2 * F^2 * Real.log N^2 * ((4 * Real.log N)^k)^2 * mass N N (err N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg hs' _) (pow_le_pow_left₀ hs' hs _) _) (by positivity)) he
    _ = _ := by rw [← pow_mul, mul_pow, pow_add]; unfold err; ring

theorem error_bound (H : ℕ) (D F : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ line →
    ∀ {f : ℝ → ℂ}, Continuous f →
    (∀ x ∈ A, ‖f x‖ ≤ D * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) →
    ∀ {g : ℕ → ℝ}, (∀ m ∈ Icc 1 N, |g m| ≤ F) → ∀ t : ℝ,
      ‖∫ x in A, conj (f x) * sharpSum N (rem N g) (x+t)‖ ≤ (N:ℝ) / logScale N ^ k := by
  filter_upwards [cheap H D F k, eventually_gt_atTop (0:ℕ)] with N hb hn
  intro A hA ha f hf hs g hg t
  have hl := zero_lt_one.trans_le (one_le_logScale hn)
  have hc : Continuous (fun x => sharpSum N (rem N g) (x+t)) :=
    (continuous_sharpSum _ _).comp (continuous_id'.add continuous_const)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have hh := (dual_sq ha hf hc).trans (mul_le_mul (test_sq hA ha hf hs)
    (rem_sq ha hn hg t) (integral_nonneg fun _ => sq_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (logScale N^k)^2)).trans ?_
  calc
    _ = (D^2 * (H:ℝ)^2 * F^2 * Real.log N^2 * (logScale N^k)^2 * mass N N (err N)) *
        ((N:ℝ)^2 / 2) := by ring
    _ ≤ 2 * ((N:ℝ)^2 / 2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

end
end Lin2.Trunc

end
