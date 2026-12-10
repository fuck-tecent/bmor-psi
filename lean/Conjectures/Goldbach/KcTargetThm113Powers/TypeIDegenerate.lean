import Conjectures.Goldbach.KcTargetThm113Powers.Sources.ChenProgressionsNThirtiethExceptionalModuli

open Finset Filter
namespace GoldbachPreparation.TypeIDegenerate

/- The square-divisor counting argument through `card_square_multiple_support_le` is
   from Conjectures/Goldbach/B13ResidualShortWindowConcentration.lean (the baseline version). -/
noncomputable section

def squareMultipleSupport (n A : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun m => ∃ h ∈ Ioc A n, h^2 ∣ m)

private theorem sum_inverse_squares_le (A N : ℕ) (A0 : 0 < A) (AN : A ≤ N) :
    (∑ h ∈ Ioc A N, 1/(h : ℝ)^2) ≤ 1/(A : ℝ) - 1/(N : ℝ) := by
  induction N,AN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have eq : Ioc A (k+1) = insert (k+1) (Ioc A k) := by
      ext x
      simp only [mem_Ioc,mem_insert]
      omega
    have outside : k+1 ∉ Ioc A k := by simp
    have kp : (0 : ℝ) < k := by exact_mod_cast (A0.trans_le hk)
    have kt : 1/((k+1 : ℕ) : ℝ)^2 ≤ 1/(k : ℝ) - 1/((k+1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      nlinarith
    rw [eq,sum_insert outside]
    linarith only [ih,kt]

theorem card_square_multiple_support_le {n A : ℕ} (A0 : 0 < A) (AN : A ≤ n) :
    ((squareMultipleSupport n A).card : ℝ) ≤ (n : ℝ)/A := by
  let S (h : ℕ) := (Icc 1 n).filter (fun m => h^2 ∣ m)
  have cover : squareMultipleSupport n A = (Ioc A n).biUnion S := by
    ext m
    simp only [squareMultipleSupport,S,mem_biUnion,mem_filter]
    constructor
    · rintro ⟨mpos,h,hr,d⟩
      exact ⟨h,hr,mpos,d⟩
    · rintro ⟨h,hr,mpos,d⟩
      exact ⟨mpos,h,hr,d⟩
  have count (h : ℕ) : (S h).card = n/h^2 := by
    have same : S h = (range (n+1)).filter (fun m => m ≠ 0 ∧ h^2 ∣ m) := by
      ext m
      simp only [S,mem_filter,mem_Icc,mem_range]
      omega
    rw [same]
    exact Nat.card_multiples' n (h^2)
  calc
    _ ≤ ∑ h ∈ Ioc A n, ((S h).card : ℝ) := by
      rw [cover,← Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ h ∈ Ioc A n, (n : ℝ)/(h : ℝ)^2 := by
      refine sum_le_sum fun h _ => ?_
      rw [count,← Nat.cast_pow]
      exact Nat.cast_div_le
    _ = (n : ℝ)*(∑ h ∈ Ioc A n, 1/(h : ℝ)^2) := by simp_rw [mul_sum,mul_one_div]
    _ ≤ (n : ℝ)/A := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left ((sum_inverse_squares_le A n A0 AN).trans
        (sub_le_self _ (by positivity))) (by positivity)

/-- The Vaughan factor-pairs with a common prime, before imposing cutoffs in d and ℓ. -/
def pairs (Z v : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (v.divisors ×ˢ v.divisors).filter (fun t => t.1 * t.2 ∣ v ∧
    (∀ p ∈ t.1.primeFactors, Z < p) ∧ ¬ t.1.Coprime t.2)

lemma square_support_of_pair {N Z v : ℕ} (hv : v ∈ Icc 1 N) {t : ℕ × ℕ}
    (ht : t ∈ pairs Z v) : v ∈ squareMultipleSupport N Z := by
  classical
  obtain ⟨hprod,hdv,hrough,hbad⟩ := Finset.mem_filter.mp ht
  obtain ⟨p,hp,hpd,hpl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hd := Nat.mem_divisors.mp (Finset.mem_product.mp hprod).1
  have vp : 0 < v := (Finset.mem_Icc.mp hv).1
  have dp : 0 < t.1 := Nat.pos_of_dvd_of_pos hd.1 vp
  have hsmall := hrough p (Nat.mem_primeFactors.mpr ⟨hp,hpd,dp.ne'⟩)
  have hpn := (Nat.le_of_dvd vp (hpd.trans hd.1)).trans (Finset.mem_Icc.mp hv).2
  exact Finset.mem_filter.mpr ⟨hv,p,Finset.mem_Ioc.mpr ⟨hsmall,hpn⟩,
    (show p^2 ∣ t.1 * t.2 by simpa [sq] using (mul_dvd_mul hpd hpl)).trans hdv⟩

lemma sum_divisors_fourth (N : ℕ) (hN : 1 ≤ N) :
    ∑ v ∈ Icc 1 N, (v.divisors.card : ℝ)^4 ≤ (N : ℝ) * (1 + Real.log N)^16 := by
  have hm := ExceptionalModuli.sum_divisors_pow_div_le 4 N hN
  calc _ ≤ ∑ v ∈ Icc 1 N, (N : ℝ) * ((v.divisors.card : ℝ)^4 / (v : ℝ)) := by
          apply Finset.sum_le_sum
          intro v hv
          have vp : (0 : ℝ) < v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          have vN : (v : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hv).2
          rw [← mul_div_assoc,le_div_iff₀ vp,mul_comm ((v.divisors.card : ℝ)^4)]
          gcongr
       _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

/-- A test weight of absolute value at most one can impose both actual cutoffs, a target
interval, the prime quotient condition for the fixed multiplier a and any other sieve signs. -/
def mass (N Z : ℕ) (test : ℕ → ℕ × ℕ → ℝ) : ℝ :=
  ∑ v ∈ Icc 1 N, ∑ t ∈ pairs Z v,
    (ArithmeticFunction.moebius t.1 : ℝ) * ArithmeticFunction.vonMangoldt t.2 * test v t

theorem abs_mass_le {N Z : ℕ} (hZ : 0 < Z) (hZN : Z ≤ N)
    (test : ℕ → ℕ × ℕ → ℝ) (ht : ∀ v ∈ Icc 1 N, ∀ t ∈ pairs Z v, |test v t| ≤ 1) :
    |mass N Z test| ≤ (N : ℝ) * (1 + Real.log N)^9 / Real.sqrt Z := by
  classical
  let S := squareMultipleSupport N Z
  have hN : 1 ≤ N := hZ.trans_le hZN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hz : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hL := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hsub : S ⊆ Icc 1 N := Finset.filter_subset _ _
  let T := fun v : ℕ => ∑ t ∈ pairs Z v,
    (ArithmeticFunction.moebius t.1 : ℝ) * ArithmeticFunction.vonMangoldt t.2 * test v t
  have restrict : mass N Z test = ∑ v ∈ S, T v := by
    symm
    apply Finset.sum_subset hsub
    intro v hv hnot
    apply Finset.sum_eq_zero
    intro t ht'
    exact (hnot (square_support_of_pair hv ht')).elim
  have hTerm {v : ℕ} (hv : v ∈ S) : |T v| ≤ (v.divisors.card : ℝ)^2 * Real.log N := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _t ∈ pairs Z v, Real.log N := by
            apply Finset.sum_le_sum
            intro t ht'
            have hd := Nat.mem_divisors.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).2
            have vp := (Finset.mem_Icc.mp (hsub hv)).1
            have lp := Nat.pos_of_dvd_of_pos hd.1 vp
            have lN := (Nat.le_of_dvd vp hd.1).trans (Finset.mem_Icc.mp (hsub hv)).2
            have hμ : |(ArithmeticFunction.moebius t.1 : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t.1)
            rw [abs_mul,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc _ ≤ (1 : ℝ) * Real.log N * 1 := by
                      gcongr
                      · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
                          (by exact_mod_cast lp) (by exact_mod_cast lN))
                      · exact ht v (hsub hv) t ht'
                 _ = _ := by ring
         _ ≤ _ := by
           simp only [Finset.sum_const,nsmul_eq_mul]
           gcongr
           exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
             (show (v.divisors ×ˢ v.divisors).card = v.divisors.card^2 by simp [sq]) :
             (pairs Z v).card ≤ _)
  have sums : ∑ v ∈ S, (v.divisors.card : ℝ)^4 ≤ (N : ℝ) * (1 + Real.log N)^16 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans (sum_divisors_fourth N hN)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun v => (v.divisors.card : ℝ)^2)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,← pow_mul] at cs
  have cs' : (∑ v ∈ S, (v.divisors.card : ℝ)^2)^2 ≤ ((N:ℝ)/Z) * (N * (1+Real.log N)^16) :=
    cs.trans (mul_le_mul (card_square_multiple_support_le hZ hZN) sums
      (Finset.sum_nonneg (by intros; positivity)) (by positivity))
  have key : ∑ v ∈ S, (v.divisors.card : ℝ)^2 ≤ (N:ℝ) * (1+Real.log N)^8 / Real.sqrt Z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt hz.le]
    convert cs' using 1; ring
  rw [restrict]
  calc _ ≤ ∑ v ∈ S, |T v| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ v ∈ S, (v.divisors.card : ℝ)^2 * Real.log N := Finset.sum_le_sum (fun _ hv => hTerm hv)
       _ ≤ ((N:ℝ) * (1+Real.log N)^8 / Real.sqrt Z) * (1+Real.log N) := by
         rw [← Finset.sum_mul]
         exact mul_le_mul key (by linarith) hL (by positivity)
       _ = _ := by ring

/-- Every fixed power of log N is eventually below the integer roughness cutoff. -/
theorem eventually_log_power_le_cutoff (K ζ : ℝ) (hK : 0 ≤ K) (hζ : 0 < ζ) :
    ∀ᶠ L : ℝ in atTop, L^K ≤ (⌊Real.exp (L^ζ)⌋₊ : ℝ) := by
  have he := (isLittleO_log_rpow_atTop hζ).bound (show 0 < 1 / (K+1) by positivity)
  filter_upwards [he,eventually_ge_atTop (2 : ℝ)] with L hb hL
  have lp : 0 < L := by linarith
  have hp := Real.rpow_pos_of_pos lp ζ
  have hl := Real.log_nonneg (show 1 ≤ L by linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_pos hp] at hb
  have h : (K+1) * Real.log L ≤ L^ζ := by
    have := (le_div_iff₀ (show 0 < K+1 by positivity)).mp (show Real.log L ≤ L^ζ/(K+1) by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hb)
    linarith
  have hpow : L^K * L ≤ Real.exp (L^ζ) := by
    rw [← Real.rpow_add_one lp.ne',Real.rpow_def_of_pos lp]
    exact Real.exp_le_exp.mpr (by linarith)
  have unit : 1 ≤ L^K := Real.one_le_rpow (by linarith) hK
  have hf := Nat.lt_floor_add_one (Real.exp (L^ζ))
  nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ L^K by positivity)]

/-- The signed Möbius/Mangoldt error discarded in Step 1, averaged over the
actual multiplier family with the same reciprocal normalization as the paper.
The test may depend on a, v, d, and ℓ. -/
theorem normalized_degenerate (A D ζ : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L ^ ζ)⌋₊
      ∀ (family : Finset ℕ) (test : ℕ → ℕ → ℕ × ℕ → ℝ),
      (∀ a ∈ family, 0 < a ∧ (a:ℝ) ≤ L^D) →
      (∀ a ∈ family, ∀ v ∈ Icc 1 N, ∀ t ∈ pairs Z v, |test a v t| ≤ 1) →
      (∑ a ∈ family, |mass N Z (test a)|) / (∑ a ∈ family, 1/(a:ℝ)) ≤ (N:ℝ) * L^(-A) := by
  let K := A+D+18
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have grow := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop 2, grow.eventually
    (eventually_log_power_le_cutoff (2*K) ζ (by positivity) hζ),eventually_ge_atTop (1:ℕ)]
    with N hL hg hN
  let L := Real.log (N:ℝ)
  change 2 ≤ L at hL
  let Z := ⌊Real.exp (L ^ ζ)⌋₊
  change L ^ (2*K) ≤ (Z:ℝ) at hg
  have lp : 0 < L := by linarith
  have npos : 0 < (N:ℝ) := by exact_mod_cast hN
  have rs : L^K ≤ Real.sqrt Z := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rwa [← Real.rpow_natCast, ← Real.rpow_mul lp.le, mul_comm K]
  have zpos : 0 < Z := by
    have h := (Real.one_le_rpow (by linarith : 1 ≤ L) (by positivity : 0 ≤ 2*K)).trans hg
    exact_mod_cast h
  have zN : Z ≤ N := by
    apply Nat.floor_le_of_le
    rw [← Real.exp_log npos]
    apply Real.exp_le_exp.mpr
    exact Real.rpow_le_self_of_one_le (by linarith) hζ1
  dsimp only
  intro family test hal ht
  let V : ℝ := ∑ a ∈ family, 1/(a:ℝ)
  have hnonn : 0 ≤ (N:ℝ) * L^(-A) := by positivity
  by_cases empty : family = ∅
  · simpa [empty] using hnonn
  have vp : 0 < V := Finset.sum_pos (fun a ha => by
    have := (hal a ha).1; positivity) (Finset.nonempty_iff_ne_empty.mpr empty)
  apply (div_le_iff₀ vp).mpr
  change _ ≤ (N:ℝ) * L^(-A) * V
  have basic : (N:ℝ) * (1+L)^9 / Real.sqrt Z ≤ (N:ℝ) * L^(-A) / L^D := by
    have low : (1+L)^9 ≤ L^(18:ℝ) := by
      calc (1+L)^9 ≤ (L^2)^9 := pow_le_pow_left₀ (by linarith : 0 ≤ 1+L)
              (by nlinarith [sq_nonneg (L-2)] : 1+L ≤ L^2) 9
           _ = L^(18:ℝ) := by norm_cast; ring
    calc _ ≤ (N:ℝ) * L^(18:ℝ) / L^K :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) rs
         _ = _ := by
           rw [mul_div_assoc,mul_div_assoc,← Real.rpow_sub lp,← Real.rpow_sub lp]
           congr 2
           dsimp [K]; ring
  unfold V
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have ha' := hal a ha
  exact (abs_mass_le zpos zN _ (ht a ha)).trans (basic.trans (by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hnonn (by exact_mod_cast ha'.1) ha'.2))

/-- For a fixed multiplier this is precisely the indicator in the degenerate
part of Vaughan's second (Type I) term, before its common factor 1/V.
The pair predicate already imposes dℓ | v, rough d and (d,ℓ)>1. -/
def vaughanTest (N Z U V a : ℕ) (J : Finset ℕ) (v : ℕ) (t : ℕ × ℕ) : ℝ := by
  classical
  exact if v ∈ J ∧ t.1 ≤ U ∧ t.2 ≤ V ∧
      (∀ p ∈ t.2.primeFactors, Z < p) ∧
      (∀ p ∈ (v / (t.1*t.2)).primeFactors, Z < p) ∧
      a ∣ N-v ∧ ((N-v)/a).Prime then 1 else 0

theorem vaughan_T2_degenerate (A D ζ : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ (family J : Finset ℕ) (U V : ℕ), (∀ a ∈ family, 0 < a ∧ (a:ℝ) ≤ L^D) →
        (∑ a ∈ family, |mass N Z (vaughanTest N Z U V a J)|) /
          (∑ a ∈ family, 1 / (a:ℝ)) ≤ (N:ℝ) * L^(-A) := by
  filter_upwards [normalized_degenerate A D ζ hA hD hζ hζ1] with N h
  dsimp only at h ⊢
  intro family J U V ha
  apply h family _ ha
  intros
  unfold vaughanTest
  split <;> norm_num

/-- In the central interval every Type I modulus h | v is already prime to
both a and N. Here 4ah < N and 4v ≤ 3N imply q > h. -/
theorem central_coprimality {N a q h v : ℕ} (hq : q.Prime) (ha : a.Coprime N)
    (hs : N = v+a*q) (hv : 0 < v) (hcenter : 4*v ≤ 3*N) (hh : h ∣ v)
    (hsize : 4*a*h < N) : h.Coprime a ∧ h.Coprime N := by
  have hqbig : h < q := by
    by_contra! hl
    have hmult := Nat.mul_le_mul_left (4*a) hl
    nlinarith
  constructor
  · by_contra hc
    obtain ⟨p,hp,hph,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpn : p ∣ N := hs ▸ dvd_add (hph.trans hh) (dvd_mul_of_dvd_left hpa q)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpn⟩) ha
  · by_contra hc
    obtain ⟨p,hp,hph,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hprod : p ∣ a*q := (Nat.dvd_add_iff_right (hph.trans hh)).mpr (hs ▸ hpn)
    rcases hp.dvd_mul.mp hprod with hpa | hpq
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpn⟩) ha
    · have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      have bound := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hh hv) hph
      omega

/-- The sizes in Lemma 16.9(ii) imply the central coprimality conclusion
uniformly for all admissible multipliers and both choices of the modulus. -/
theorem central_cutoffs_coprime :
    ∀ᶠ N : ℕ in atTop, ∀ a q h v : ℕ, (a:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
    (h:ℝ) ≤ (N:ℝ)^(23/50:ℝ) → q.Prime → a.Coprime N → N = v+a*q →
    0 < v → 4*v ≤ 3*N → h ∣ v → h.Coprime a ∧ h.Coprime N := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 53/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_gt_atTop 4,eventually_ge_atTop (1:ℕ)] with N h4 hN
  change 4 < (N:ℝ)^(53/100:ℝ) at h4
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  intro a q h v ha hh hq hc hs hv hcen hdv
  apply central_coprimality hq hc hs hv hcen hdv
  have hsize : 4*(a:ℝ)*h < (N:ℝ) := calc
    _ ≤ 4*((N:ℝ)^(1/100:ℝ)*(N:ℝ)^(23/50:ℝ)) := by rw [mul_assoc]; gcongr
    _ < (N:ℝ)^(53/100:ℝ)*((N:ℝ)^(1/100:ℝ)*(N:ℝ)^(23/50:ℝ)) := by gcongr
    _ = N := by rw [← Real.rpow_add np,← Real.rpow_add np]; norm_num
  exact_mod_cast hsize

/-- The originally proposed fixed coefficient, and indeed every multiple of 15,
is locally obstructed for all positive powers of ten. -/
theorem ten_power_multiple_of_fifteen {a j p q : ℕ} (h3 : 3 ∣ a) (h5 : 5 ∣ a)
    (hj : 0 < j) (hp : p.Prime) : 10^j ≠ p+a*q := by
  intro h
  have h5N : 5 ∣ 10^j := (by decide : 5 ∣ 10).trans (dvd_pow_self 10 hj.ne')
  have h5p : 5 ∣ p := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h5 q)).mpr (h ▸ h5N)
  have peq : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5p).symm
  have hmod : 10^j % 3 = 1 := by
    simpa [Nat.ModEq] using (show Nat.ModEq 3 10 1 by decide).pow j
  obtain ⟨k,rfl⟩ := h3
  rw [peq, Nat.mul_assoc] at h
  omega

end
end GoldbachPreparation.TypeIDegenerate
