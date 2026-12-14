import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcCover
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.LinearAndWeyl
import Mathlib.NumberTheory.Harmonic.Bounds

namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

/-- The paper's v₄(d) is the least (in the divisibility order) fourth-power root of d. -/
abbrev v4 (d : ℕ) := Nat.ceilRoot 4 d

private theorem v4_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    v4 (a*b)=v4 a*v4 b := by
  simp only [v4,Nat.ceilRoot,OfNat.ofNat_ne_zero,false_or,ha,hb,mul_ne_zero ha hb,ite_false]
  rw [Nat.factorization_mul_of_coprime h,Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

private theorem v4_prime_pow {p : ℕ} (hp : p.Prime) (h : ℕ) :
    v4 (p^h)=p^((h+3)/4) := by
  simp [v4,Nat.ceilRoot,hp.ne_zero,hp.factorization_pow,Finsupp.prod_single_index,
    show ∀ j : ℕ, j+4-1=j+3 by omega]

private def level (e : ℕ) := 2*(e/4) + min (e % 4) 2

private theorem local_model {p : ℕ} (hp : p.Prime) (e : ℕ) :
    let T := (p:ℝ)^(-(level e:ℝ)/2)
    T ≤ w4 (p^e) ∧ w4 (p^e) ≤ 4*T := by
  dsimp only
  obtain rfl | he := Nat.eq_zero_or_pos e
  · norm_num [level]
  let u := (e-1)/4
  let v := (e-1) % 4 + 1
  have h1 : 1≤v := by dsimp [v]; omega
  have h4 : v≤4 := by dsimp [v]; omega
  have hE : e=4*u+v := by dsimp [u,v]; omega
  have hlev : level e = if v=1 then 2*u+1 else 2*u+2 := by
    unfold level
    split_ifs with hv
    · omega
    · omega
  rw [hE,w4_prime_power hp u v h1 h4,← hE,hlev]
  have hn (t : ℝ) : 0 ≤ (p:ℝ)^t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  split_ifs with hv
  · have hr : -((2*u+1:ℕ):ℝ)/2 = -(u:ℝ)-1/2 := by push_cast; ring
    rw [hr]; constructor <;> linarith only [hn (-(u:ℝ)-1/2)]
  · have hr : -((2*u+2:ℕ):ℝ)/2 = -(u:ℝ)-1 := by push_cast; ring
    rw [hr]; constructor <;> linarith only [hn (-(u:ℝ)-1)]

private theorem local_divisor_bound {p : ℕ} (hp : p.Prime) (n h : ℕ) :
    w4 (p^n) ≤ 4*(v4 (p^h):ℝ)*w4 (p^(n+h)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hstep : level (n+h) ≤ level n+2*((h+3)/4) := by
    unfold level
    omega
  have hR : (level (n+h):ℝ) ≤ (level n:ℝ)+2*(((h+3)/4:ℕ):ℝ) := by exact_mod_cast hstep
  have he : (p:ℝ)^(-(level n:ℝ)/2) ≤ (v4 (p^h):ℝ)*(p:ℝ)^(-(level (n+h):ℝ)/2) := by
    rw [v4_prime_pow hp,Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_add hp']
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hR])
  apply (local_model hp n).2.trans
  calc
    _ ≤ 4*((v4 (p^h):ℝ)*(p:ℝ)^(-(level (n+h):ℝ)/2)) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact (local_model hp _).1

/-- Uniform pointwise form of the prime-power argument (2.12). -/
theorem weight_divisor_bound {q : ℕ} (hq : 0 < q) {d : ℕ} (hd : d∣q) :
    w4 (q/d) ≤ (q.divisors.card:ℝ)^2 * (v4 d:ℝ) * w4 q := by
  revert d
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro d hd
    obtain ⟨h,hh,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    obtain ⟨n,hen⟩ := Nat.exists_eq_add_of_le hh
    have hes : e=n+h := by omega
    have hdv : p^e / p^h = p^n := by rw [hes,pow_add,Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    rw [hdv]
    have hb := local_divisor_bound hp n h
    rw [← hes] at hb
    apply hb.trans
    have hcard : (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]
    rw [hcard]
    gcongr
    · exact w4_nonneg _
    · have h2 : (2:ℝ) ≤ (e+1:ℕ) := by exact_mod_cast (show 2≤e+1 by omega)
      nlinarith only [h2,sq_nonneg (((e+1:ℕ):ℝ)-2)]
  | zero => omega
  | one =>
    intro d hd
    obtain rfl := Nat.dvd_one.mp hd
    norm_num [v4]
  | coprime x y hx hy hc ihx ihy =>
    intro d hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ha0 := Nat.pos_of_dvd_of_pos ha (by omega : 0<x)
    have hb0 := Nat.pos_of_dvd_of_pos hb (by omega : 0<y)
    have hab := (hc.coprime_dvd_left ha).coprime_dvd_right hb
    have hc' := (hc.coprime_dvd_left (Nat.div_dvd_of_dvd ha)).coprime_dvd_right (Nat.div_dvd_of_dvd hb)
    rw [← Nat.div_mul_div_comm ha hb,w4_coprime hc',hc.card_divisors_mul,w4_coprime hc,
      v4_mul ha0.ne' hb0.ne' hab,Nat.cast_mul,Nat.cast_mul,mul_pow]
    apply (mul_le_mul (ihx (by omega) ha) (ihy (by omega) hb) (w4_nonneg _)
      ((w4_nonneg _).trans (ihx (by omega) ha))).trans_eq
    ring

private theorem v4_pos {d : ℕ} (hd : 0 < d) : 0 < v4 d :=
  Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide,hd.ne'⟩)

/-- The quartic instance of Lemma 2.2, uniformly in the modulus. -/
theorem divisor_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      (∑ d ∈ q.divisors, w4 (q/d)/(v4 d:ℝ)) ≤ C*(q:ℝ)^ε*w4 q := by
  obtain ⟨C,hC,hdiv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (show 0 < ε/3 by positivity)
  refine ⟨C^3,pow_pos hC _,fun q hq => ?_⟩
  calc _ ≤ ∑ _d ∈ q.divisors, (q.divisors.card:ℝ)^2*w4 q := by
         apply sum_le_sum
         intro d hd
         apply (div_le_iff₀ (Nat.cast_pos.mpr (v4_pos (Nat.pos_of_mem_divisors hd)))).2
         simpa only [mul_right_comm] using weight_divisor_bound hq (Nat.dvd_of_mem_divisors hd)
       _ = (q.divisors.card:ℝ)^3*w4 q := by simp [nsmul_eq_mul]; ring
       _ ≤ (C*(q:ℝ)^(ε/3))^3*w4 q := by
         exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv q hq) 3)
           (w4_nonneg _)
       _ = _ := by
         rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
         congr 2
         norm_num

/-- Group the harmonic sum by the exact common divisor of the modulus and n⁴. -/
theorem gcd_weight_harmonic {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (∑ n ∈ Icc 1 N, w4 (q / q.gcd (n^4))/(n:ℝ)) ≤
      (∑ d ∈ q.divisors, w4 (q/d)/(v4 d:ℝ))*(harmonic N:ℝ) := by
  have hmap : ∀ n ∈ Icc 1 N, q.gcd (n^4) ∈ q.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q (n^4),hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmap,Finset.sum_mul]
  apply sum_le_sum
  intro d hd
  let S := (Icc 1 N).filter fun n => q.gcd (n^4)=d
  let f := fun n : ℕ => n / v4 d
  have hd0 := v4_pos (Nat.pos_of_mem_divisors hd)
  have hd' : 0 < (v4 d:ℝ) := Nat.cast_pos.mpr hd0
  have hdv {n : ℕ} (hn : n ∈ S) : v4 d ∣ n :=
    (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : (4:ℕ) ≠ 0)).mp
      ((mem_filter.mp hn).2 ▸ Nat.gcd_dvd_right q (n^4))
  have hinj : Set.InjOn f S := by
    intro x hx y hy he
    have h := congrArg (fun z : ℕ => z*v4 d) he
    simpa [f,Nat.div_mul_cancel (hdv hx),Nat.div_mul_cancel (hdv hy)] using h
  have hpos {n : ℕ} (hn : n ∈ S) : 0 < f n :=
    Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hn).1).1 (hdv hn)) hd0
  have hi : S.image f ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨hpos hx,(Nat.div_le_self _ _).trans (mem_Icc.mp (mem_filter.mp hx).1).2⟩
  calc _ = ∑ n ∈ S, (w4 (q/d)/(v4 d:ℝ))*((f n:ℕ):ℝ)⁻¹ := by
         apply sum_congr rfl
         intro n hn
         rw [(mem_filter.mp hn).2]
         have hx : ((f n:ℕ):ℝ)*(v4 d:ℝ) = (n:ℝ) := by exact_mod_cast Nat.div_mul_cancel (hdv hn)
         have hfn : 0 < ((f n:ℕ):ℝ) := Nat.cast_pos.mpr (hpos hn)
         rw [← hx]
         field_simp
       _ = (w4 (q/d)/(v4 d:ℝ)) * ∑ j ∈ S.image f, (j:ℝ)⁻¹ := by rw [sum_image hinj,mul_sum]
       _ ≤ (w4 (q/d)/(v4 d:ℝ)) * ∑ j ∈ Icc 1 N, (j:ℝ)⁻¹ := by
         apply mul_le_mul_of_nonneg_left _ (div_nonneg (w4_nonneg _) hd'.le)
         exact sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)
       _ = _ := by simp [harmonic_eq_sum_Icc]

/-- The quartic instance of Lemma 2.3, with the paper's logarithmic dependence on N. -/
theorem gcd_weight_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q N : ℕ, 0 < q → 2 ≤ N →
      (∑ n ∈ Icc 1 N, w4 (q / q.gcd (n^4))/(n:ℝ)) ≤
        C*(q:ℝ)^ε*w4 q*Real.log N := by
  obtain ⟨C,hC,hs⟩ := divisor_average hε
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C*(1+1/Real.log 2),by positivity,fun q N hq hN => ?_⟩
  have h2N : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) h2N
  have hhar : (harmonic N:ℝ) ≤ (1+1/Real.log 2)*Real.log N := by
    apply (harmonic_le_one_add_log N).trans
    have hone := (one_le_div h2).2 hlog
    calc _ ≤ Real.log N/Real.log 2+Real.log N := add_le_add hone le_rfl
         _ = _ := by ring
  have hhar0 : 0 ≤ (harmonic N:ℝ) := by
    rw [harmonic_eq_sum_Icc]; positivity
  exact (gcd_weight_harmonic hq N).trans ((mul_le_mul (hs q hq) hhar hhar0
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (w4_nonneg _))).trans_eq
    (by ring))

/-- Real upper endpoints in the quartic form of Lemma 2.3. -/
theorem gcd_weight_average_real {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (N : ℝ), 0 < q → 2 ≤ N →
      (∑ n ∈ Icc 1 ⌊N⌋₊, w4 (q / q.gcd (n^4))/(n:ℝ)) ≤
        C*(q:ℝ)^ε*w4 q*Real.log N := by
  obtain ⟨C,hC,hs⟩ := gcd_weight_average hε
  refine ⟨C,hC,fun q N hq hN => ?_⟩
  have hfl : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
  apply (hs q _ hq hfl).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hC.le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (w4_nonneg _))
  exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (by linarith))

/-- The divisor denominator used in (3.9) and (3.16) follows from v₄(d) ∣ d. -/
theorem divisor_average_linear {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      (∑ d ∈ q.divisors, w4 (q/d)/(d:ℝ)) ≤ C*(q:ℝ)^ε*w4 q := by
  obtain ⟨C,hC,hs⟩ := divisor_average hε
  refine ⟨C,hC,fun q hq => le_trans (sum_le_sum fun d hd => ?_) (hs q hq)⟩
  have hd0 := Nat.pos_of_mem_divisors hd
  have hvd : v4 d ∣ d := (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : (4:ℕ) ≠ 0)).mp
    (dvd_pow_self d (by decide))
  apply div_le_div_of_nonneg_left (w4_nonneg _) (Nat.cast_pos.mpr (v4_pos hd0))
  exact_mod_cast Nat.le_of_dvd hd0 hvd

end
end KawadaWooley.QuarticWeight
