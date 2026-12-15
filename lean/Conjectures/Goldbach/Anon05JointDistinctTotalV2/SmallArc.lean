import Conjectures.Goldbach.Anon05Conditional.AcShell
import Conjectures.Goldbach.Anon05JointDistinctTotalV2.Foundation
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

/- Adapted from littlett0704, Anon05Joint (d9dbe967b). -/

section
open Finset GaussDisk GaussianChen Real Filter
open scoped Classical
noncomputable section
namespace Aj05Aux

theorem p_mert : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
    |(∑ p ∈ gPrimaryPrimes ⌊T⌋₊, 1/N p) - log (log T)| ≤ K := by
  obtain ⟨C,hC,h⟩ := gMertens_sum_inv_error
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C/log 2 + |log (log 2)| + log 2,by positivity,?_⟩
  intro T ht
  let n := ⌊T⌋₊ + 1
  have hn : T < (n:ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
  have hn' : 2 ≤ n := by exact_mod_cast (ht.trans hn.le)
  have hnt : (n:ℝ) ≤ T^2 := by
    dsimp [n]
    push_cast
    nlinarith [Nat.floor_le (by linarith : 0 ≤ T)]
  have ht' := log_pos (by linarith : 1 < T)
  have hn'' := log_pos (by linarith : 1 < (n:ℝ))
  have hlo := log_le_log ht' (log_le_log (by linarith : 0 < T) hn.le)
  have hhi := log_le_log hn'' (log_le_log (by linarith : 0 < (n:ℝ)) hnt)
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num) ht'.ne'] at hhi
  have hm := h 2 n le_rfl hn'
  push_cast at hm
  rw [log_div hn''.ne' hl.ne'] at hm
  have he : gPrimaryPrimes ⌊T⌋₊ = gPrimeAnnulus 2 n := by
    ext p
    exact ⟨fun h => mem_filter.mpr ⟨h,gnorm_prime_ge_two (mem_gPrimaryPrimes.mp h).1.2⟩,
      fun h => (mem_filter.mp h).1⟩
  rw [he]
  simp only [N_nat]
  rw [abs_le] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2,hlo,hhi,hl,le_abs_self (log (log 2)),
    neg_le_abs (log (log 2))]

theorem p_v_lim : Tendsto V atTop atTop :=
  (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

theorem p_y_event : ∀ᶠ X : ℕ in atTop,
    2 ≤ (X:ℝ) ∧ 1 ≤ log (V X) ∧ 2 ≤ y X ∧ y X ≤ (X:ℝ) ∧
    log (log (y X)) = V X - (log 10000 + log (V X)) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    p_v_lim.eventually (eventually_ge_atTop 10000),
    p_v_lim.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h] with X hx hv hl hh
  have hx' := log_pos (by linarith : 1 < (X:ℝ))
  have hX : 0 < (X:ℝ) := by linarith
  have hv' : 0 < V X := by linarith
  have hv2 : V X ^ 2 ≤ log X := by
    change ‖log (log X) ^ (2:ℝ)‖ ≤ 1 * ‖log X ^ (1:ℝ)‖ at hh
    rw [Real.rpow_two,Real.rpow_one,one_mul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hx'.le] at hh
    exact hh
  have hlog : log (y X) = log X / (10000 * V X) := by
    rw [y,log_rpow hX,one_div,mul_comm,div_eq_mul_inv]
  refine ⟨hx,hl,?_,?_,?_⟩
  · have hL : 1 ≤ log (y X) := by
      rw [hlog,le_div_iff₀ (by positivity)]
      nlinarith
    exact (log_le_log_iff (by norm_num) (show 0 < y X by unfold y; positivity)).mp
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  · exact Real.rpow_le_self_of_one_le (by linarith : 1 ≤ (X:ℝ))
      ((div_le_iff₀ (by positivity : 0 < 10000 * V X)).mpr (by linarith))
  · rw [hlog,log_div hx'.ne' (by positivity),log_mul (by norm_num) hv'.ne']
    rfl

theorem mertens : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X) ∧
    (∑ p ∈ P X, 1/N p) ≤ 2 * V X := by
  obtain ⟨K,hk,h⟩ := p_mert
  have ht := log_pos (by norm_num : (1:ℝ) < 10000)
  refine ⟨K+log 10000+1,by positivity,?_⟩
  filter_upwards [p_y_event,p_v_lim.eventually (eventually_ge_atTop K)] with X hv hK
  obtain ⟨_,hl,hy,_,he⟩ := hv
  have hh := h _ hy
  rw [abs_le,he] at hh
  unfold P
  rw [abs_le]
  have hc := mul_le_mul_of_nonneg_left hl (show 0 ≤ K+log 10000 by positivity)
  constructor
  · constructor <;> linarith
  · linarith

theorem p_complement : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    P X ⊆ gPrimaryPrimes (4*X) ∧
    (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p) ≤ C * log (V X) := by
  obtain ⟨K,hK,h⟩ := p_mert
  obtain ⟨C,hC,hm⟩ := mertens
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  refine ⟨K+log 3+C,by positivity,?_⟩
  filter_upwards [p_y_event,hm] with X hv hM
  obtain ⟨hx,hv',_,hy,_⟩ := hv
  have hs : P X ⊆ gPrimaryPrimes (4*X) := by
    have hxy : ⌊y X⌋₊ ≤ X := (Nat.floor_mono hy).trans_eq (Nat.floor_natCast X)
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,hp'.trans (hxy.trans (by omega))⟩
  refine ⟨hs,?_⟩
  rw [sum_sdiff_eq_sub hs]
  have h4 := (abs_le.mp (h ((4*X:ℕ):ℝ) (by push_cast; linarith))).2
  rw [Nat.floor_natCast] at h4
  push_cast at h4
  have hp := log_pos (by linarith : 1 < (X:ℝ))
  have hlog : log (4*(X:ℝ)) ≤ 3*log X := by
    have hu := log_le_log (by norm_num : (0:ℝ) < 2) hx
    rw [log_mul (by norm_num) (by linarith),
      show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith
  have hi := log_le_log (log_pos (by linarith : 1 < 4*(X:ℝ))) hlog
  rw [log_mul (by norm_num) hp.ne'] at hi
  change log (log (4*(X:ℝ))) ≤ log 3 + V X at hi
  linarith only [h4,hi,(abs_le.mp hM.1).1,
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ K+log 3 by positivity)]

end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

def coeff (u v : ℂ) (p z : G) : ℂ :=
  1 + (if p ∣ z + 1 then u else 0) + (if p ∣ z then v else 0)

def localMean (u v : ℂ) (p : G) : ℂ := 1 + (u + v) / (N p : ℂ)

def error (u v : ℂ) (X : ℝ) (s : Finset G) (q a : G) : ℂ :=
  (∑ z ∈ coset X q a, ∏ p ∈ s, coeff u v p z) -
    (↑(π * X / N q) : ℂ) * ∏ p ∈ s, localMean u v p

lemma common {q p : G} (h : IsCoprime q p) (X : ℝ) (a b : G) :
    ∃ c, ((coset X q a).filter fun z => p ∣ z - b) = coset X (q*p) c := by
  obtain ⟨u,v,hu⟩ := h
  let c := a + q * (u * (b-a))
  have hq : q ∣ c - a := ⟨u*(b-a), by unfold c; ring⟩
  have hp : p ∣ c - b := ⟨v*(a-b), by unfold c; linear_combination (b-a)*hu⟩
  refine ⟨c, ?_⟩
  ext z
  have aux {d e : G} (hd : d ∣ c - e) : d ∣ z - e ↔ d ∣ z - c := by
    simpa only [sub_sub_sub_cancel_right] using (dvd_sub_left (b := z-e) hd).symm
  simp only [mem_filter, mem_coset, aux hq, aux hp, and_assoc]
  exact and_congr_right fun _ => ⟨fun h' => IsCoprime.mul_dvd ⟨u,v,hu⟩ h'.1 h'.2,
    fun h' => ⟨dvd_of_mul_right_dvd h', dvd_of_mul_left_dvd h'⟩⟩

set_option maxHeartbeats 500000 in
lemma peel (u v : ℂ) (X : ℝ) (s : Finset G) {q p : G} (a : G)
    (hp : p ∉ s) (hc : IsCoprime q p) :
    ∃ b c, error u v X (insert p s) q a =
      error u v X s q a + u * error u v X s (q*p) b + v * error u v X s (q*p) c := by
  obtain ⟨b,hb⟩ := common hc X a (-1)
  obtain ⟨c,hc'⟩ := common hc X a 0
  simp only [sub_neg_eq_add] at hb
  simp only [sub_zero] at hc'
  refine ⟨b,c,?_⟩
  unfold error
  simp only [prod_insert hp, coeff, add_mul, one_mul, ite_mul, zero_mul,
    sum_add_distrib, ← sum_filter, hb, hc', ← mul_sum, localMean, N_mul,
    ← div_div, Complex.ofReal_div, Complex.ofReal_mul]
  ring
end Sieve
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

lemma n_two {p : G} (h : IsPrimaryPrime p) : 2 ≤ N p := by
  have ht : 1 < gnorm p := lt_of_le_of_ne ((gnorm_pos_iff p).mpr h.2.ne_zero)
    (fun he => h.2.not_isUnit ((isUnit_iff_gnorm_eq_one p).mpr he.symm))
  rw [N_nat]
  exact_mod_cast (show 2 ≤ gnorm p from ht)

lemma disjoint_dvd {p z : G} (hp : IsPrimaryPrime p) (hz : p ∣ z) : ¬ p ∣ z + 1 := by
  intro h
  apply hp.2.not_isUnit
  exact isUnit_of_dvd_one (by simpa using dvd_sub h hz)

lemma coeff_le {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {p : G} (hp : IsPrimaryPrime p) (z : G) : ‖coeff u v p z‖ ≤ 1 := by
  by_cases h : p ∣ z
  · simpa [coeff, h, disjoint_dvd hp h] using hv
  by_cases h' : p ∣ z + 1
  · simpa [coeff, h, h'] using hu
  simp [coeff, h, h']

lemma mean_le {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {p : G} (hp : IsPrimaryPrime p) : ‖localMean u v p‖ ≤ 1 := by
  have hn := n_two hp
  have hpos : 0 < N p := by linarith
  have he : localMean u v p = (↑(N p - 2) + (1 + u) + (1 + v)) / (N p : ℂ) := by
    unfold localMean
    push_cast
    have hn' : (N p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos, one_mul]
  have h := norm_add_le_of_le (norm_add_le_of_le (le_refl ‖(↑(N p - 2) : ℂ)‖) hu) hv
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn)] at h
  exact h.trans (by linarith)

def edge (X : ℝ) := 10 * √X + 33

lemma coset_edge {X : ℝ} (hx : 0 ≤ X) {q : G} (hq : q ≠ 0) (a : G) :
    |((coset X q a).card : ℝ) - π * X / N q| ≤ edge X := by
  refine (coset_count hx hq a).trans ?_
  unfold edge
  gcongr
  exact div_le_self hx (N_ge hq)

lemma start {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {X : ℝ} (hx : 0 ≤ X) {s : Finset G} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    {q : G} (hq : q ≠ 0) (a : G) :
    ‖error u v X s q a‖ ≤ edge X + 2 * (π * X / N q) := by
  have h1 : ‖∑ z ∈ coset X q a, ∏ p ∈ s, coeff u v p z‖ ≤ (coset X q a).card := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ coset X q a, (1:ℝ) := sum_le_sum fun z _ => by
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => coeff_le hu hv (hs p hp) z
      _ = _ := by simp
  have h2 : ‖∏ p ∈ s, localMean u v p‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => mean_le hu hv (hs p hp)
  have hc := (abs_le.mp (coset_edge hx hq a)).2
  have hn := N_pos hq
  unfold error
  refine (norm_sub_le_of_le h1 (norm_mul_le_of_le (le_refl ‖(↑(π * X / N q) : ℂ)‖) h2)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith
end Sieve
end Aj05Aux
end
end

section
open GaussDisk GaussianChen Real Finset Filter Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

def p_term (t : ℝ) : ℂ := Complex.I * t - (t:ℂ)^2 / 2

def p_dir (s t : ℝ) := p_term t + p_term s

def p_wave (v s t : ℝ) := Complex.exp ((v:ℂ) * p_dir s t)

theorem p_phase_err {r t : ℝ} (hr : r ≤ 1) (ht : |t| ≤ r) :
    ‖phase t - 1 - p_term t‖ ≤ r^3 * exp 1 := by
  have he : phase t - 1 - p_term t = Complex.exp (Complex.I*t) -
      ∑ m ∈ range 3, (Complex.I * (t:ℂ))^m / (m.factorial:ℂ) := by
    norm_num [sum_range_succ,Nat.factorial,p_term,phase,mul_pow,Complex.I_sq]
    ring
  rw [he]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht 3)
    (exp_le_exp.mpr (ht.trans hr)) (exp_pos _).le
    (pow_nonneg ((abs_nonneg t).trans ht) _)

theorem p_term_le {r t : ℝ} (hr : r ≤ 1) (ht : |t| ≤ r) :
    ‖p_term t‖ ≤ 2*r := by
  have hr' := (abs_nonneg t).trans ht
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  have hs := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at hs
  nlinarith

theorem p_dir_le {r s t : ℝ} (hr : r ≤ 1) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    ‖p_dir s t‖ ≤ 4*r :=
  (norm_add_le_of_le (p_term_le hr ht) (p_term_le hr hs)).trans_eq (by ring)

theorem p_wave_le {v : ℝ} (hv : 0 ≤ v) (s t : ℝ) : ‖p_wave v s t‖ ≤ 1 := by
  rw [p_wave,Complex.norm_exp,Real.exp_le_one_iff,Complex.re_ofReal_mul]
  apply mul_nonpos_of_nonneg_of_nonpos hv
  simp [p_dir,p_term,sq,Complex.mul_re]
  nlinarith [sq_nonneg s,sq_nonneg t]

theorem p_mean_le (s t : ℝ) {p : G} (hp : IsPrimaryPrime p) :
    ‖Sieve.localMean (phase t - 1) (phase s - 1) p‖ ≤ 1 := by
  apply Sieve.mean_le _ _ hp <;> rw [add_sub_cancel,phase,Complex.norm_exp_I_mul_ofReal]

theorem p_local {r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    {p : G} (hp : IsPrimaryPrime p) :
    ‖Sieve.localMean (phase t - 1) (phase s - 1) p - p_wave (1/N p) s t‖ ≤
      2*exp 1*r^3 * (1/N p) + 16*r^2 * (1/(N p)^2) := by
  have hr' : 0 ≤ r := (abs_nonneg t).trans ht
  have hr1 : r ≤ 1 := by linarith
  have hp2 := Sieve.n_two hp
  have hp0 : 0 < N p := by linarith
  let u := p_dir s t / (N p:ℂ)
  have hu : ‖u‖ ≤ 4*r / N p := by
    rw [show u = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hp0.le]
    exact div_le_div_of_nonneg_right (p_dir_le hr1 hs ht) hp0.le
  have hu1 : ‖u‖ ≤ 1 := hu.trans ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : p_wave (1/N p) s t = Complex.exp u := by
    rw [p_wave,Complex.ofReal_div,Complex.ofReal_one,one_div,inv_mul_eq_div]
  rw [hw]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1+u) _).trans (add_le_add ?_ ?_)
  · have he : Sieve.localMean (phase t - 1) (phase s - 1) p - (1+u) =
        ((phase t - 1 - p_term t) + (phase s - 1 - p_term s)) / (N p:ℂ) := by
      unfold Sieve.localMean u p_dir
      ring
    rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg hp0.le]
    exact (div_le_div_of_nonneg_right (norm_add_le_of_le
      (p_phase_err hr1 ht) (p_phase_err hr1 hs)) hp0.le).trans_eq (by ring)
  · rw [norm_sub_rev,← sub_sub]
    exact ((Complex.norm_exp_sub_one_sub_id_le hu1).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu 2)).trans_eq (by ring)

end Aj05

namespace Aj05

theorem p_prod {r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (A : Finset G) (hA : ∀ p ∈ A, IsPrimaryPrime p) :
    ‖(∏ p ∈ A, Sieve.localMean (phase t - 1) (phase s - 1) p) -
      p_wave (∑ p ∈ A, 1/N p) s t‖ ≤
      2*exp 1*r^3 * (∑ p ∈ A, 1/N p) + 16*r^2 * (∑ p ∈ A, 1/(N p)^2) := by
  induction A using Finset.induction_on with
  | empty => simp [p_wave]
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have hA' (q : G) (hq : q ∈ A) := hA q (mem_insert_of_mem hq)
    let a := ∑ p ∈ A, 1/N p
    let u := Sieve.localMean (phase t - 1) (phase s - 1) p
    have hw : p_wave (1/N p + a) s t = p_wave (1/N p) s t * p_wave a s t := by
      rw [p_wave,Complex.ofReal_add,add_mul,Complex.exp_add]
      rfl
    have ha : 0 ≤ a := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
    rw [prod_insert hp,sum_insert hp,sum_insert hp,hw,mul_add,mul_add,add_add_add_comm,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u * p_wave a s t) _).trans ?_
    unfold u
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (p_mean_le _ _ hp')).trans (ih hA'))
      ((mul_le_of_le_one_right (norm_nonneg _) (p_wave_le ha s t)).trans (p_local hr hs ht hp'))

theorem p_exp_dist {z w : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) (hw : ‖Complex.exp w‖ ≤ 1) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2 * ‖z-w‖ := by
  by_cases h : ‖z-w‖ ≤ 1
  · have he : Complex.exp z - Complex.exp w = (Complex.exp (z-w)-1) * Complex.exp w := by
      rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
    rw [he,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (Complex.norm_exp_sub_one_le h)
  exact (norm_sub_le _ _).trans (by linarith)

theorem p_convert {r s t a v K : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hh : |a-v| ≤ K) :
    ‖p_wave a s t - bell v s * bell v t‖ ≤ 8*K*r := by
  have he : bell v s * bell v t = p_wave v s t := by
    unfold bell p_wave p_dir p_term
    rw [← Complex.exp_add]
    congr 1
    ring
  have hp := (abs_nonneg _).trans hh
  rw [he]
  refine (p_exp_dist (p_wave_le ha s t) (p_wave_le hv s t)).trans ?_
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hh (p_dir_le (by linarith) hs ht)
    (norm_nonneg _) hp) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

theorem p_global {X : ℕ} {C r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (hv : 0 ≤ V X) (hm : |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X))
    (hm' : (∑ p ∈ P X, 1/N p) ≤ 2 * V X) :
    ‖law X s t - bell (V X) s * bell (V X) t‖ ≤
      4*exp 1*r^3*V X + 16*r^2 + 8*(C*log (V X))*r := by
  have hA (p : G) (h : p ∈ P X) := (mem_gPrimaryPrimes.mp h).1
  have ha : 0 ≤ ∑ p ∈ P X, 1/N p := sum_nonneg fun _ _ => one_div_nonneg.mpr (N_nn _)
  have hr' := (abs_nonneg s).trans hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p_wave (∑ p ∈ P X, 1/N p) s t) _).trans
    (add_le_add ?_ (p_convert hr hs ht ha hv hm))
  refine (p_prod hr hs ht (P X) hA).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*exp 1*r^3)).trans_eq (by ring)
  · exact mul_le_of_le_one_right (by positivity)
      ((Ac05.shell ⌊y X⌋₊).trans (by norm_num))

end Aj05

namespace Aj05

theorem p_small {v C : ℝ} (hv : 1 ≤ v) (hc : 0 < C) :
    let r := v ^ (-7/16:ℝ)
    4*exp 1*r^3*v + 16*r^2 + 8*(C*log v)*r ≤
      (4*exp 1+16+64*C) * v^(-1/4:ℝ) := by
  intro r
  have hv' : 0 < v := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have h₁ : r^3 * v ≤ v^(-1/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hv'.le,← Real.rpow_add_one hv'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  have h₂ : r^2 ≤ v^(-1/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hv'.le]
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  have h₃ : log v * r ≤ 8 * v^(-1/4:ℝ) := by
    have hl := Real.log_le_self (show 0 ≤ v^(1/8:ℝ) by positivity)
    rw [Real.log_rpow hv'] at hl
    refine (mul_le_mul_of_nonneg_right
      (show log v ≤ 8*v^(1/8:ℝ) by linarith) hr).trans ?_
    unfold r
    rw [mul_assoc,← Real.rpow_add hv']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
      (by norm_num)
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add
      (by rw [mul_assoc (4*exp 1)]; exact mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (by linarith only [mul_le_mul_of_nonneg_left h₃ hc.le])

theorem approx : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
    |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
    ‖law X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨C,hc,hm⟩ := Aj05Aux.mertens
  refine ⟨4*exp 1+16+64*C,by positivity,?_⟩
  have hlim : Tendsto (fun X => (V X)^(-7/16:ℝ)) atTop (nhds 0) := by
    rw [show (-7/16:ℝ) = -(7/16) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/16)).comp p_v_lim
  filter_upwards [hm,p_v_lim.eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with X hm' hv hr
  intro s t hs ht
  have h : (V X)^(-7/16:ℝ) < 1/2 := hr
  exact (p_global h.le hs ht (by linarith) hm'.1 hm'.2).trans (p_small hv hc)

end Aj05
end
end

section
open Finset Real Filter GaussianChen GaussDisk UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Aj05Aux

theorem p_omega_mul {z w : G} (hz : z ≠ 0) (hw : w ≠ 0) :
    omega (z*w) = omega z + omega w := by
  unfold omega
  rw [Multiset.card_eq_card_of_rel (factors_mul hz hw),Multiset.card_add]

theorem p_omega_prod (z : G) (A : Finset G) (hA : ∀ p ∈ A, Prime p) :
    omega (∏ p ∈ A, p ^ gVal z p) = ∑ p ∈ A, gVal z p := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty,omega,(factors_eq_zero one_ne_zero).mpr isUnit_one,
      Multiset.card_zero]
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have ht (r : G) (hr : r ∈ A) := hA r (mem_insert_of_mem hr)
    have ht' : (∏ r ∈ A, r ^ gVal z r) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (ht r hr).ne_zero)
    rw [prod_insert hp,sum_insert hp,p_omega_mul (pow_ne_zero _ hp'.ne_zero) ht',ih ht]
    unfold omega
    rw [Multiset.card_eq_card_of_rel (factors_pow _),Multiset.card_nsmul,
      card_factors_of_irreducible hp'.irreducible,mul_one]

theorem p_omega_eq {z : G} (hz : z ≠ 0) {M : ℕ} (hM : gnorm z ≤ M) :
    omega z = ∑ p ∈ gPrimaryPrimes M, gVal z p := by
  have hs : gPrimeFactors z ⊆ gPrimaryPrimes M := by
    intro p hp
    obtain ⟨_,hp,hd⟩ := mem_gPrimeFactors.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,(gnorm_le_of_dvd hz hd).trans hM⟩
  obtain ⟨u,hu⟩ := associated_prod_gPrimeFactors z hz
  have hu' : omega u = 0 := by
    rw [omega,(factors_eq_zero u.ne_zero).mpr u.isUnit,Multiset.card_zero]
  rw [← sum_subset hs (f:=gVal z) (fun p hp hnot =>
    gVal_eq_zero_of_not_mem hz (mem_gPrimaryPrimes.mp hp).1 hnot)]
  rw [← p_omega_prod z _ (fun p h => (mem_gPrimeFactors.mp h).2.1.2),
    ← hu,p_omega_mul hz u.ne_zero,hu',add_zero]

def p_hit (q z : G) : ℝ := if q ∣ z then 1 else 0

theorem p_val {p z : G} (hz : z ≠ 0) {M : ℕ} (hM : gnorm z ≤ M) (hp : Prime p) :
    (gVal z p:ℝ) = p_hit p z + ∑ k ∈ range M, p_hit (p^(k+2)) z := by
  have hb := gnorm_le_of_dvd hz (pow_gVal_dvd hz hp)
  rw [gnorm_pow] at hb
  have hk : gVal z p ≤ M := (Nat.lt_two_pow_self (n:=gVal z p)).le.trans
    ((Nat.pow_le_pow_left (gnorm_prime_ge_two hp) _).trans (hb.trans hM))
  have he : (range M).filter (fun k => p^(k+2) ∣ z) = range (gVal z p-1) := by
    ext k
    rw [mem_filter,mem_range,mem_range,pow_dvd_iff_le_gVal hz hp]
    omega
  have hs : (∑ k ∈ range M, p_hit (p^(k+2)) z) = ((gVal z p-1:ℕ):ℝ) := by
    simp only [p_hit,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_range]
  rw [hs,p_hit,← gVal_pos_iff hz hp]
  split
  · rw [Nat.cast_sub (by omega : 1 ≤ gVal z p),Nat.cast_one]
    ring
  · simp [show gVal z p = 0 by omega]

def p_rest (X : ℕ) (z : G) : ℝ := (omega z:ℝ) - small X z
def p_ball (M : ℕ) := (disk M).erase 0

theorem p_rest_eq (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    {z : G} (hz : z ∈ p_ball (4*X)) :
    p_rest X z = (∑ p ∈ gPrimaryPrimes (4*X) \ P X, p_hit p z) +
      ∑ p ∈ gPrimaryPrimes (4*X), ∑ k ∈ range (4*X), p_hit (p^(k+2)) z := by
  obtain ⟨hz₀,hz'⟩ := mem_erase.mp hz
  rw [mem_disk,N_nat,Nat.cast_le] at hz'
  have hs : (small X z : ℝ) = ∑ p ∈ P X, p_hit p z := by
    simp only [small,p_hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [p_rest,hs,p_omega_eq hz₀ hz',Nat.cast_sum,
    sum_congr rfl (fun p hp => p_val hz₀ hz' (mem_gPrimaryPrimes.mp hp).1.2),
    sum_add_distrib,sum_sdiff_eq_sub hP]
  ring

theorem p_rest_nn (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    {z : G} (hz : z ∈ p_ball (4*X)) : 0 ≤ p_rest X z := by
  have hp (q : G) : 0 ≤ p_hit q z := by unfold p_hit; split <;> simp
  rw [p_rest_eq _ hP hz]
  exact add_nonneg (sum_nonneg fun _ _ => hp _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hp _)

theorem p_hit_sum (M : ℕ) {q : G} (hq : q ≠ 0) :
    (∑ z ∈ p_ball M, p_hit q z) ≤ 47 * M * (1 / N q) := by
  let S := (p_ball M).filter (fun z => q ∣ z)
  have he : (∑ z ∈ p_ball M, p_hit q z) = (S.card:ℝ) := by
    simp only [p_hit,S,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hp := N_pos hq
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hz₀,hz⟩ := mem_erase.mp hz
    have hM := (N_dvd hz₀ hd).trans (mem_disk.mp hz)
    have hsub : S ⊆ coset M q 0 := by
      intro w hw
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_erase.mp hw).2,by simpa using hw'⟩
    have h₁ : 1 ≤ (M:ℝ) / N q := (le_div_iff₀ hp).mpr (by simpa)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    exact (coset_le (Nat.cast_nonneg M) hq 0 h₁ le_rfl).trans_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  positivity

theorem p_geo {r : ℝ} (hr : 2 ≤ r) (M : ℕ) :
    (∑ k ∈ range M, 1 / r^(k+2)) ≤ 2 * (1 / r^2) := by
  have hr' : 0 < r := by linarith
  induction M with
  | zero => rw [sum_range_zero]; positivity
  | succ M ih =>
    rw [sum_range_succ']
    have he : (∑ k ∈ range M, 1 / r^(k+1+2)) =
        (∑ k ∈ range M, 1 / r^(k+2)) / r := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [show k+1+2 = (k+2)+1 by omega,pow_succ,div_div]
    rw [he]
    have hi : (∑ k ∈ range M, 1 / r^(k+2)) / r ≤ 1 / r^2 := by
      rw [div_le_iff₀ hr']
      exact ih.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr (by positivity))
    linarith

theorem p_power_sum (M : ℕ) :
    (∑ p ∈ gPrimaryPrimes M, ∑ k ∈ range M, ∑ z ∈ p_ball M, p_hit (p^(k+2)) z) ≤
      47 * (M:ℝ) := by
  have h (p : G) (hp : p ∈ gPrimaryPrimes M) :
      (∑ k ∈ range M, ∑ z ∈ p_ball M, p_hit (p^(k+2)) z) ≤
        (47 * M) * (2 * (1 / (N p)^2)) := by
    have hp' := (mem_gPrimaryPrimes.mp hp).1.2
    have h₂ : 2 ≤ N p := by rw [N_nat]; exact_mod_cast gnorm_prime_ge_two hp'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p_geo h₂ M) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun k _ => (p_hit_sum M (pow_ne_zero (k+2) hp'.ne_zero)).trans_eq
      (by rw [N_pow])
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Ac05.shell M])

end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

theorem p_mean (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X)) :
    (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      47 * (↑(4*X:ℕ):ℝ) * ((∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1 / N p) + 1) := by
  rw [sum_congr rfl (fun _ hz => p_rest_eq X hP hz),sum_add_distrib,mul_add,mul_one]
  apply add_le_add
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun p hp =>
      p_hit_sum _ (mem_gPrimaryPrimes.mp (mem_sdiff.mp hp).1).1.2.ne_zero
  rw [sum_comm]
  simp_rw [sum_comm (s:=p_ball (4*X))]
  exact p_power_sum _

theorem p_in (X : ℕ) (hx : 1 ≤ (X:ℝ)) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    As05.Z w ∈ p_ball (4*X) ∧ As05.Z w + 1 ∈ p_ball (4*X) := by
  obtain ⟨h,h₁,h₂⟩ := As05.in_S.mp hw
  rw [mem_disk] at h
  constructor
  · exact mem_erase.mpr ⟨h₁,mem_disk.mpr (by push_cast; linarith)⟩
  · refine mem_erase.mpr ⟨h₂,mem_disk.mpr ?_⟩
    push_cast
    have ht := N_add (As05.Z w) 1
    rw [N_one] at ht
    linarith

theorem p_pull (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (f : ℤ × ℤ → G) (hf : Function.Injective f)
    (hg : ∀ w ∈ As05.S X, f w ∈ p_ball (4*X)) :
    (∑ w ∈ As05.S X, p_rest X (f w)) ≤ ∑ z ∈ p_ball (4*X), p_rest X z := by
  rw [← sum_image (f:=p_rest X) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg)
    (fun _ hz _ => p_rest_nn X hP hz)

theorem p_phase (s t : ℝ) : ‖phase s - phase t‖ ≤ 2*|s-t| := by
  have he : phase s - phase t = (phase (s-t) - 1)*phase t := by
    unfold phase
    rw [sub_mul,← Complex.exp_add,one_mul,Complex.ofReal_sub]
    ring_nf
  rw [he,norm_mul,show ‖phase t‖ = 1 from Complex.norm_exp_I_mul_ofReal t,mul_one]
  by_cases h : |s-t| ≤ 1
  · have hh : ‖Complex.I * (↑(s-t):ℂ)‖ = |s-t| := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (hh.trans_le h)).trans_eq (by rw [hh])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,phase,Complex.norm_exp_I_mul_ofReal]
  linarith

theorem p_loc (X : ℕ) (hx : 1 ≤ (X:ℝ)) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (t * ((omega (As05.Z w + 1) : ℝ) - (omega (As05.Z w) : ℝ))) -
      phase (t * ((small X (As05.Z w + 1) : ℝ) - (small X (As05.Z w) : ℝ)))‖ ≤
      2*|t| *(p_rest X (As05.Z w + 1) + p_rest X (As05.Z w)) := by
  refine (p_phase _ _).trans ?_
  rw [← mul_sub,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sub_sub_sub_comm]
  exact le_trans (abs_sub _ _) (by
    change |p_rest X (As05.Z w+1)| + |p_rest X (As05.Z w)| ≤ _
    rw [abs_of_nonneg (p_rest_nn X hP (p_in X hx hw).2),
      abs_of_nonneg (p_rest_nn X hP (p_in X hx hw).1)])

theorem tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    ‖total X t - trunc X t‖ ≤ C * |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  refine ⟨752*(C+1),by positivity,?_⟩
  filter_upwards [h,p_y_event,eventually_ge_atTop 10000] with X hx hv hg
  intro t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hs : 0 < ((As05.S X).card:ℝ) := by linarith
  have hm : (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      188 * (As05.S X).card * ((C+1)*log (V X)) := by
    refine (p_mean X hx.1).trans ?_
    push_cast
    have hl := hv.2.1
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1 ≤ (C+1)*log (V X)
        by linarith [hx.2]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (p_pull X hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (p_pull X hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  rw [total,trunc,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ hw => p_loc X hX hx.1 t hw)).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity : 0 ≤ 2*|t|)).trans_eq ?_
  ring

end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

lemma cut_point {X : ℕ} (hx : 1 ≤ (X:ℝ)) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (s t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (s * (omega (As05.Z w) : ℝ) + t * (omega (As05.Z w + 1) : ℝ)) -
      phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))‖ ≤
      2 * max |s| |t| * (p_rest X (As05.Z w) + p_rest X (As05.Z w + 1)) := by
  refine (p_phase _ _).trans ?_
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
  have h := p_rest_nn X hP (p_in X hx hw).1
  have h' := p_rest_nn X hP (p_in X hx hw).2
  rw [abs_mul,abs_mul,mul_add]
  change |s| * |p_rest X (As05.Z w)| + |t| * |p_rest X (As05.Z w + 1)| ≤ _
  rw [abs_of_nonneg h,abs_of_nonneg h']
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h')

theorem dropped : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
    ‖cf X s t - cut X s t‖ ≤ C * max |s| |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  refine ⟨752*(C+1),by positivity,?_⟩
  filter_upwards [h,p_y_event,eventually_ge_atTop 10000] with X hx hv hg
  intro s t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hs : 0 < ((As05.S X).card:ℝ) := by linarith
  have hm : (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      188 * (As05.S X).card * ((C+1)*log (V X)) := by
    refine (p_mean X hx.1).trans ?_
    push_cast
    have hl := hv.2.1
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1 ≤ (C+1)*log (V X)
        by linarith [hx.2]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (p_pull X hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (p_pull X hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  rw [cf,cut,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ hw => cut_point hX hx.1 s t hw)).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ 2 * max |s| |t|)).trans_eq ?_
  ring

end Aj05
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by simp [phase,Complex.norm_exp]

lemma shift_phase (t : ℝ) (ht : |t| ≤ 1/200) : ‖phase t - 1‖ ≤ 1/100 := by
  have h : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
  have hm := Complex.norm_exp_sub_one_le (h.le.trans (ht.trans (by norm_num)))
  rw [h] at hm
  exact hm.trans (by linarith)

lemma phase_prod (X : ℕ) (s t : ℝ) (z : G) :
    (∏ p ∈ P X, coeff (phase t - 1) (phase s - 1) p z) =
      phase (t * small X (z+1) + s * small X z) := by
  have h (p : G) (hp : p ∈ P X) :
      coeff (phase t - 1) (phase s - 1) p z =
        (if p ∣ z + 1 then phase t else 1) * (if p ∣ z then phase s else 1) := by
    by_cases a : p ∣ z
    · simp [coeff, a, disjoint_dvd (mem_gPrimaryPrimes.mp hp).1 a]
    by_cases b : p ∣ z + 1 <;> simp [coeff, a, b]
  rw [prod_congr rfl h, prod_mul_distrib,
    ← prod_filter (fun p => p ∣ z+1) (fun _ => phase t),
    ← prod_filter (fun p => p ∣ z) (fun _ => phase s),
    prod_const,prod_const,phase,phase,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  apply congrArg Complex.exp
  unfold small
  push_cast
  ring

end Sieve
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

lemma endpoints {X : ℕ} (hx : 2 ≤ (X:ℝ)) (g : G → ℂ) :
    (∑ w ∈ As05.S X, g (As05.Z w)) =
    (∑ z ∈ disk X, g z) - g 0 - g (-1) := by
  let h (z : G) := g z - (if z = 0 then g z else 0) - (if z = -1 then g z else 0)
  have hh := As05.S_sum X h (by simp [h]) (by simp [h])
  have hz : (0:G) ∈ disk X := by simp
  have hm : (-1:G) ∈ disk X := by rw [mem_disk,N_neg,N_one];linarith
  calc
    _ = ∑ w ∈ As05.S X, h (As05.Z w) := by
      refine sum_congr rfl fun w hw => ?_
      have he := (As05.in_S.mp hw).2
      have hn : As05.Z w ≠ -1 := mt add_eq_zero_iff_eq_neg.mpr he.2
      simp [h,he.1,hn]
    _ = _ := by rw [← hh];simp only [h,sum_sub_distrib,sum_ite_eq',ite_eq_left hz,ite_eq_left hm]

lemma transfer {X : ℕ} (hx : 2 ≤ (X:ℝ)) (f : G → ℂ) (c : ℂ)
    (hf : ∀ z, ‖f z‖ ≤ 1) (hc : ‖c‖ ≤ 1) {E : ℝ}
    (he : ‖(∑ z ∈ disk X, f z) - (↑(π * X) : ℂ) * c‖ ≤ E) :
    ‖(∑ w ∈ As05.S X, f (As05.Z w)) - ((As05.S X).card:ℂ) * c‖ ≤
      E + edge X + 4 := by
  have h : ‖(↑(π * X) : ℂ) - ((disk X).card : ℂ)‖ ≤ edge X := by
    rw [norm_sub_rev, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact disk_count (by positivity)
  have hd : ‖∑ z ∈ disk X, (f z - c)‖ ≤ E + edge X := by
    have a := norm_add_le_of_le he (norm_mul_le_of_le h hc)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [mul_one] at a
    convert a using 2
    ring
  have hz (z) := norm_sub_le_of_le (hf z) hc
  have b := norm_sub_le_of_le (norm_sub_le_of_le hd (hz 0)) (hz (-1))
  rw [← endpoints hx (fun z => f z - c),sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  exact b.trans (by linarith)

end Sieve
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

/-- The first term budgets the boundary errors over all congruences.
The second term pays for stopping the recursive expansion at depth k. -/
def major (X : ℝ) (s : Finset G) (q : G) (k : ℕ) :=
  edge X * ((s.card : ℝ) + 1)^k +
  2 * (π * X / N q) * exp ((∑ p ∈ s, 1 / N p)/25) / 2^k

lemma at_zero {X : ℝ} (hx : 0 ≤ X) (s : Finset G) (q : G) :
    edge X + 2 * (π * X / N q) ≤ major X s q 0 := by
  simp only [major, pow_zero, div_one, mul_one]
  have hh : 0 ≤ ∑ p ∈ s, 1 / N p :=
    sum_nonneg fun p _ => div_nonneg zero_le_one (N_nn p)
  have hn := N_nn q
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by positivity)))

lemma at_empty {X : ℝ} (hx : 0 ≤ X) (q : G) (k : ℕ) : edge X ≤ major X ∅ q k := by
  have hn := N_nn q
  simp only [major, card_empty, Nat.cast_zero, zero_add, one_pow, mul_one]
  exact le_add_of_nonneg_right (by positivity)

lemma step_edge {E n : ℝ} (he : 0 ≤ E) (hn : 1 ≤ n) (k : ℕ) :
    E * n^(k+1) + 1/50 * (E * n^k) ≤ E * (n+1)^(k+1) := by
  have hn' : 0 ≤ n := by linarith
  rw [pow_succ, pow_succ]
  have hm := pow_le_pow_left₀ hn' (show n ≤ n+1 by linarith) k
  calc
    _ ≤ E * (n^k * (n+1)) := by nlinarith [mul_nonneg he (pow_nonneg hn' k)]
    _ ≤ _ := by gcongr

lemma step_tail {D L P : ℝ} (hd : 0 ≤ D) (_hp : 0 < P) (k : ℕ) :
    2 * D * exp (L / 25) / 2^(k+1) +
      1 / 50 * (2 * (D / P) * exp (L / 25) / 2^k) ≤
    2 * D * exp ((1 / P + L) / 25) / 2^(k+1) := by
  rw [add_div, exp_add, pow_succ]
  calc
    _ = 2 * D * (((1/P)/25+1) * exp (L / 25)) / (2^k * 2) := by ring
    _ ≤ _ := by
      have := add_one_le_exp (1/P/25)
      gcongr

set_option maxHeartbeats 500000 in
lemma step_major {X : ℝ} (hx : 0 ≤ X) {s : Finset G} {q p : G}
    (hp : p ∉ s) (hpr : IsPrimaryPrime p) (k : ℕ) :
    major X s q (k+1) + 1/100 * major X s (q*p) k + 1/100 * major X s (q*p) k
      ≤ major X (insert p s) q (k+1) := by
  have hn := N_nn q
  have ha := step_edge (show 0 ≤ edge X by unfold edge; positivity)
    (show 1 ≤ (s.card:ℝ) + 1 by simp) k
  have hb := step_tail (L := ∑ p ∈ s, 1 / N p)
    (show 0 ≤ π * X / N q by positivity) (N_pos hpr.2.ne_zero) k
  simp only [major, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, sum_insert hp, N_mul,
    ← div_div]
  linarith only [ha,hb]

end Sieve
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

set_option maxHeartbeats 500000 in
theorem estimate {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    (hu' : ‖u‖ ≤ 1/100) (hv' : ‖v‖ ≤ 1/100)
    {X : ℝ} (hx : 0 ≤ X) {s : Finset G} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    {q : G} (hq : q ≠ 0) (hc : ∀ p ∈ s, IsCoprime q p) (a : G) (k : ℕ) :
    ‖error u v X s q a‖ ≤ major X s q k := by
  induction s using Finset.induction_on generalizing q a k with
  | empty =>
    refine le_trans ?_ (at_empty hx q k)
    have he : error u v X ∅ q a =
        (↑(((coset X q a).card : ℝ) - π * X / N q) : ℂ) := by simp [error]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact coset_edge hx hq a
  | @insert p s hp ih =>
    cases k with
    | zero => exact (start hu hv hx hs hq a).trans (at_zero hx _ _)
    | succ k =>
      have hpr := hs p (mem_insert_self ..)
      have hs' (r) (hr : r ∈ s) := hs r (mem_insert_of_mem hr)
      have hc' (r) (hr : r ∈ s) := hc r (mem_insert_of_mem hr)
      have hc'' (r) (hr : r ∈ s) : IsCoprime (q*p) r :=
        (hc' r hr).mul_left (hpr.2.coprime_iff_not_dvd.mpr
          (primaryPrime_not_dvd_of_ne hpr (hs' r hr) (fun e => hp (e.symm ▸ hr))))
      obtain ⟨b,c,he⟩ := peel u v X s a hp (hc p (mem_insert_self ..))
      have ht := ih hs' (mul_ne_zero hq hpr.2.ne_zero) hc''
      rw [he]
      exact (norm_add_le_of_le (norm_add_le_of_le (ih hs' hq hc' a (k+1))
        (norm_mul_le_of_le hu' (ht b k))) (norm_mul_le_of_le hv' (ht c k))).trans
        (step_major hx hp hpr k)

end Sieve
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

lemma count_primes {X : ℕ} (hy : 2 ≤ y X) : ((P X).card:ℝ) + 1 ≤ y X ^ (7:ℕ) := by
  have hsub : P X ⊆ disk (y X) := by
    intro p hp
    rw [mem_disk,N_nat]
    exact (Nat.cast_le.mpr (mem_gPrimaryPrimes.mp hp).2).trans (Nat.floor_le (by linarith))
  have hb := (Nat.cast_le.mpr (card_le_card hsub)).trans
    (disk_le (show 1 ≤ y X by linarith))
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy 6)
    (show 0 ≤ y X by linarith)
  linarith

lemma steps {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X) :
    ((P X).card + 1 : ℝ)^⌈V X⌉₊ ≤ (X:ℝ)^(1/4:ℝ) := by
  have hv' : 0 < V X := by linarith
  have hx' : 0 ≤ (X:ℝ) := by positivity
  refine (pow_le_pow_left₀ (by positivity) (count_primes hy) _).trans ?_
  unfold y
  rw [← Real.rpow_mul_natCast hx', ← Real.rpow_mul_natCast hx']
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h := Nat.ceil_lt_add_one hv'.le
  push_cast
  field_simp
  linarith

lemma edge_decay {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X) :
    edge X * ((P X).card + 1 : ℝ)^⌈V X⌉₊ * V X ≤ 172 * X := by
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have hx0 : 0 < (X:ℝ) := by linarith
  have he : edge X ≤ 43 * (X:ℝ)^(1/2:ℝ) := by
    rw [edge,Real.sqrt_eq_rpow]
    linarith [Real.one_le_rpow hx' (show (0:ℝ) ≤ 1/2 by norm_num)]
  have hv' : V X ≤ 4 * (X:ℝ)^(1/4:ℝ) := by
    unfold V
    linarith [log_le_sub_one_of_pos (log_pos (by linarith : 1 < (X:ℝ))),
      log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1/4)]
  calc
    _ ≤ (43 * (X:ℝ)^(1/2:ℝ)) * (X:ℝ)^(1/4:ℝ) * (4 * (X:ℝ)^(1/4:ℝ)) := by
      have hs := steps hx hv hy
      have : 0 ≤ V X := by linarith
      gcongr
    _ = 172 * X := by
      have h : (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/4:ℝ) * (X:ℝ)^(1/4:ℝ) = X := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      linarith

lemma decay {v l : ℝ} (hv : 1 ≤ v) (hl : l ≤ 2 * v) :
    exp (l/25) * v ≤ 2 * 2^⌈v⌉₊ := by
  have h : v ≤ 2 * exp (v/2) := by linarith [add_one_le_exp (v/2)]
  calc
    _ ≤ exp (l/25) * (2 * exp (v/2)) := by gcongr
    _ = 2 * exp (l/25 + v/2) := by rw [exp_add]; ring
    _ ≤ 2 * exp ((⌈v⌉₊:ℝ) * log 2) := by
      have hb := mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : 0 ≤ (⌈v⌉₊:ℝ))
      gcongr
      linarith [Nat.le_ceil v]
    _ = _ := by rw [exp_nat_mul, exp_log (by norm_num)]

lemma major_decay {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X) :
    major X (P X) 1 ⌈V X⌉₊ * V X ≤ 188 * X := by
  have h : 2 * (π * X) * exp ((∑ p ∈ P X, 1 / N p)/25) / 2^⌈V X⌉₊ * V X ≤
      4 * (π * X) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (decay hv hm) (by positivity : 0 ≤ π * X)]
  rw [major,add_mul,N_one,div_one]
  linarith only [h,edge_decay hx hv hy,
    mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : (0:ℝ) ≤ X)]

end Sieve
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

namespace Sieve

lemma major_ge {X : ℕ} (s : Finset G) (k : ℕ) :
    edge X ≤ major X s 1 k := by
  have hn : 0 ≤ edge X := by unfold edge; positivity
  rw [major, N_one]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact le_mul_of_one_le_right hn (one_le_pow₀ (by simp))

set_option maxHeartbeats 600000 in
theorem compare_disk {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {s t : ℝ} (hs : |s| ≤ 1/200) (ht : |t| ≤ 1/200) :
    ‖(∑ w ∈ As05.S X,
      phase (t * small X (As05.Z w+1) + s * small X (As05.Z w))) -
      ((As05.S X).card:ℂ) * ∏ p ∈ P X, localMean (phase t - 1) (phase s - 1) p‖
      * V X ≤ 564 * X := by
  let u := phase t - 1
  let v := phase s - 1
  have hu : ‖1 + u‖ ≤ 1 := by simp [u, norm_phase]
  have hw : ‖1 + v‖ ≤ 1 := by simp [v, norm_phase]
  have hpr (p) (hp : p ∈ P X) := (mem_gPrimaryPrimes.mp hp).1
  have he := estimate hu hw (shift_phase t ht) (shift_phase s hs) (Nat.cast_nonneg X)
    hpr one_ne_zero (fun _ _ => isCoprime_one_left) 0 ⌈V X⌉₊
  rw [error, show coset X 1 0 = disk X by simp [coset],N_one,div_one] at he
  dsimp [u,v] at he
  simp_rw [phase_prod] at he
  have hc : ‖∏ p ∈ P X, localMean u v p‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => mean_le hu hw (hpr p hp)
  have h := transfer hx (fun z => phase (t * small X (z+1) + s * small X z))
    _ (fun _ => (norm_phase _).le) hc he
  have hedge : 4 ≤ edge X := by unfold edge; linarith [sqrt_nonneg (X:ℝ)]
  have hm' := major_ge (X:=X) (P X) ⌈V X⌉₊
  refine (mul_le_mul_of_nonneg_right (h.trans (show _ ≤ 3 * major X (P X) 1 ⌈V X⌉₊ by
    linarith only [hedge,hm'])) (by linarith : 0 ≤ V X)).trans ?_
  linarith only [major_decay hx hv hy hm]

set_option maxHeartbeats 500000 in
theorem compare {X : ℕ} (hx' : 10000 ≤ X) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {t : ℝ} (ht : |t| ≤ 1/200) :
    ‖trunc X t - model X t‖ ≤ 564 / V X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have h := compare_disk hx hv hy hm (s := -t) (by rwa [abs_neg]) ht
  have hb := As05.S_lower hx'
  have hc : 0 < ((As05.S X).card:ℝ) := by linarith
  have hc' : ((As05.S X).card:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [trunc, div_sub' hc', norm_div, Complex.norm_natCast, le_div_iff₀ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ hc]
  have e (a b : ℝ) : t * (a - b) = t * a + -t * b := by ring
  simp_rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 564))

end Sieve
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

def p_local (t : ℝ) (p : G) := 1 + 2 * (cos t - 1) / N p

theorem p_model (X : ℕ) (t : ℝ) :
    model X t = ((∏ p ∈ P X, p_local t p : ℝ):ℂ) := by
  rw [model,Complex.ofReal_prod]
  refine prod_congr rfl fun p _ => ?_
  unfold p_local phase
  push_cast
  rw [Complex.cos,mul_comm Complex.I (t:ℂ),mul_comm Complex.I (-(t:ℂ))]
  ring

theorem p_local_norm (t : ℝ) {p : G} (hp : 2 ≤ N p) :
    |p_local t p| ≤ 1 := by
  have hp' : 0 < N p := by linarith
  rw [p_local,abs_le]
  constructor
  · have hh : -2 ≤ 2*(cos t-1) / N p := by
      rw [le_div_iff₀ hp']
      linarith [neg_one_le_cos t]
    linarith
  have hh : 2*(cos t-1) / N p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [cos_le_one t]) hp'.le
  linarith

theorem p_local_error {t : ℝ} (ht : |t| ≤ 1) {p : G} (hp : 2 ≤ N p) :
    |p_local t p - exp (-t^2 * (1/N p))| ≤ 2*t^4 * (1/N p) := by
  have hp' : 0 < N p := by linarith
  let u := t^2 / N p
  have hu : 0 ≤ u := by unfold u; positivity
  have ht2 : t^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hu' : u ≤ 1 := (div_le_iff₀ hp').mpr (by linarith)
  have ha : |p_local t p - (1-u)| ≤ t^4 / N p := by
    rw [show p_local t p - (1-u) = 2*(cos t-(1-t^2/2))/N p by
      unfold p_local u
      ring,abs_div,abs_mul,abs_of_pos hp',abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ hp'.le
    have h := Real.cos_bound ht
    rw [show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ t^4)]] at h
    linarith [show 0 ≤ t^4 by positivity]
  have hb : |(1-u) - exp (-u)| ≤ t^4 / N p := by
    have he : ‖-u‖ ≤ 1 := by rw [norm_neg,Real.norm_of_nonneg hu]; exact hu'
    have hh := Real.norm_exp_sub_one_sub_id_le he
    rw [Real.norm_eq_abs,norm_neg,Real.norm_of_nonneg hu] at hh
    rw [abs_sub_comm,show exp (-u) - (1-u) = exp (-u) - 1 - -u by ring]
    refine hh.trans ?_
    unfold u
    rw [div_pow,← pow_mul,show (2:ℕ)*2=4 by rfl]
    exact div_le_div_of_nonneg_left (by positivity) hp' (by nlinarith)
  rw [show -t^2 * (1/N p) = -u by unfold u; ring]
  refine (abs_sub_le _ (1-u) _).trans ?_
  exact (add_le_add ha hb).trans_eq (by ring)

theorem p_approx_sum {t : ℝ} (ht : |t| ≤ 1) (A : Finset G)
    (hA : ∀ p ∈ A, 2 ≤ N p) :
    |(∏ p ∈ A, p_local t p) - exp (-t^2 * ∑ p ∈ A, 1/N p)| ≤
      2*t^4 * ∑ p ∈ A, 1/N p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have hA' (q : G) (hq : q ∈ A) := hA q (mem_insert_of_mem hq)
    have hsum : 0 ≤ ∑ q ∈ A, 1/N q := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
    have he : exp (-t^2 * ∑ q ∈ A, 1/N q) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hsum)
    rw [prod_insert hp,sum_insert hp,mul_add,exp_add,mul_add,add_comm (2*t^4*(1/N p))]
    refine (abs_sub_le _ (p_local t p * exp (-t^2 * ∑ q ∈ A, 1/N q)) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (p_local_norm t hp')).trans
      (ih hA')) ((mul_le_of_le_one_right (abs_nonneg _) he).trans (p_local_error ht hp'))

theorem p_exp_gap {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have haux (a b : ℝ) (ha : a ≤ 0) : exp a - exp b ≤ |a-b| := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at h
    have ha' := Real.exp_le_one_iff.mpr ha
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (exp_pos a).le
    have h₂ := mul_le_of_le_one_right (abs_nonneg (a-b)) ha'
    linarith
  exact abs_sub_le_iff.mpr ⟨haux _ _ hx,(haux _ _ hy).trans_eq (abs_sub_comm _ _)⟩

theorem p_transfer {X : ℕ} {C : ℝ}
    (hm : |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X))
    (hm' : (∑ p ∈ P X, 1/N p) ≤ 2 * V X)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖model X t - (exp (-(V X)*t^2):ℂ)‖ ≤
       4*t^4 * V X + t^2 * (C * log (V X)) := by
  let a := ∑ p ∈ P X, 1/N p
  have ha : 0 ≤ a := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
  have hv : 0 ≤ V X := by unfold a at ha; linarith
  have hA (p : G) (hp : p ∈ P X) : 2 ≤ N p := by
    rw [N_nat]
    exact_mod_cast gnorm_prime_ge_two (mem_gPrimaryPrimes.mp hp).1.2
  rw [p_model,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (exp (-t^2*a)) _).trans (add_le_add ?_ ?_)
  · refine (p_approx_sum ht (P X) hA).trans ?_
    exact (mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2*t^4 by positivity)).trans_eq (by ring)
  · refine (p_exp_gap (by nlinarith [mul_nonneg (sq_nonneg t) ha])
      (by nlinarith [mul_nonneg hv (sq_nonneg t)])).trans ?_
    rw [show -t^2*a - -(V X)*t^2 = -t^2*(a-V X) by ring,abs_mul,abs_neg,
      abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg t)

theorem p_radius {v C t : ℝ} (hv : 1 ≤ v) (hc : 0 < C)
    (ht : |t| ≤ v^(-3/8:ℝ)) :
    4*t^4*v + t^2*(C*log v) ≤ (4+2*C)*v^(-1/4:ℝ) := by
  have hv' : 0 < v := by linarith
  have hl : log v ≤ 2*v^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    linarith [log_le_self (sqrt_nonneg v),log_sqrt hv'.le]
  have h2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h4 := pow_le_pow_left₀ (abs_nonneg t) ht 4
  rw [sq_abs,← Real.rpow_mul_natCast hv'.le] at h2
  rw [show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ t^4)],
    ← Real.rpow_mul_natCast hv'.le] at h4
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_right h4 hv'.le).trans ?_
    rw [← Real.rpow_add_one hv'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  · refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left hl hc.le)
      (mul_nonneg hc.le (log_nonneg hv)) (by positivity)).trans_eq ?_
    rw [show (-1/4:ℝ) = -3/8*(↑(2:ℕ):ℝ) + 1/2 by norm_num,Real.rpow_add hv']
    ring

theorem approx : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    |t| ≤ (V X)^(-3/8:ℝ) → ‖model X t - (exp (-(V X)*t^2):ℂ)‖ ≤ C*(V X)^(-1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := mertens
  refine ⟨4+2*C,by positivity,?_⟩
  filter_upwards [h,p_v_lim.eventually (eventually_ge_atTop 1)] with X hm hv
  intro t ht
  have ht' := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num))
  exact (p_transfer hm.1 hm.2 ht').trans (p_radius hv hC ht)

end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

lemma tiny_angle {v t A : ℝ} (hv : 1 ≤ v) (ha : 0 < A) (ht : |t| ≤ v^(-3/8:ℝ)) :
    A * |t| * log v + 564/v ≤ (8*A+564)*v^(-1/4:ℝ) := by
  have hv' : 0 < v := by linarith
  have hl : log v ≤ 8 * v^(1/8:ℝ) := by
    linarith [Real.log_le_rpow_div hv'.le (by norm_num : (0:ℝ)<1/8)]
  rw [add_mul]
  apply add_le_add
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left ht ha.le) hl (log_nonneg hv)
      (by positivity)).trans_eq ?_
    rw [show (-1/4:ℝ) = -3/8 + 1/8 by norm_num,Real.rpow_add hv']
    ring
  · rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
      (by norm_num)

theorem central :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖total X t - (Real.exp (-(V X)*t^2):ℂ)‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,he⟩ := tail
  obtain ⟨B,hb,hf⟩ := approx
  obtain ⟨_,_,hm⟩ := mertens
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).comp p_v_lim
  refine ⟨8*A+564+B,by positivity,?_⟩
  filter_upwards [he,hf,hm,p_y_event,eventually_ge_atTop 10000,
    p_v_lim.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X h₁ h₂ h₃ hy hx hv hu
  intro t ht
  have hr' : V X ^ (-3/8:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have h := Sieve.compare hx hv hy.2.2.1 h₃.2 (ht.trans hr')
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (model X t) _).trans
    (add_le_add ?_ (h₂ t ht))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (trunc X t) _).trans
    ((add_le_add (h₁ t) h).trans (tiny_angle hv ha ht))

end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

set_option maxHeartbeats 500000 in
lemma compare {X : ℕ} (hx' : 10000 ≤ X) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {s t : ℝ} (hs : |s| ≤ 1/200) (ht : |t| ≤ 1/200) :
    ‖cut X s t - law X s t‖ ≤ 564 / V X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have h := Sieve.compare_disk hx hv hy hm hs ht
  have hb := As05.S_lower hx'
  have hc : 0 < ((As05.S X).card:ℝ) := by linarith
  have hc' : ((As05.S X).card:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [cut, div_sub' hc', norm_div, Complex.norm_natCast, le_div_iff₀ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ hc]
  have e (a b : ℝ) : s * a + t * b = t * b + s * a := add_comm _ _
  simp_rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 564))

theorem reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - law X s t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,he⟩ := dropped
  obtain ⟨_,_,hm⟩ := mertens
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)).comp p_v_lim
  refine ⟨8*A+564,by positivity,?_⟩
  filter_upwards [he,hm,p_y_event,eventually_ge_atTop 10000,
    p_v_lim.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X h₁ h₃ hy hx hv hu
  intro s t hs ht
  have hr' : V X ^ (-7/16:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have h := compare hx hv hy.2.2.1 h₃.2 (hs.trans hr') (ht.trans hr')
  have hmax : abs (max |s| |t|) ≤ V X ^ (-3/8:ℝ) := by
    rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)]
    exact (max_le hs ht).trans (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
  have hb := tiny_angle hv ha hmax
  rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (cut X s t) _).trans
    ((add_le_add (h₁ s t) h).trans hb)

end Aj05
end
end
