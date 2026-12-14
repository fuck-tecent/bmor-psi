import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Progressions

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open Maynard2019PrimesMissingDecimalDigit

lemma distance_one {x : ℝ} (hx : |x| ≤ 1/2) : 4 * |x| ≤ ‖e x - 1‖ := by
  rw [← phase_eq,phase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*x/2 = Real.pi*x by ring,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := sine_lower _ (abs_nonneg x) hx
  rcases le_total 0 x with hp | hp
  · rw [abs_of_nonneg hp] at h ⊢
    linarith [le_abs_self (Real.sin (Real.pi*x))]
  · rw [abs_of_nonpos hp] at h ⊢
    rw [mul_neg Real.pi,Real.sin_neg] at h
    linarith [neg_le_abs (Real.sin (Real.pi*x))]

lemma twist_product {L N : ℕ} (h : L ≤ N) (x : ℝ) :
    (∑ n ∈ Icc L N, e (x*n)) * (e x - 1) = e (x*(↑(N+1:ℕ):ℝ)) - e (x*L) := by
  rw [sum_mul, show Icc L N = Ico L (N+1) by ext; simp,
    ← sum_Ico_sub (fun i : ℕ => e (x*i)) (by omega : L ≤ N+1)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sub,mul_one,← e_add,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

def slope (X b : ℕ) (h : ℤ) := -((h:ℝ)*b/X)

lemma slope_abs (X b : ℕ) (h : ℤ) : |slope X b h| = (h.natAbs:ℝ) * b / X := by
  rw [slope,abs_neg,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b),
    abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X),← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]

lemma shift_slope (X b : ℕ) (h : ℤ) (n : ℕ) :
    shiftWave X b h n = e (slope X b h * n) := by
  unfold shiftWave slow slope
  rw [Nat.cast_mul]
  congr 1
  ring

lemma shift_bounds {X b L : ℕ} {h : ℤ} (hx : 0 < X) (hb : 0 < b)
    (hl : b*L ≤ X) (hh : h ≠ 0) (hh' : 2 * h.natAbs ≤ L) :
    0 < |slope X b h| ∧ |slope X b h| ≤ 1/2 := by
  have hp := Int.natAbs_pos.mpr hh
  rw [slope_abs]
  refine ⟨by positivity,?_⟩
  have ht : 2*h.natAbs*b ≤ X := by rw [mul_comm]; exact (Nat.mul_le_mul_left b hh').trans hl
  rw [div_le_iff₀ (by positivity)]
  have ht' : (2:ℝ)*h.natAbs*b ≤ X := by exact_mod_cast ht
  linarith

lemma shift_sum_upper {X b L M : ℕ} {h : ℤ} (hx : 0 < X) (hb : 0 < b)
    (hl : b*L ≤ X) (hh : h ≠ 0) (hh' : 2 * h.natAbs ≤ L) (hM : L ≤ M) :
    ‖∑ n ∈ Icc L M, shiftWave X b h n‖ ≤ (X:ℝ) / b / h.natAbs := by
  obtain ⟨h0,hs⟩ := shift_bounds hx hb hl hh hh'
  let x := slope X b h
  simp only [shift_slope]
  have ht : ‖∑ n ∈ Icc L M, e (x*n)‖ * (4*|x|) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (distance_one hs) (norm_nonneg _)).trans
    rw [← norm_mul,twist_product hM]
    exact (norm_sub_le _ _).trans (by simp [norm_e];norm_num)
  have hh1 := Int.natAbs_pos.mpr hh
  unfold x at ht
  rw [slope_abs] at ht
  field_simp at ht ⊢
  linarith

lemma shift_sum_full {X b L N : ℕ} {h : ℤ} (hx : 0 < X) (hb : 0 < b)
    (hl : 1 ≤ L) (hn : L ≤ N) (hlo : b*N < X) (hhi : X ≤ b*(N+1))
    (hh : h ≠ 0) (hh' : 2 * h.natAbs ≤ L) :
    ‖∑ n ∈ Icc L N, shiftWave X b h n‖ ≤ 2 * (L:ℝ) := by
  obtain ⟨hp,hs⟩ := shift_bounds hx hb ((Nat.mul_le_mul_left b hn).trans hlo.le) hh hh'
  let x := slope X b h
  have hx0 : (0:ℝ) < X := by positivity
  have hb0 : (0:ℝ) < b := by positivity
  have h1 : |x*(↑(N+1:ℕ):ℝ)+h - x*L| ≤ |x| * L := by
    have he : x*(↑(N+1:ℕ):ℝ)+h - x*L = x * ((b*(N+1:ℝ)-X-b*L)/b) := by
      unfold x slope
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    rw [he,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h0 : (X:ℝ) ≤ b*(N+1:ℝ) := by exact_mod_cast hhi
    have h2 : (b:ℝ)*N < X := by exact_mod_cast hlo
    rw [abs_le,le_div_iff₀ hb0,div_le_iff₀ hb0]
    constructor <;> nlinarith [show (b:ℝ) ≤ b*L by exact_mod_cast (Nat.le_mul_of_pos_right b hl)]
  simp only [shift_slope]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*|x|)
  apply (mul_le_mul_of_nonneg_left (distance_one hs) (norm_nonneg _)).trans
  rw [← norm_mul,twist_product hn,← e_add_int _ h]
  exact (phase_lip _ _).trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by
    unfold x;ring))

def invWeight (t n : ℕ) : ℝ := (Real.log ((t:ℝ)*n))⁻¹

lemma invWeight_mem {L t n : ℕ} {K : ℝ} (hk : 0 < K) (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hlog : K ≤ Real.log L) (hn : L ≤ n) :
    0 < invWeight t n ∧ invWeight t n ≤ 1/K := by
  have h : (L:ℝ) ≤ t*n := by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left n ht)
  have he := hlog.trans (Real.log_le_log (by positivity) h)
  rw [invWeight,← one_div]
  exact ⟨one_div_pos.mpr (hk.trans_le he),one_div_le_one_div_of_le hk he⟩

lemma invWeight_diff {L t n : ℕ} {K : ℝ} (hk : 0 < K) (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hlog : K ≤ Real.log L) (hn : L ≤ n) :
    0 ≤ invWeight t n - invWeight t (n+1) ∧
      (invWeight t n - invWeight t (n+1)) * n ≤ 1/K^2 := by
  have hp : 0 < n := by omega
  have h1 : (L:ℝ) ≤ t*n := by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left n ht)
  have h2 : (t:ℝ)*n ≤ t*(↑(n+1:ℕ):ℝ) := by gcongr; omega
  set a : ℝ := Real.log ((t:ℝ)*n)
  set b : ℝ := Real.log ((t:ℝ)*↑(n+1:ℕ))
  have ha : K ≤ a := hlog.trans (Real.log_le_log (by positivity) h1)
  have hab : a ≤ b := Real.log_le_log (by positivity) h2
  have ha0 := hk.trans_le ha
  have hb0 := ha0.trans_le hab
  change 0 ≤ a⁻¹-b⁻¹ ∧ (a⁻¹-b⁻¹)*(n:ℝ) ≤ _
  refine ⟨sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le ha0 hab),?_⟩
  have h3 : (b-a)*(n:ℝ) ≤ 1 := by
    have he := Real.log_le_sub_one_of_pos (show 0 < ((t:ℝ)*↑(n+1:ℕ))/(t*n) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at he
    apply (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  have h4 : K^2 ≤ a*b := by rw [sq];exact mul_le_mul ha (ha.trans hab) hk.le ha0.le
  rw [show a⁻¹ - b⁻¹ = (b-a)/(a*b) by field_simp, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right h3 (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity) h4)

lemma weighted_parts {t L N : ℕ} {K : ℝ} (hk : 0 < K) (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hlog : K ≤ Real.log L) (hn : L ≤ N) (g : ℕ → ℂ) :
    ‖∑ n ∈ Icc L N, (invWeight t n:ℂ) * g n‖ ≤
      invWeight t N * ‖∑ n ∈ Icc L N, g n‖ +
      ∑ i ∈ Ico L N, (invWeight t i - invWeight t (i+1)) * ‖∑ n ∈ Icc L i, g n‖ := by
  refine (parts_norm hn _ _).trans_eq ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (invWeight_mem hk ht hl hlog hn).1]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (invWeight_diff hk ht hl hlog (mem_Ico.mp hi).1).1]

lemma weighted_uniform {t L N : ℕ} {K E : ℝ} (hk : 0 < K) (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hlog : K ≤ Real.log L) (hn : L ≤ N) (g : ℕ → ℂ) (he : 0 ≤ E)
    (hg : ∀ i ∈ Icc L N, ‖∑ n ∈ Icc L i, g n‖ ≤ E) :
    ‖∑ n ∈ Icc L N, (invWeight t n:ℂ) * g n‖ ≤ E / K := by
  refine (weighted_parts hk ht hl hlog hn g).trans ?_
  calc
    _ ≤ invWeight t N * E + ∑ i ∈ Ico L N, (invWeight t i - invWeight t (i+1)) * E := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hg _ (mem_Icc.mpr ⟨hn,le_rfl⟩))
          (invWeight_mem hk ht hl hlog hn).1.le
      · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i (Ico_subset_Icc_self hi))
          (invWeight_diff hk ht hl hlog (mem_Ico.mp hi).1).1
    _ = invWeight t L * E := by
      have heq := sum_Ico_sub (invWeight t) hn
      rw [sum_sub_distrib] at heq
      rw [← sum_mul,sum_sub_distrib,← neg_sub,heq]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (invWeight_mem hk ht hl hlog le_rfl).2 he).trans_eq (by ring)

lemma shifted_small {X b L t N : ℕ} {h : ℤ} {K : ℝ} (hk : 0 < K)
    (ht : 1 ≤ t) (hl : 1 ≤ L) (hlog : K ≤ Real.log L)
    (hx : 0 < X) (hb : 0 < b) (hn : L ≤ N) (hlo : b*N < X) (hhi : X ≤ b*(N+1))
    (hh : h ≠ 0) (hh' : 2 * h.natAbs ≤ L) :
    ‖∑ n ∈ Icc L N, (invWeight t n:ℂ) * shiftWave X b h n‖ ≤
      2 * (L:ℝ) / K + N / K^2 := by
  apply (weighted_parts hk ht hl hlog hn _).trans
  apply add_le_add
  · exact (mul_le_mul (invWeight_mem hk ht hl hlog hn).2
      (shift_sum_full hx hb hl hn hlo hhi hh hh') (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (sum_le_card_nsmul _ _ (1/K^2) ?_).trans ?_
  · intro i hi
    have hli := (mem_Ico.mp hi).1
    have h1 : ‖∑ n ∈ Icc L i, shiftWave X b h n‖ ≤ i := by
      refine (norm_sum_le _ _).trans ?_
      simp only [shift_unit, sum_const, nsmul_eq_mul,mul_one,Nat.card_Icc]
      exact_mod_cast (show i+1-L ≤ i by omega)
    have hh1 := invWeight_diff hk ht hl hlog hli
    exact (mul_le_mul_of_nonneg_left h1 hh1.1).trans hh1.2
  · rw [nsmul_eq_mul,Nat.card_Ico,mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le N L)) (sq_nonneg _)

def primeBlock (X b t L N : ℕ) (h : ℤ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc L N, (invWeight t n:ℂ) * (shiftWave X b h n * ((roughΛ L n:ℂ) * f n))

lemma primeBlock_error {C K : ℝ} (hc : APControl C) (hk : 0 < K) {X b d L t N B : ℕ} {h : ℤ}
    (ht : 1 ≤ t) (hlog : K ≤ Real.log L) (hx : 0 < X) (hd : 0 < d) (hdl : d < L)
    (hL : 3 ≤ L) (hN : L ≤ N) (hb : b*N ≤ X)
    (hh : h.natAbs ≤ B) {f : ℕ → ℂ} (hf : ∀ n, f n = f (n % d))
    (hnorm : ∀ n ∈ unitSet d, ‖f n‖ ≤ 1) :
    ‖primeBlock X b t L N h f‖ ≤ waveErr C d B N/K +
      ‖∑ n ∈ Icc L N, (invWeight t n:ℂ) * shiftWave X b h n‖ * ‖avgUnit d f‖ := by
  let g (n : ℕ) := shiftWave X b h n * ((roughΛ L n:ℂ) * f n - avgUnit d f)
  have heq : primeBlock X b t L N h f =
      (∑ n ∈ Icc L N, (invWeight t n:ℂ) * g n) +
      (∑ n ∈ Icc L N, (invWeight t n:ℂ) * shiftWave X b h n) * avgUnit d f := by
    rw [primeBlock,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold g
    ring
  rw [heq,← norm_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (weighted_uniform hk ht (by omega) hlog hN g (waveErr_pos hc.1 _ _ _ (by omega))
      (wave_control hc hx hd hdl hL hN hb hh hf hnorm)) le_rfl)

open ArithmeticFunction

def roughList (N L : ℕ) := (Icc 1 N).filter (fun n => isRough L n)

lemma mem_roughList {n L N : ℕ} : n ∈ roughList N L ↔ 1 ≤ n ∧ n ≤ N ∧ isRough L n := by
  simp only [roughList,mem_filter,mem_Icc,and_assoc]

lemma rough_product {a b L : ℕ} : isRough L (a*b) ↔ isRough L a ∧ isRough L b := by
  refine ⟨fun h => ⟨fun p hp hv => h p hp (dvd_mul_of_dvd_left hv _),
    fun p hp hv => h p hp (dvd_mul_of_dvd_right hv _)⟩,?_⟩
  rintro ⟨ha,hb⟩ p hp hv
  exact (hp.dvd_mul.mp hv).elim (ha p hp) (hb p hp)

lemma log_rough {L n : ℕ} (_hL : 2 ≤ L) (hn : 2 ≤ n) (hr : isRough L n) :
    (∑ s ∈ n.divisors.filter (fun s => L ≤ s), roughΛ L s) = Real.log n := by
  rw [← vonMangoldt_sum]
  have he : ∀ s ∈ n.divisors, isRough L s := fun s hs p hp hv =>
    hr p hp (hv.trans (Nat.mem_divisors.mp hs).1)
  rw [sum_filter]
  refine sum_congr rfl fun s hs => ?_
  rw [roughΛ,ite_eq_left (he s hs)]
  by_cases h1 : s = 1
  · simp [h1]
  · obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd h1
    have hs0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs).1 (by omega)
    rw [ite_eq_left (((he s hs) p hp hps).trans (Nat.le_of_dvd hs0 hps))]

lemma sift_as_list {X b : ℕ} (hx : 0 < X) (hb : 0 < b) (L : ℕ) :
    siftSet X b L = roughList ((X-1)/b) L := by
  ext n
  rw [mem_siftSet,mem_roughList,Nat.le_div_iff_mul_le hb,mul_comm n b]
  have hh : n ≤ b*n := Nat.le_mul_of_pos_left _ hb
  constructor
  · rintro ⟨h1,_,h2,h3⟩;exact ⟨h1,by omega,h3⟩
  · rintro ⟨h1,h2,h3⟩;exact ⟨h1,by omega,by omega,h3⟩

lemma rough_sum_identity {N L : ℕ} (hL : 2 ≤ L) (g : ℕ → ℂ) :
    (∑ n ∈ (roughList N L).erase 1, g n) =
      ∑ t ∈ roughList (N/L) L, ∑ s ∈ Icc L (N/t),
        (invWeight t s:ℂ) * (g (t*s) * (roughΛ L s:ℂ)) := by
  let A := (roughList N L).erase 1
  let D (n : ℕ) := n.divisors.filter (fun s => L ≤ s)
  let T := roughList (N/L) L
  let S (t : ℕ) := (Icc L (N/t)).filter (fun s => isRough L s)
  let w (t s : ℕ) := (invWeight t s:ℂ) * (g (t*s)*(roughΛ L s:ℂ))
  have hh (n : ℕ) (hn : n ∈ A) : g n = ∑ s ∈ D n, w (n/s) s := by
    obtain ⟨hne,hn'⟩ := mem_erase.mp hn
    obtain ⟨h1,_,hr⟩ := mem_roughList.mp hn'
    have h2 : 2 ≤ n := by omega
    have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast h2)
    calc
      _ = ((Real.log n)⁻¹:ℂ) * (g n * (∑ s ∈ D n, roughΛ L s:ℝ)) := by
        rw [show (∑ s ∈ D n, roughΛ L s) = Real.log n from log_rough hL h2 hr]
        have h₀ : (↑(Real.log n):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp
      _ = _ := by
        rw [Complex.ofReal_sum,mul_sum,mul_sum]
        refine sum_congr rfl fun s hs => ?_
        have hdiv := (Nat.mem_divisors.mp (mem_filter.mp hs).1).1
        unfold w invWeight
        rw [Nat.div_mul_cancel hdiv,← Nat.cast_mul, Nat.div_mul_cancel hdiv,Complex.ofReal_inv]
  have he (t : ℕ) :
      ∑ s ∈ S t, w t s = ∑ s ∈ Icc L (N/t), w t s := by
    refine sum_subset (filter_subset _ _) ?_
    intro s hs hs'
    have hr : ¬ isRough L s := fun h => hs' (mem_filter.mpr ⟨hs,h⟩)
    simp [w,roughΛ,hr]
  calc
    _ = ∑ p ∈ A.sigma D, w (p.1/p.2) p.2 := by rw [sum_sigma]; exact sum_congr rfl hh
    _ = ∑ p ∈ T.sigma S, w p.1 p.2 := by
      symm
      refine sum_bij (fun p _ => ⟨p.1*p.2,p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨t,s⟩ h
        obtain ⟨ht,hs⟩ := mem_sigma.mp h
        obtain ⟨ht1,_,hrt⟩ := mem_roughList.mp ht
        obtain ⟨hs',hrs⟩ := mem_filter.mp hs
        obtain ⟨hls,hst⟩ := mem_Icc.mp hs'
        dsimp at hls ht1 hst
        have hn : 2 ≤ t*s := (show 2 ≤ s by omega).trans (Nat.le_mul_of_pos_left s ht1)
        have htN : t*s ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ht1).mp hst
        exact mem_sigma.mpr ⟨mem_erase.mpr ⟨by dsimp;omega,mem_roughList.mpr
          ⟨by dsimp;omega,htN,rough_product.mpr ⟨hrt,hrs⟩⟩⟩,
          mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left s t,by dsimp;omega⟩,hls⟩⟩
      · rintro ⟨t,s⟩ h ⟨t',s'⟩ h' he'
        have hls : L ≤ s := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp h).2).1).1
        have hh1 : s = s' := by simpa using congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he'
        subst s'
        have ht : t*s = t'*s := congrArg Sigma.fst he'
        rw [Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) ht]
      · rintro ⟨n,s⟩ h
        obtain ⟨hn,hs⟩ := mem_sigma.mp h
        obtain ⟨hn1,hnN,hr⟩ := mem_roughList.mp (mem_erase.mp hn).2
        obtain ⟨hs',hls⟩ := mem_filter.mp hs
        dsimp at hls hs' hn1 hnN hr
        have hd := (Nat.mem_divisors.mp hs').1
        have hv := Nat.div_mul_cancel hd
        have ht1 : 1 ≤ n/s := Nat.div_pos (Nat.le_of_dvd hn1 hd) (by omega)
        have htN : n/s*L ≤ N := (Nat.mul_le_mul_left _ hls).trans (hv.le.trans hnN)
        rw [← hv,rough_product] at hr
        refine ⟨⟨n/s,s⟩,mem_sigma.mpr ⟨mem_roughList.mpr ⟨ht1,
          (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr htN,hr.1⟩,mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hls,(Nat.le_div_iff_mul_le ht1).mpr ?_⟩,hr.2⟩⟩,?_⟩
        · rw [mul_comm,hv];exact hnN
        · dsimp;rw [hv]
      · rintro ⟨t,s⟩ h
        have hls : L ≤ s := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp h).2).1).1
        dsimp
        rw [Nat.mul_div_cancel _ (by omega : 0 < s)]
    _ = _ := by rw [sum_sigma]; exact sum_congr rfl fun t _ => he t

def siftTwist (X b L : ℕ) (h : ℤ) (f : ℕ → ℂ) :=
  ∑ n ∈ (siftSet X b L).erase 1, shiftWave X b h n * f (b*n)

lemma siftTwist_eq {X b L : ℕ} (hx : 0 < X) (hb : 0 < b) (hl : 2 ≤ L)
    (h : ℤ) (f : ℕ → ℂ) :
    siftTwist X b L h f =
      ∑ t ∈ roughList (((X-1)/b)/L) L,
        primeBlock X (b*t) t L (((X-1)/b)/t) h (fun n => f (b*t*n)) := by
  rw [siftTwist,sift_as_list hx hb,rough_sum_identity hl]
  refine sum_congr rfl fun t _ => ?_
  unfold primeBlock
  refine sum_congr rfl fun s _ => ?_
  rw [shiftWave,shiftWave,← mul_assoc b]
  ring

structure Regular (X z B : ℕ) (K D δ : ℝ) : Prop where
  hx : 0 < X
  hz : 3 ≤ z
  hw : 2*B ≤ z
  hk : 1 ≤ K
  hd : 1 ≤ D
  hδ : 0 ≤ δ
  log : K ≤ Real.log z
  ap : ∃ C, APControl C ∧ ∀ d N : ℕ, 0 < d → d ≤ B → z ≤ N → N ≤ X →
    waveErr C d B N ≤ δ * N
  card : ∀ L Y : ℕ, z ≤ L → Y ≤ X →
    ((roughList Y L).card:ℝ) ≤ 1 + D * Y / K
  harm : ∀ L Y : ℕ, z ≤ L → Y ≤ X →
    (∑ t ∈ roughList Y L, (1:ℝ) / t) ≤ D

structure Mode (d B : ℕ) (h : ℤ) (f : ℕ → ℂ) : Prop where
  hd : 0 < d
  hdb : d ≤ B
  hh : h.natAbs ≤ B
  period : ∀ n, f n = f (n % d)
  norm : ∀ n ∈ unitSet d, ‖f n‖ ≤ 1

lemma Mode.mul {d B b : ℕ} {h : ℤ} {f : ℕ → ℂ} (hm : Mode d B h f)
    (hb : b.Coprime d) : Mode d B h (fun n => f (b*n)) := by
  refine ⟨hm.hd,hm.hdb,hm.hh,?_,?_⟩
  · intro n
    rw [hm.period (b*n),hm.period (b*(n % d)),Nat.mul_mod_mod]
  · intro n hn
    rw [hm.period (b*n)]
    exact hm.norm _ (mod_unit hm.hd (hb.mul_left (mem_filter.mp hn).2))

lemma block_properties {X b L t : ℕ} (hx : 0 < X) (hb : 0 < b) (hl : 0 < L)
    (ht : t ∈ roughList (((X-1)/b)/L) L) :
    let N := ((X-1)/b)/t
    1 ≤ t ∧ isRough L t ∧ L ≤ N ∧ b*t*N < X ∧ X ≤ b*t*(N+1) ∧
    (N:ℝ) ≤ (X:ℝ)/b/t ∧ N ≤ X := by
  obtain ⟨ht1,ht',hrt⟩ := mem_roughList.mp ht
  intro N
  have hN : L ≤ N := (Nat.le_div_iff_mul_le ht1).mpr
    (by rw [mul_comm];exact (Nat.le_div_iff_mul_le hl).mp ht')
  have hv : N = (X-1)/(b*t) := Nat.div_div_eq_div_mul _ _ _
  have hb' : 0 < b*t := by positivity
  have h₁ : b*t*N < X := by
    have h0 := Nat.mul_div_le (X-1) (b*t)
    rw [hv]
    omega
  have h₂ : X ≤ b*t*(N+1) := by
    have h0 := Nat.lt_mul_div_succ (X-1) hb'
    rw [hv]
    omega
  refine ⟨ht1,hrt,hN,h₁,h₂,?_,(Nat.le_mul_of_pos_left N hb').trans h₁.le⟩
  rw [div_div,le_div_iff₀ (by positivity)]
  exact_mod_cast (by rw [mul_comm];exact h₁.le : N * (b*t) ≤ X)

section
variable {X b z L t B d : ℕ} {K D δ : ℝ} {h : ℤ} {f : ℕ → ℂ}

theorem block_estimate (r : Regular X z B K D δ) (hm : Mode d B h f)
    (hb : 0 < b) (hbd : b.Coprime d) (hl : z ≤ L)
    (ht : t ∈ roughList (((X-1)/b)/L) L) :
    let N := ((X-1)/b)/t
    let U := (X:ℝ)/b/t
    let Y := ‖primeBlock X (b*t) t L N h (fun n => f (b*t*n))‖
    (avgUnit d f = 0 → Y ≤ δ * U/K) ∧
      (h ≠ 0 → Y ≤ δ * U/K + (2*L/K + U/K^2) ∧
        Y ≤ δ * U/K + U/h.natAbs/K) := by
  intro N U Y
  have hL := r.hz.trans hl
  have hk : 0 < K := by have := r.hk;linarith
  have hB := r.hw.trans hl
  have hd := hm.hd
  have hdb := hm.hdb
  have hdl : d < L := by omega
  have h2 : 2*h.natAbs ≤ L := (Nat.mul_le_mul_left _ hm.hh).trans hB
  obtain ⟨ht1,hrt,hN,hlo,hhi,hnu,hnx⟩ := block_properties r.hx hb (by omega) ht
  have hcop := hbd.mul_left (rough_coprime hd hdl hrt)
  have hmod := hm.mul hcop
  have hlog := r.log.trans (Real.log_le_log (by have := r.hz;positivity) (Nat.cast_le.mpr hl))
  obtain ⟨C,hc,hap⟩ := r.ap
  have hdel : waveErr C d B N/K ≤ δ * U/K :=
    div_le_div_of_nonneg_right ((hap d N hd hdb (hl.trans hN) hnx).trans
      (mul_le_mul_of_nonneg_left hnu r.hδ)) hk.le
  have hs := primeBlock_error hc hk ht1 hlog r.hx hd hdl hL hN hlo.le
    hm.hh hmod.period hmod.norm
  rw [unit_average_mul hd hcop f hm.period] at hs
  constructor
  · intro hzero
    rw [hzero,norm_zero,mul_zero,add_zero] at hs
    exact hs.trans hdel
  intro hh
  have he := hs.trans (add_le_add hdel
    (mul_le_of_le_one_right (norm_nonneg _) (unit_avg_le hd hm.norm)))
  constructor
  · exact he.trans (add_le_add le_rfl ((shifted_small hk ht1 (by omega) hlog r.hx
      (by positivity) hN hlo hhi hh h2).trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right hnu (sq_nonneg _)))))
  · apply he.trans
    apply add_le_add le_rfl
    have hbt : 0 < b*t := by positivity
    have hle := (Nat.mul_le_mul_left (b*t) hN).trans hlo.le
    have huu : U = (X:ℝ)/(↑(b*t:ℕ):ℝ) := by unfold U;rw [div_div,Nat.cast_mul]
    rw [huu]
    exact weighted_uniform hk ht1 (by omega) hlog hN _ (by positivity) (fun i hi =>
      shift_sum_upper r.hx hbt hle hh h2 (mem_Icc.mp hi).1)

lemma aggregate_blocks (r : Regular X z B K D δ) (hb : 0 < b) (hl : z ≤ L)
    (F : ℕ → ℂ) {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (hbound : ∀ t ∈ roughList (((X-1)/b)/L) L, ‖F t‖ ≤ A * ((X:ℝ)/b/t) + E) :
    ‖∑ t ∈ roughList (((X-1)/b)/L) L, F t‖ ≤
      A * ((X:ℝ)/b)*D + (1 + D*((X:ℝ)/b/L)/K)*E := by
  let T := ((X-1)/b)/L
  have hk : 0 < K := by have := r.hk;linarith
  have hd : 0 ≤ D := by have := r.hd;linarith
  have hL := r.hz.trans hl
  have htx : T ≤ X := (Nat.div_le_self _ L).trans ((Nat.div_le_self _ b).trans (by omega))
  have ht : (T:ℝ) ≤ (X:ℝ)/b/L := by
    rw [div_div,le_div_iff₀ (by positivity)]
    have hv : T*(b*L) ≤ X := by
      unfold T
      rw [Nat.div_div_eq_div_mul]
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le X 1)
    exact_mod_cast hv
  have hc : ((roughList T L).card:ℝ) ≤ 1 + D*((X:ℝ)/b/L)/K :=
    (r.card L T hl htx).trans (by gcongr)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hbound).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hc he)
  apply le_trans _ (mul_le_mul_of_nonneg_left (r.harm L T hl htx)
    (show 0 ≤ A*((X:ℝ)/b) by positivity))
  rw [mul_sum]
  exact sum_le_sum fun t _ => le_of_eq (by ring)

theorem siftTwist_bound (r : Regular X z B K D δ) (hm : Mode d B h f)
    (hb : 0 < b) (hbd : b.Coprime d) (hl : z ≤ L) :
    let S := ‖siftTwist X b L h f‖
    let V := (X:ℝ) / b / K
    (avgUnit d f = 0 → S ≤ δ * D * V) ∧
      (h ≠ 0 → S ≤ (δ + 3/K) * D * V + 2*L/K ∧
        S ≤ (δ + 1/h.natAbs) * D * V) := by
  intro S V
  have hk : 0 < K := by have := r.hk;linarith
  have hδ := r.hδ
  have hL := r.hz.trans hl
  unfold S V
  rw [siftTwist_eq r.hx hb (by omega)]
  constructor
  · intro h0
    refine (aggregate_blocks r hb hl _ (A:=δ/K) (E:=0) (by positivity) le_rfl ?_).trans_eq
      (by ring)
    intro t ht
    exact ((block_estimate r hm hb hbd hl ht).1 h0).trans_eq (by ring)
  intro hh
  constructor
  · refine (aggregate_blocks r hb hl _ (A:=(δ + 1/K)/K) (E:=2*L/K) (by positivity)
      (by positivity) ?_).trans_eq ?_
    · intro t ht
      exact ((block_estimate r hm hb hbd hl ht).2 hh).1.trans_eq (by ring)
    · have hL0 : (L:ℝ) ≠ 0 := by positivity
      field_simp
      ring
  · refine (aggregate_blocks r hb hl _ (A:=(δ + 1/h.natAbs)/K) (E:=0) (by positivity)
      le_rfl ?_).trans_eq (by ring)
    intro t ht
    exact ((block_estimate r hm hb hbd hl ht).2 hh).2.trans_eq (by ring)

end

end
end LargeBaseDigits
