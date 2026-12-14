import Mathlib
import Conjectures.Goldbach.GrhProgressionError

noncomputable section
open Finset ArithmeticFunction
namespace PrimeBoxEstimate

def logPrime (n : ℕ) := if n.Prime then Real.log n else 0
def residue (q a n : ℕ) : ℝ := if n % q = a % q then 1 else 0
def theta (q a X : ℕ) := ∑ n ∈ range (X+1), residue q a n * logPrime n
def psi (q a X : ℕ) := ∑ n ∈ (range (X+1)).filter (fun n => n % q=a % q), vonMangoldt n
def height (q X : ℕ) := Real.sqrt X * (1+Real.log (2*(q:ℝ)*X))^2

lemma theta_to_psi (q a X : ℕ) (hX : 1 ≤ X) :
    |psi q a X - theta q a X| ≤ 2*Real.sqrt X*Real.log X := by
  classical
  let U := (range (X+1)).filter fun n => n % q=a % q
  have he : theta q a X = ∑ n ∈ U.filter Nat.Prime, vonMangoldt n := by
    simp only [theta,U,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Prime <;> by_cases hc : n % q=a % q <;> simp [residue,logPrime,h,hc,vonMangoldt_apply_prime]
  rw [he]; change |(∑ n ∈ U, vonMangoldt n)-_| ≤ _
  rw [←sum_filter_add_sum_filter_not U Nat.Prime vonMangoldt, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  apply le_trans _ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hX : 1 ≤ (X:ℝ)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  have h0 : (∑ n ∈ U.filter (fun n => ¬n.Prime), vonMangoldt n) =
      ∑ n ∈ (U.filter (fun n => ¬n.Prime)).erase 0, vonMangoldt n := by
    by_cases hz : 0 ∈ U.filter (fun n => ¬n.Prime)
    · simpa using (sum_erase_add _ vonMangoldt hz).symm
    · rw [erase_eq_of_notMem hz]
  rw [h0]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn0,hn⟩ := mem_erase.mp hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,by have := mem_range.mp (mem_filter.mp hn).1; omega⟩,hp⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

lemma height_mono {q Q n N : ℕ} (hq : 0<q) (hn : 0<n) (hqQ : q ≤ Q) (hnN : n ≤ N) :
    height q n ≤ height Q N := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have harg : (1:ℝ) ≤ 2*(q:ℝ)*n := by nlinarith [mul_le_mul hq1 hn1 zero_le_one (by positivity : 0≤(q:ℝ))]
  unfold height
  gcongr
  · linarith [Real.log_nonneg harg]

lemma theta_main (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ,
    0 < q → a.Coprime q → 2 ≤ X → |theta q a X - (X:ℝ)/q.totient| ≤ C*height q X := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C+2,by positivity,?_⟩
  intro q a X hq ha hX
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have harg : (X:ℝ) ≤ 2*(q:ℝ)*X := by
    nlinarith only [mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg X), (Nat.cast_nonneg X : (0:ℝ)≤X)]
  let L := Real.log (2*(q:ℝ)*X)
  have hL : 0 ≤ L := Real.log_nonneg (hX1.trans harg)
  have hlog : Real.log X ≤ L := Real.log_le_log (by positivity) harg
  have hsq : L^2 ≤ (1+L)^2 := by nlinarith
  have hsq' : Real.log X ≤ (1+L)^2 := by nlinarith only [hlog,hL,sq_nonneg L]
  have hh := h q a X hq ha hX
  change |psi q a X - _| ≤ C*Real.sqrt X*L^2 at hh
  apply (abs_sub_le (theta q a X) (psi q a X) _).trans
  rw [abs_sub_comm (theta q a X)]
  have hp := theta_to_psi q a X (by omega)
  change _ ≤ (C+2)*(Real.sqrt X*(1+L)^2)
  nlinarith only [hp,hh,mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le (Real.sqrt_nonneg (X:ℝ))),
    mul_le_mul_of_nonneg_left hsq' (show 0 ≤ 2*Real.sqrt X by positivity)]

end PrimeBoxEstimate
end

noncomputable section
open Finset
namespace PrimeBoxEstimate

private lemma natural_height (X : ℕ) (hX : 2 ≤ X) :
    height 1 X ≤ 486*(X:ℝ)/Real.log X := by
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hp := zero_lt_one.trans hx
  let a : ℝ := (X:ℝ)^(1/6:ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow hx.le (by norm_num)
  have hlog := Real.log_le_rpow_div hp.le (by norm_num : 0<(1/6:ℝ))
  have hl : Real.log X ≤ 6*a := by dsimp [a]; linarith
  have hL : 1+Real.log (2*(X:ℝ)) ≤ 9*a := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hL' : 0 ≤ 1+Real.log (2*(X:ℝ)) := by linarith [Real.log_nonneg (show 1 ≤ 2*(X:ℝ) by linarith)]
  have he : Real.sqrt X * a^2*a = (X:ℝ) := by
    rw [Real.sqrt_eq_rpow]; dsimp [a]
    rw [pow_two,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
    norm_num
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  simp only [height,Nat.cast_one,mul_one]
  calc _ ≤ (Real.sqrt X*(9*a)^2)*(6*a) := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL' hL 2) (Real.sqrt_nonneg _)) hl
          (Real.log_nonneg hx.le) (by positivity)
       _ = 486*(Real.sqrt X*a^2*a) := by ring
       _ = _ := by rw [he]

private lemma sum_interval (v : ℕ → ℝ) (l u : ℕ) (h : l ≤ u) :
    ∑ n ∈ Ioc l u, v n = (∑ n ∈ range (u+1), v n)-(∑ n ∈ range (l+1),v n) := by
  rw [eq_sub_iff_add_eq,add_comm]
  have he : Ioc l u = Ico (l+1) (u+1) := by ext; simp
  rw [he,sum_range_add_sum_Ico _ (by omega)]

theorem subinterval_prime_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X l u : ℕ, 8 ≤ X → (X:ℝ)/4 ≤ l → l ≤ u → u ≤ X →
      |Real.log X * (((Ioc l u).filter Nat.Prime).card:ℝ) - ((u:ℝ)-l)| ≤ C*X/Real.log X := by
  obtain ⟨C,hC,h⟩ := theta_main hGRH
  refine ⟨3*(Real.log 4)^2+972*C, by positivity,?_⟩
  intro X l u hX hl hlu hu
  have hXR : (8:ℝ) ≤ X := by exact_mod_cast hX
  have hl2 : 2 ≤ l := by exact_mod_cast (show (2:ℝ) ≤ l by linarith)
  have L : 0 < Real.log X := Real.log_pos (by linarith)
  let P := (Ioc l u).filter Nat.Prime
  have thetaOne (N : ℕ) : theta 1 0 N = ∑ n ∈ range (N+1), logPrime n := by simp [theta,residue,Nat.mod_one]
  have eqP : (∑ p ∈ P, Real.log p) = theta 1 0 u-theta 1 0 l := by
    rw [thetaOne,thetaOne,←sum_interval _ _ _ hlu]; simp [P,logPrime,sum_filter]
  have ht (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ X) : |theta 1 0 n-(n:ℝ)| ≤ C*height 1 X := by
    have H := h 1 0 n (by decide) (by decide) hn
    simp only [Nat.totient_one,Nat.cast_one,div_one] at H
    exact H.trans (mul_le_mul_of_nonneg_left (height_mono (by decide) (by omega) le_rfl hn') hC.le)
  have he : |(∑ p ∈ P, Real.log p)-((u:ℝ)-l)| ≤ 2*C*height 1 X := by
    rw [eqP,show theta 1 0 u-theta 1 0 l-((u:ℝ)-l)=(theta 1 0 u-u)-(theta 1 0 l-l) by ring]
    exact (abs_sub _ _).trans ((add_le_add (ht u (hl2.trans hlu) hu) (ht l hl2 (hlu.trans hu))).trans_eq (by ring))
  have hlog8 : 3*Real.log 2 ≤ Real.log X := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3 ≤ X by linarith)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hlog4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hpl (p : ℕ) (hp : p∈P) : Real.log X-Real.log p ≤ Real.log 4 ∧ Real.log p ≤ Real.log X := by
    have hpp := mem_Ioc.mp (mem_filter.mp hp).1
    have hpr : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hh := Real.log_le_log (by positivity : 0 < (X:ℝ)) (show (X:ℝ) ≤ 4*p by
      have : (l:ℝ) ≤ p := by exact_mod_cast hpp.1.le
      linarith)
    rw [Real.log_mul (by norm_num) hpr.ne'] at hh
    exact ⟨by linarith,Real.log_le_log hpr (by exact_mod_cast hpp.2.trans hu)⟩
  have hsum : ∑ p ∈ P, Real.log p ≤ Real.log 4*X := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp; exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2.trans hu,(mem_filter.mp hp).2⟩
    · intro p hp _; exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  have cardConst (K : ℝ) : (P.card:ℝ)*K = ∑ _x ∈ P, K := by simp
  have hcount : (P.card:ℝ)*Real.log X ≤ 3*(Real.log 4*X) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 3))
    rw [mul_sum,cardConst]
    exact sum_le_sum fun p hp => by linarith [(hpl p hp).1,hlog4]
  have hdiff : |Real.log X*P.card - ∑ p ∈ P, Real.log p| ≤ P.card*Real.log 4 := by
    rw [mul_comm (Real.log X), cardConst, ←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [cardConst]
    exact sum_le_sum fun p hp => by rw [abs_of_nonneg (sub_nonneg.mpr (hpl p hp).2)]; exact (hpl p hp).1
  apply (abs_sub_le _ (∑ p ∈ P, Real.log p) _).trans ((add_le_add hdiff he).trans ?_)
  apply (le_div_iff₀ L).mpr
  have hn := (le_div_iff₀ L).mp (natural_height X (by omega))
  nlinarith only [mul_le_mul_of_nonneg_left hcount (Real.log_nonneg (by norm_num : (1:ℝ)≤4)),mul_le_mul_of_nonneg_left hn (show 0≤2*C by positivity)]

end PrimeBoxEstimate
end

noncomputable section
open Finset
namespace PrimeBoxEstimate

lemma cutoff_le {X l : ℕ} {t : ℝ} (hX : 8 ≤ X) (hl : (X:ℝ)/4 ≤ l) (ht : t ≤ 1/6) :
    ⌈(2*(X:ℝ))^t⌉₊ ≤ l := by
  apply Nat.ceil_le.mpr
  have hx : (8:ℝ) ≤ X := by exact_mod_cast hX
  apply (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 2*X) ht).trans
  apply le_trans _ hl
  apply (Real.rpow_le_rpow_iff (by positivity) (by linarith : 0 ≤ (X:ℝ)/4) (by norm_num : (0:ℝ)<6)).mp
  rw [←Real.rpow_mul (by positivity : 0 ≤ 2*(X:ℝ))]
  norm_num
  have H : (2:ℝ) ≤ X/4 := by linarith
  have H' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) H 5
  calc 2*(X:ℝ) ≤ ((X:ℝ)/4)*2^5 := by linarith
       _ ≤ _ := by rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_left H' (by linarith : 0 ≤ (X:ℝ)/4)]

lemma single_tuple (X Z n : ℕ) (hZ : Z ≤ n) (hX : n ≤ X) (score : (Fin 1 → ℝ) → ℝ) :
    (∑ p ∈ (Fintype.piFinset (fun _ : Fin 1 => (Icc Z X).filter Nat.Prime)).filter
        (fun p => StrictMono p ∧ (∏ i, p i)=n),
        score (fun i => Real.log (p i:ℝ)/Real.log (n:ℝ))) =
      if n.Prime then score (fun _ => 1) else 0 := by
  classical
  let P := (Icc Z X).filter Nat.Prime
  let F := (Fintype.piFinset (fun _ : Fin 1 => P)).filter (fun p => StrictMono p ∧ (∏ i, p i)=n)
  have he (p : Fin 1 → ℕ) : p ∈ F ↔ n.Prime ∧ p = (fun _ => n) := by
    simp only [F,P,mem_filter,Fintype.mem_piFinset,Fin.prod_univ_one,mem_Icc]
    constructor
    · rintro ⟨hp,_,hn⟩
      refine ⟨hn ▸ (hp 0).2,?_⟩
      ext i; rwa [Fin.eq_zero i]
    · rintro ⟨hp,rfl⟩; exact ⟨fun _ => ⟨⟨hZ,hX⟩,hp⟩,fun i j h => by have hi := Fin.eq_zero i; have hj := Fin.eq_zero j; omega,rfl⟩
  change (∑ p ∈ F, _) = _
  by_cases hn : n.Prime
  · have heq : F = {fun _ => n} := by ext p; simp [he,hn]
    rw [heq, sum_singleton]; simp only [hn,ite_true]
    have hlog := (Real.log_pos (by exact_mod_cast hn.one_lt : (1:ℝ)<n)).ne'
    simp [div_self hlog]
  · have heq : F = ∅ := by ext p; simp [he,hn]
    simp [heq,hn]

theorem one_dim_subinterval (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (X l u : ℕ) (W : Finset (Finset (Fin 1) × ℚ))
      (score : (Fin 1 → ℝ) → ℝ) (M : ℝ), t ≤ 1/6 → 8 ≤ X → (X:ℝ)/4 ≤ l →
      l ≤ u → u ≤ X → 0 ≤ M → |score (fun _ => 1)| ≤ M →
      let Z := ⌈(2*(X:ℝ))^t⌉₊
      |(∑ n ∈ Ioc l u, Real.log X * ∑ p ∈ (Fintype.piFinset (fun _ : Fin 1 =>
       (Icc Z X).filter Nat.Prime)).filter (fun p => StrictMono p ∧ (∏ i, p i)=n),
       score (fun i => Real.log (p i:ℝ)/Real.log (n:ℝ))) -
       ((u:ℝ)-l)*score (fun _ => 1)| ≤ C*M*((W.card:ℝ)+1)*X / Real.log X := by
  classical
  obtain ⟨C,hC,H⟩ := subinterval_prime_mean hGRH
  refine ⟨C,hC,?_⟩
  intro t X l u W score M ht hX hl hlu hu hM hs Z
  have simpSum (n : ℕ) (hn : n ∈ Ioc l u) := single_tuple X Z n
    ((cutoff_le hX hl ht).trans (mem_Ioc.mp hn).1.le) ((mem_Ioc.mp hn).2.trans hu) score
  simp_rw [sum_congr rfl (fun n hn => congrArg (Real.log X * ·) (simpSum n hn))]
  let S := score (fun _ => 1)
  have he : (∑ n ∈ Ioc l u, Real.log X * (if n.Prime then S else 0)) =
      Real.log X * (((Ioc l u).filter Nat.Prime).card:ℝ)*S := by
    rw [←mul_sum]; simp [←sum_filter]; ring
  change |(∑ n ∈ Ioc l u, Real.log X * (if n.Prime then S else 0)) - _| ≤ _
  rw [he, ←sub_mul,abs_mul]
  have hp : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  apply (mul_le_mul (H X l u hX hl hlu hu) hs (abs_nonneg _) (by positivity)).trans
  have hY : 0 ≤ C*M*(X:ℝ) := by positivity
  apply (le_div_iff₀ hp).mpr
  field_simp
  nlinarith [mul_nonneg hY (Nat.cast_nonneg (α:=ℝ) W.card)]

end PrimeBoxEstimate
end

noncomputable section
open Finset
namespace PrimeBoxEstimate

theorem tuple_sum_by_product {k : ℕ} (X Z l u : ℕ) (score : (Fin k → ℝ) → ℝ) :
    (∑ n ∈ Ioc l u, Real.log X *
      ∑ p ∈ (Fintype.piFinset (fun _ : Fin k => (Icc Z X).filter Nat.Prime)).filter
        (fun p => StrictMono p ∧ (∏ i, p i) = n),
        score (fun i => Real.log (p i) / Real.log n)) =
    Real.log X * ∑ p ∈ (Fintype.piFinset (fun _ : Fin k => (Icc Z X).filter Nat.Prime)).filter
      (fun p => StrictMono p ∧ (∏ i, p i) ∈ Ioc l u),
      score (fun i => Real.log (p i) / Real.log (∏ j, p j : ℕ)) := by
  classical
  rw [← mul_sum]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hm : StrictMono p
  · simp only [hm, true_and]
    rw [sum_ite_eq]
  · simp [hm]

theorem log_fraction_mem_simplex {k X n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hn : 1 < n) (hnX : n ≤ X) (p : Fin k → ℕ) (hp : StrictMono p)
    (hprod : (∏ i, p i) = n) (hpos : ∀ i, 0 < p i)
    (hcut : ∀ i, ⌈(2*(X:ℝ))^t⌉₊ ≤ p i) :
    Monotone (fun i => Real.log (p i) / Real.log n) ∧
    (∀ i, t ≤ Real.log (p i) / Real.log n) ∧
    (∑ i, Real.log (p i) / Real.log n) = 1 := by
  have hnR : 1 < (n:ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hnR
  have hXR : (n:ℝ) ≤ X := by exact_mod_cast hnX
  have hX : 0 < (X:ℝ) := by linarith
  refine ⟨fun i j hij => div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hpos i) (by exact_mod_cast hp.monotone hij)) hlog.le, ?_, ?_⟩
  · intro i
    have hcut' : (2*(X:ℝ))^t ≤ p i := (Nat.le_ceil _).trans (by exact_mod_cast hcut i)
    have hcutlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hcut'
    rw [Real.log_rpow (by positivity)] at hcutlog
    apply (le_div_iff₀ hlog).mpr
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith : (n:ℝ) ≤ 2*X)) ht).trans hcutlog
  · rw [← sum_div, ← Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hpos i)).ne')]
    norm_cast
    rw [hprod, div_self hlog.ne']

end PrimeBoxEstimate
end

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace PrimeBoxEstimate

private theorem sum_mangoldt_floor (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) = ∑ m ∈ Finset.Icc 1 N, Real.log (m:ℝ) := by
  have hlog : ∀ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d :=
    fun m _ => (ArithmeticFunction.vonMangoldt_sum (n := m)).symm
  rw [Finset.sum_congr rfl hlog]
  have hdiv : ∀ m ∈ Finset.Icc 1 N,
      ∑ d ∈ m.divisors, Λ d = ∑ d ∈ Finset.Icc 1 N, (if d ∣ m then Λ d else 0) := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq, hm0, not_false_eq_true,
      and_true]
    constructor
    · intro hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd).trans (Finset.mem_Icc.mp hm).2⟩, hd⟩
    · exact fun hd => hd.2
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_mem := Finset.mem_Icc.mp hd
  have hd_pos : 0 < d := hd_mem.1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : #{m ∈ Finset.Icc 1 N | d ∣ m} = N / d := by
    have hbij : Finset.image (fun k : ℕ => d * k) (Finset.Icc 1 (N / d)) =
        (Finset.Icc 1 N).filter (fun m => d ∣ m) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
        exact ⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hd_pos hk1),
            (Nat.mul_le_mul_left d hkd).trans (Nat.mul_div_le N d)⟩,
          dvd_mul_right d k⟩
      · rintro ⟨⟨hm1, hmN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hmN)⟩, rfl⟩
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        omega
    rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne')]
    simp
  rw [hcard]

theorem rough_prime_mass {X : ℕ} (hX : 1 < X) {t : ℝ} (ht : 0 < t) :
    (∑ p ∈ (Icc ⌈(2*(X:ℝ))^t⌉₊ X).filter Nat.Prime, (p:ℝ)⁻¹) ≤ 2/t := by
  classical
  let Z := ⌈(2*(X:ℝ))^t⌉₊
  let P := (Icc Z X).filter Nat.Prime
  have hxR : 1 < (X:ℝ) := by exact_mod_cast hX
  have hL := Real.log_pos hxR
  have hcomp (p : ℕ) (hp : p ∈ P) :
      ((t * Real.log X) * (p:ℝ)⁻¹) * X ≤ 2 * (Λ p * ((X/p : ℕ):ℝ)) := by
    obtain ⟨hI,hprime⟩ := mem_filter.mp hp
    obtain ⟨hz,hpX⟩ := mem_Icc.mp hI
    have hpl : (2*(X:ℝ))^t ≤ p := (Nat.le_ceil _).trans (show (Z:ℝ) ≤ p from Nat.cast_le.mpr hz)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hpl
    rw [Real.log_rpow (by positivity)] at hlog
    have hlog' := (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith : (X:ℝ) ≤ 2*X)) ht.le).trans hlog
    have hpR : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
    have hd : 1 ≤ X/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
    have he := Nat.mod_add_div X p
    have hmul := Nat.mul_le_mul_left p hd
    have htwice : X ≤ 2*(X/p)*p := by nlinarith [Nat.mod_lt X hprime.pos]
    have htwiceR : (X:ℝ) ≤ 2*(X/p:ℕ)*p := by exact_mod_cast htwice
    rw [vonMangoldt_apply_prime hprime]
    calc _ ≤ (Real.log p * (p:ℝ)⁻¹) * X :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog' (inv_nonneg.mpr hpR.le)) (Nat.cast_nonneg X)
         _ ≤ (Real.log p * (p:ℝ)⁻¹) * (2*(X/p:ℕ)*p) :=
            mul_le_mul_of_nonneg_left htwiceR (mul_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (inv_nonneg.mpr hpR.le))
         _ = _ := by field_simp
  have hsub : P ⊆ Icc 1 X := by
    intro p hp; obtain ⟨hI,hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp.one_le,(mem_Icc.mp hI).2⟩
  have hb : ∑ p ∈ P, Λ p * ((X/p:ℕ):ℝ) ≤ (X:ℝ)*Real.log X := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg vonMangoldt_nonneg (by positivity))).trans
    rw [sum_mangoldt_floor]
    calc _ ≤ ∑ _p ∈ Icc 1 X, Real.log X := sum_le_sum fun p hp =>
            Real.log_le_log (by exact_mod_cast (mem_Icc.mp hp).1) (by exact_mod_cast (mem_Icc.mp hp).2)
         _ = _ := by simp
  have H := sum_le_sum hcomp
  rw [← sum_mul,← mul_sum,← mul_sum] at H
  apply (le_div_iff₀ ht).mpr
  change (∑ p ∈ P, (p:ℝ)⁻¹)*t ≤ 2
  apply le_of_mul_le_mul_right (a := Real.log X * (X:ℝ)) _ (by positivity)
  nlinarith only [H,hb]

end PrimeBoxEstimate
end

noncomputable section
open Finset Real MeasureTheory
namespace PrimeBoxEstimate

theorem rough_tuple_reciprocals {k X : ℕ} (hX : 1 < X) {t : ℝ} (ht : 0 < t)
    (T : Finset (Fin k → ℕ))
    (hT : T ⊆ Fintype.piFinset (fun _ => (Icc ⌈(2*(X:ℝ))^t⌉₊ X).filter Nat.Prime)) :
    (∑ p ∈ T, ((∏ i, p i : ℕ):ℝ)⁻¹) ≤ (2/t)^k := by
  classical
  let P := (Icc ⌈(2*(X:ℝ))^t⌉₊ X).filter Nat.Prime
  calc _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin k => P), ((∏ i, p i : ℕ):ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)
       _ = (∑ p ∈ P,(p:ℝ)⁻¹)^k := by
        simp only [Nat.cast_prod,← prod_inv_distrib]
        rw [sum_prod_piFinset P (fun _ p => (p:ℝ)⁻¹)]
        simp
       _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (rough_prime_mass hX ht) _

theorem continuous_reciprocal_budget {X a b t : ℝ} (hX : 1 < X) (ht : 0 < t)
    (ha : X^t ≤ a) (hab : a ≤ b) (hb : b ≤ X) :
    (∫ y in a..b, 1 / (y*log y)) ≤ 1/t := by
  have hXa : 1 < X^t := Real.one_lt_rpow hX ht
  have ha1 := hXa.trans_le ha
  have hlog := Real.log_pos hX
  have ha0 := zero_lt_one.trans ha1
  have hb0 := ha0.trans_le hab
  have hfloor := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hX) t) ha
  rw [Real.log_rpow (zero_lt_one.trans hX)] at hfloor
  have hne : (0:ℝ) ∉ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; simp [ha0.not_ge]
  have hcont : ContinuousOn (fun y : ℝ => 1/(y*log y)) (Set.uIcc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_log.mono fun y hy => by
      rw [Set.uIcc_of_le hab] at hy;exact (ha0.trans_le hy.1).ne'))
    intro y hy;rw [Set.uIcc_of_le hab] at hy
    exact mul_ne_zero (ha0.trans_le hy.1).ne' (log_pos (ha1.trans_le hy.1)).ne'
  have hci : ContinuousOn (fun y : ℝ => (t*log X)⁻¹*y⁻¹) (Set.uIcc a b) :=
    continuousOn_const.mul (continuousOn_inv₀.mono (fun y hy h => hne (h ▸ hy)))
  calc _ ≤ ∫ y in a..b, (t*log X)⁻¹*y⁻¹ := by
         apply intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hci.intervalIntegrable
         intro y hy
         have hy0 := ha0.trans_le hy.1
         rw [one_div,← mul_inv]
         exact inv_anti₀ (mul_pos (mul_pos ht hlog) hy0)
           (by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hfloor.trans (log_le_log ha0 hy.1)) hy0.le)
       _ = (t*log X)⁻¹ * (log b-log a) := by
         rw [intervalIntegral.integral_const_mul,integral_inv hne,Real.log_div hb0.ne' ha0.ne']
       _ ≤ (t*log X)⁻¹ * log X := by
         gcongr
         linarith [Real.log_nonneg ha1.le,Real.log_le_log hb0 hb]
       _ = _ := by field_simp

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set Real Filter
namespace PrimeBoxEstimate

def atoms (P : Finset ℕ) : Measure ℝ := ∑ p ∈ P, Measure.dirac (p:ℝ)

instance (P : Finset ℕ) : IsFiniteMeasure (atoms P) := by unfold atoms; infer_instance

theorem integral_atoms (P : Finset ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂atoms P) = ∑ p ∈ P, f p := by
  rw [atoms,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp

theorem integral_pi_atoms {k : ℕ} (P : Finset ℕ) (f : (Fin k → ℝ) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ => atoms P)) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k => P), f (fun i => p i) := by
  classical
  have he : Measure.pi (fun _ : Fin k => atoms P) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k => P), Measure.dirac (fun i => (p i : ℝ)) := by
    apply Measure.pi_eq
    intro s hs
    simp only [atoms,FunLike.coe_sum,Finset.sum_apply,Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
      Measure.dirac_apply' _ (hs _)]
    rw [Finset.prod_univ_sum]
    apply sum_congr rfl
    intro p _
    by_cases hp : ∀ i, (p i:ℝ) ∈ s i
    · simp [Set.indicator,hp]
    · obtain ⟨i,hi⟩ := not_forall.mp hp
      rw [prod_eq_zero (mem_univ i) (by simp [hi])]
      simp [Set.indicator,hp]
  rw [he,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp

def logDensity (a b x : ℝ) := (Set.Icc a b).indicator (fun y => (Real.log y)⁻¹) x

def densityMeasure (ρ : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (ρ x))

theorem densityIntegral {ρ : ℝ → ℝ} (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x) (f : ℝ → ℝ) :
    (∫ x, f x ∂densityMeasure ρ) = ∫ x, ρ x * f x := by
  rw [densityMeasure,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)];simp [hn,smul_eq_mul]

theorem densityIntegral_pi {k : ℕ} {ρ : ℝ → ℝ} (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (f : (Fin k → ℝ) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ => densityMeasure ρ)) = ∫ x, (∏ i, ρ (x i)) * f x := by
  let : IsFiniteMeasure (densityMeasure ρ) := isFiniteMeasure_withDensity_ofReal hi.2
  have hprod : Integrable (fun x : Fin k → ℝ => ∏ i, ρ (x i)) :=
    Integrable.fintype_prod (fun _ => hi)
  have hnon (x : Fin k → ℝ) : 0 ≤ ∏ i, ρ (x i) := prod_nonneg fun _ _ => hn _
  have he : Measure.pi (fun _ : Fin k => densityMeasure ρ) =
      volume.withDensity (fun x : Fin k → ℝ => ENNReal.ofReal (∏ i, ρ (x i))) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← ofReal_integral_eq_lintegral_ofReal hprod.integrableOn (ae_of_all _ hnon)]
    simp only [densityMeasure,withDensity_apply _ (hs _),
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
    change ENNReal.ofReal (∫ x, (∏ i, ρ (x i)) ∂(Measure.pi (fun _ => volume)).restrict _) = _
    rw [Measure.restrict_pi_pi,integral_fin_nat_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg]
    exact fun _ _ => integral_nonneg hn
  rw [he,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [hnon,smul_eq_mul]

theorem logDensity_measurable (a b : ℝ) : Measurable (logDensity a b) :=
  (measurable_log.inv).indicator measurableSet_Icc

theorem logDensity_nonneg {a b : ℝ} (ha : 1<a) (x : ℝ) : 0 ≤ logDensity a b x :=
  Set.indicator_nonneg (s:=Set.Icc a b) (fun _ hy => inv_nonneg.mpr (Real.log_nonneg (ha.le.trans hy.1))) x

theorem logDensity_integrable {a b : ℝ} (ha : 1<a) : Integrable (logDensity a b) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact (continuousOn_log.mono fun _ hy => ne_of_gt (lt_of_lt_of_le (by linarith : 0<a) (hy : _ ∈ Set.Icc a b).1)).inv₀
    (fun _ hy => (log_pos (ha.trans_le hy.1)).ne')

theorem logDensity_budget {X a t : ℝ} (hX : 1<X) (ht : 0<t) (ha : X^t ≤ a) (haX : a ≤ X) :
    (∫ x, |x|⁻¹ ∂densityMeasure (logDensity a X)) ≤ 1/t := by
  have ha1 := (one_lt_rpow hX ht).trans_le ha
  rw [densityIntegral (logDensity_measurable ..) (logDensity_nonneg ha1)]
  have he (x : ℝ) : logDensity a X x * |x|⁻¹ = (Set.Icc a X).indicator (fun y => 1/(y*log y)) x := by
    by_cases h : x ∈ Set.Icc a X
    · simp [logDensity,h,abs_of_pos (zero_lt_one.trans (ha1.trans_le h.1)),mul_comm]
    · simp [logDensity,h]
  simp_rw [he];rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le haX]
  exact continuous_reciprocal_budget hX ht ha haX le_rfl

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory
namespace PrimeBoxEstimate

def mixed (μ ν : Measure ℝ) {n : ℕ} (m : ℕ) (i : Fin n) : Measure ℝ :=
  if i.val < m then ν else μ

instance {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {n : ℕ}
    (m : ℕ) (i : Fin n) : IsFiniteMeasure (mixed μ ν m i) := by
  unfold mixed
  split <;> infer_instance

private lemma split_integral {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (j : Fin (n+1)) (f : (Fin (n+1) → ℝ) → ℝ) (hf : Integrable f (Measure.pi μ)) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ a, ∫ y, f (j.insertNth y a) ∂μ j ∂Measure.pi (fun i => μ (j.succAbove i)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm
  have mp := (measurePreserving_piFinSuccAbove μ j).symm
  have hi := (mp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← mp.integral_comp' f]
  exact integral_prod_symm _ hi

private lemma compare_integrals {n : ℕ} (γ : Fin n → Measure ℝ) [∀ i, SigmaFinite (γ i)]
    (g g' : (Fin n → ℝ) → ℝ) (hg : Integrable g (Measure.pi γ)) (hg' : Integrable g' (Measure.pi γ))
    (B D : ℝ) (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x) (hB : 0 ≤ B)
    (hwi : ∀ i, Integrable w (γ i)) (hwD : ∀ i, (∫ y, w y ∂γ i) ≤ D)
    (h : ∀ᵐ a ∂Measure.pi γ, |g a - g' a| ≤ B * ∏ i, w (a i)) :
    |(∫ a, g a ∂Measure.pi γ) - ∫ a, g' a ∂Measure.pi γ| ≤ B*D^n := by
  rw [← integral_sub hg hg']
  have hwI := (Integrable.fintype_prod (μ := γ) (f := fun _ => w) hwi).const_mul B
  apply (norm_integral_le_of_norm_le (f:=fun a => g a - g' a) hwI h).trans
  rw [integral_const_mul, integral_fin_nat_prod_eq_prod]
  apply mul_le_mul_of_nonneg_left _ hB
  calc _ ≤ ∏ _i : Fin n, D := prod_le_prod₀ (fun i _ => integral_nonneg hw) (fun i _ => hwD i)
       _ = _ := by simp

private lemma inner_integrable {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (j : Fin (n+1)) (f : (Fin (n+1) → ℝ) → ℝ) (hf : Integrable f (Measure.pi μ)) :
    Integrable (fun a => ∫ y, f (j.insertNth y a) ∂μ j) (Measure.pi (fun i => μ (j.succAbove i))) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm
  exact (((measurePreserving_piFinSuccAbove μ j).symm.integrable_comp_emb e.measurableEmbedding).mpr hf).integral_prod_right

private lemma mixed_step {n : ℕ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (j : Fin (n+1)) (f : (Fin (n+1) → ℝ) → ℝ)
    (hi : ∀ m, Integrable f (Measure.pi (mixed μ ν m)))
    (B D : ℝ) (hB : 0 ≤ B) (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hμ : Integrable w μ) (hν : Integrable w ν)
    (bμ : (∫ x, w x ∂μ) ≤ D) (bν : (∫ x, w x ∂ν) ≤ D)
    (h : ∀ᵐ a ∂Measure.pi (fun i => mixed μ ν j.val (j.succAbove i)),
      |(∫ y, f (j.insertNth y a) ∂μ) - (∫ y, f (j.insertNth y a) ∂ν)| ≤ B * ∏ i, w (a i)) :
    |(∫ x, f x ∂Measure.pi (mixed μ ν j.val)) -
     (∫ x, f x ∂Measure.pi (mixed μ ν (j.val+1)))| ≤ B * D^n := by
  let γ := fun i => mixed μ ν j.val (j.succAbove i)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm
  have he (i : Fin n) : mixed μ ν (j.val+1) (j.succAbove i) = γ i := by
    have hn := Fin.succAbove_ne j i
    have hv : (j.succAbove i).val ≠ j.val := fun he => hn (Fin.ext he)
    unfold γ mixed
    simp only [show ((j.succAbove i).val < j.val + 1) ↔ ((j.succAbove i).val < j.val) by omega]
  have hx0 := inner_integrable (mixed μ ν j.val) j f (hi _)
  have hx1 := inner_integrable (mixed μ ν (j.val+1)) j f (hi _)
  have h0 : mixed μ ν j.val j = μ := by simp [mixed]
  have h1 : mixed μ ν (j.val+1) j = ν := by simp [mixed]
  simp only [he,h0,h1] at hx0 hx1
  rw [split_integral _ j _ (hi _),split_integral _ j _ (hi (j.val+1)),h0,h1]
  simp only [he]
  apply compare_integrals γ _ _ hx0 hx1 B D w hw hB _ _ h
  · intro i; dsimp only [γ,mixed];split <;> assumption
  · intro i; dsimp only [γ,mixed];split <;> assumption

theorem replacement_telescope {n : ℕ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : (Fin (n+1) → ℝ) → ℝ) (hi : ∀ m, Integrable f (Measure.pi (mixed μ ν m)))
    (B D : ℝ) (hB : 0 ≤ B) (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hμ : Integrable w μ) (hν : Integrable w ν)
    (bμ : (∫ x, w x ∂μ) ≤ D) (bν : (∫ x, w x ∂ν) ≤ D)
    (h : ∀ j : Fin (n+1), ∀ᵐ a ∂Measure.pi (fun i => mixed μ ν j.val (j.succAbove i)),
      |(∫ y, f (j.insertNth y a) ∂μ) - (∫ y, f (j.insertNth y a) ∂ν)| ≤ B * ∏ i, w (a i)) :
    |(∫ x, f x ∂Measure.pi (fun _ => μ)) - (∫ x, f x ∂Measure.pi (fun _ => ν))| ≤
      (n+1 : ℕ) * (B * D^n) := by
  let V (m : ℕ) := ∫ x, f x ∂Measure.pi (mixed μ ν m)
  have htel (m : ℕ) (hm : m ≤ n+1) : |V 0 - V m| ≤ m * (B * D^n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n+1 := by omega
      have hs := mixed_step (n:=n) μ ν ⟨m,hm'⟩ f hi B D hB w hw hμ hν bμ bν (h ⟨m,hm'⟩)
      exact (abs_sub_le (V 0) (V m) _).trans ((add_le_add (ih hm'.le) hs).trans_eq (by push_cast; ring))
  have ha : (@mixed μ ν (n+1) 0) = fun _ => μ := by funext i; simp [mixed]
  have hb : (@mixed μ ν (n+1) (n+1)) = fun _ => ν := by funext i; simp [mixed,i.isLt]
  simpa only [V,ha,hb] using htel (n+1) le_rfl

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set
namespace PrimeBoxEstimate

def ordered (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {x | Monotone x ∧ (∀ i, t ≤ x i) ∧ (∑ i, x i) = 1}

theorem measurable_ordered (k : ℕ) (t : ℝ) : MeasurableSet (ordered k t) := by
  simp only [ordered, ofPred_and]
  apply MeasurableSet.inter
  · change MeasurableSet {x : Fin k → ℝ | ∀ i j, i ≤ j → x i ≤ x j}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · apply MeasurableSet.inter
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    · apply measurableSet_eq_fun _ measurable_const
      fun_prop

theorem measurable_score {k : ℕ} (t : ℝ) (W : Finset (Finset (Fin k) × ℚ))
    (score : (Fin k → ℝ) → ℝ)
    (hc : ∀ x ∈ ordered k t, ∀ y ∈ ordered k t,
      (∀ w ∈ W, (((∑ i ∈ w.1, x i) < (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) < (w.2 : ℝ))) ∧
        (((∑ i ∈ w.1, x i) = (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) = (w.2 : ℝ)))) → score x = score y) :
    Measurable ((ordered k t).indicator score) := by
  classical
  let pat (x : Fin k → ℝ) (w : ↥W) : Bool × Bool :=
    (decide ((∑ i ∈ w.1.1, x i) < (w.1.2 : ℝ)), decide ((∑ i ∈ w.1.1, x i) = (w.1.2 : ℝ)))
  have hm : Measurable pat := by
    apply Measurable.of_eval
    intro w
    apply Measurable.prodMk
    · simp_rw [show ∀ (P : Prop) [Decidable P], decide P = (if P then true else false) from fun P _ => by by_cases h : P <;> simp [h]]
      exact Measurable.ite (p := fun x : Fin k → ℝ => (∑ i ∈ w.1.1, x i) < (w.1.2 : ℝ))
        (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
    · simp_rw [show ∀ (P : Prop) [Decidable P], decide P = (if P then true else false) from fun P _ => by by_cases h : P <;> simp [h]]
      exact Measurable.ite (p := fun x : Fin k → ℝ => (∑ i ∈ w.1.1, x i) = (w.1.2 : ℝ))
        (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const measurable_const
  let v (a : ↥W → Bool × Bool) : ℝ :=
    if h : ∃ x ∈ ordered k t, pat x = a then score h.choose else 0
  have hsame (x : Fin k → ℝ) (hx : x ∈ ordered k t) : score x = v (pat x) := by
    have hex : ∃ y ∈ ordered k t, pat y = pat x := ⟨x,hx,rfl⟩
    dsimp only [v]
    rw [dite_eq_left hex]
    apply hc x hx _ hex.choose_spec.1
    intro w hw
    have he := congrFun hex.choose_spec.2 (⟨w,hw⟩ : ↥W)
    simpa [pat, Prod.mk.injEq] using he.symm
  have hv : Measurable v := Measurable.of_discrete
  convert (hv.comp hm).indicator (measurable_ordered k t) using 1
  funext x
  by_cases hx : x ∈ ordered k t <;> simp [hx,Function.comp_def,hsame]

end PrimeBoxEstimate
end

noncomputable section
open Finset
namespace PrimeBoxEstimate

def side (x : ℝ) : ℕ := if x < 0 then 0 else if x=0 then 1 else 2

lemma side_mono : Monotone side := by
  intro x y h
  unfold side; split_ifs <;> grind

lemma side_eq_iff (x y : ℝ) : side x = side y ↔ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y=0) := by
  unfold side; split_ifs <;> grind

lemma wall_side_monotone (A B : ℝ) (t : ℕ → ℝ) (ht : Monotone t) :
    Monotone (fun i => side (A+B*t i)) ∨ Antitone (fun i => side (A+B*t i)) := by
  rcases le_total 0 B with h|h
  · exact Or.inl fun i j hij => side_mono (by gcongr; exact ht hij)
  · exact Or.inr fun i j hij => side_mono (add_le_add_right (mul_le_mul_of_nonpos_left (ht hij) h) _)

theorem fraction_wall (A B D y r : ℝ) (h : 0 < D+y) :
    ((A+B*y)/(D+y) < r ↔ A-r*D+(B-r)*y < 0) ∧
    ((A+B*y)/(D+y) = r ↔ A-r*D+(B-r)*y = 0) := by
  rw [div_lt_iff₀ h,div_eq_iff h.ne']; constructor <;> constructor <;> intro hh <;> linarith

lemma side_variation (F : ℕ → ℕ) (hF : Monotone F ∨ Antitone F) (hb : ∀ i, F i ≤ 2) (N : ℕ) :
    (∑ i ∈ range N, |(F (i+1):ℝ) - F i|) ≤ 2 := by
  rcases hF with h|h
  · have he (i : ℕ) : |(F (i+1):ℝ)-F i|=(F (i+1):ℝ)-F i := abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h (Nat.le_succ i)))
    simp_rw [he]; rw [sum_range_sub (fun i => (F i:ℝ))]; linarith [show (F N:ℝ) ≤ 2 by exact_mod_cast hb N, Nat.cast_nonneg (α:=ℝ) (F 0)]
  · have he (i : ℕ) : |(F (i+1):ℝ)-F i|= -((F (i+1):ℝ)-F i) := abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h (Nat.le_succ i)))
    simp_rw [he]; rw [sum_neg_distrib,sum_range_sub (fun i => (F i:ℝ))]; linarith [show (F 0:ℝ) ≤ 2 by exact_mod_cast hb 0, Nat.cast_nonneg (α:=ℝ) (F N)]

theorem score_variation {ι : Type*} (W : Finset ι) (F : ι → ℕ → ℕ) (v : ℕ → ℝ)
    (hF : ∀ w ∈ W, Monotone (F w) ∨ Antitone (F w)) (hb : ∀ w ∈ W, ∀ i, F w i ≤ 2)
    (hconst : ∀ i, (∀ w ∈ W, F w i = F w (i+1)) → v i = v (i+1))
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) (N : ℕ) :
    (∑ i ∈ range N, |v (i+1)-v i|) ≤ 4*M*W.card := by
  classical
  have hstep (i : ℕ) : |v (i+1)-v i| ≤
      2*M*∑ w ∈ W, |(F w (i+1):ℝ)-F w i| := by
    by_cases hh : ∀ w ∈ W, F w i = F w (i+1)
    · rw [hconst i hh,sub_self,abs_zero]; positivity
    push Not at hh
    obtain ⟨w,hw,hd⟩ := hh
    have h1 : 1 ≤ |(F w (i+1):ℝ)-F w i| := by
      rcases lt_or_gt_of_ne hd with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        exact_mod_cast (by omega : (1:ℤ) ≤ (F w (i+1):ℤ)-F w i)
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
        exact_mod_cast (by omega : (1:ℤ) ≤ -((F w (i+1):ℤ)-F w i))
    have hsum := (single_le_sum (f:=fun z => |(F z (i+1):ℝ)-F z i|) (fun _ _ => abs_nonneg _) hw)
    exact (abs_sub _ _).trans ((add_le_add (hv _) (hv _)).trans
      ((by ring : M+M=2*M).le.trans (le_mul_of_one_le_right (by positivity) (h1.trans hsum))))
  apply (sum_le_sum (fun i _ => hstep i)).trans
  rw [←mul_sum,sum_comm]
  have H := sum_le_sum (s:=W) (fun w hw => side_variation (F w) (hF w hw) (hb w hw) N)
  apply (mul_le_mul_of_nonneg_left H (by positivity : 0≤2*M)).trans_eq
  simp; ring

end PrimeBoxEstimate
end

noncomputable section
open Finset
namespace PrimeBoxEstimate

theorem coordinate_walls {k : ℕ} (j : Fin k) (a : Fin k → ℝ)
    (W : Finset (Finset (Fin k) × ℚ)) (y : ℝ → ℝ) (hy : Monotone y)
    (hpos : ∀ z, 0 < ∑ i, Function.update a j (y z) i) :
    let x := fun z i => Function.update a j (y z) i / ∑ l, Function.update a j (y z) l
    ∃ F : (Finset (Fin k) × ℚ) → ℝ → ℕ,
      (∀ w ∈ W, Monotone (F w) ∨ Antitone (F w)) ∧
      (∀ w z, F w z ≤ 2) ∧
      ∀ w z z', F w z = F w z' ↔
        (((∑ i ∈ w.1, x z i) < (w.2:ℝ)) ↔ ((∑ i ∈ w.1, x z' i) < (w.2:ℝ))) ∧
        (((∑ i ∈ w.1, x z i) = (w.2:ℝ)) ↔ ((∑ i ∈ w.1, x z' i) = (w.2:ℝ))) := by
  classical
  intro x
  let A (S : Finset (Fin k)) := ∑ i ∈ S.erase j, a i
  let B (S : Finset (Fin k)) : ℝ := if j ∈ S then 1 else 0
  have hsum (S : Finset (Fin k)) (z : ℝ) :
      ∑ i ∈ S, Function.update a j (y z) i = A S+B S*y z := by
    by_cases hj : j ∈ S
    · rw [← sum_erase_add _ _ hj]
      simp only [Function.update_self,B,hj,ite_true,one_mul]
      congr 1
      exact sum_congr rfl (fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _)
    · simp only [A,B,hj,ite_false,zero_mul,add_zero,erase_eq_of_notMem hj]
      apply sum_congr rfl; intro i hi; apply Function.update_of_ne; intro h; subst i; exact hj hi
  have hden (z : ℝ) : 0 < A univ + y z := by simpa [hsum,B] using hpos z
  refine ⟨fun w z => side (A w.1 - (w.2:ℝ)*A univ + (B w.1-(w.2:ℝ))*y z),?_,?_,?_⟩
  · intro w _
    rcases le_total 0 (B w.1-(w.2:ℝ)) with h|h
    · exact Or.inl (side_mono.comp (monotone_const.add (hy.const_mul h)))
    · exact Or.inr fun z z' hzz => side_mono (add_le_add_right (mul_le_mul_of_nonpos_left (hy hzz) h) _)
  · intro w z;dsimp only; unfold side;split_ifs <;> decide
  · intro w z z'
    dsimp only
    simp only [x,← sum_div,hsum,B,mem_univ,ite_true,one_mul,side_eq_iff]
    have H := fraction_wall (A w.1) (if j ∈ w.1 then 1 else 0) (A univ) (y z) (w.2:ℝ) (hden z)
    have H' := fraction_wall (A w.1) (if j ∈ w.1 then 1 else 0) (A univ) (y z') (w.2:ℝ) (hden z')
    rw [H.1,H.2,H'.1,H'.2]

end PrimeBoxEstimate
end

noncomputable section
open Finset Real MeasureTheory Set
namespace PrimeBoxEstimate

def normalized {k : ℕ} (p : Fin k → ℝ) (i : Fin k) := log (p i) / log (∏ j, p j)
def active {k : ℕ} (z l u : ℝ) : Set (Fin k → ℝ) :=
  {p | StrictMono p ∧ (∀ i, z ≤ p i) ∧ l < ∏ i, p i ∧ (∏ i, p i) ≤ u}

def shellScore {k : ℕ} (z l u : ℝ) (s : (Fin k → ℝ) → ℝ) :=
  (active z l u).indicator (fun p => s (normalized p))

lemma normalized_ordered {k : ℕ} {X t l u : ℝ} (hX : 8≤X) (ht : 0<t)
    (hl : X/4≤l) (hu : u≤X) {p : Fin k → ℝ} (hp : p ∈ active ((2*X)^t) l u) :
    normalized p ∈ ordered k t := by
  obtain ⟨hm,hcut,hlp,hpu⟩ := hp
  have hz : 1<(2*X)^t := one_lt_rpow (by linarith) ht
  have hpos (i) := zero_lt_one.trans (hz.trans_le (hcut i))
  have hpr : 1 < ∏ i, p i := by linarith
  have hL := log_pos hpr
  refine ⟨fun i j hij => div_le_div_of_nonneg_right (log_le_log (hpos i) (hm.monotone hij)) hL.le,?_,?_⟩
  · intro i
    apply (le_div_iff₀ hL).mpr
    have hh := log_le_log (zero_lt_one.trans hz) (hcut i)
    rw [log_rpow (by linarith)] at hh
    exact (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans hpr) (by linarith)) ht.le).trans hh
  · simp only [normalized,← sum_div,← log_prod (fun i _ => (hpos i).ne'),div_self hL.ne']

lemma measurable_active {k : ℕ} (z l u : ℝ) : MeasurableSet (active (k:=k) z l u) := by
  have hm : MeasurableSet {p : Fin k → ℝ | StrictMono p} := by
    change MeasurableSet {p : Fin k → ℝ | ∀ i j, i<j → p i < p j}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hcut : MeasurableSet {p : Fin k → ℝ | ∀ i, z≤p i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  exact hm.inter (hcut.inter ((measurableSet_lt measurable_const (by fun_prop : Measurable fun p : Fin k → ℝ => ∏ i, p i)).inter
    (measurableSet_le (by fun_prop : Measurable fun p : Fin k → ℝ => ∏ i, p i) measurable_const)))

lemma measurable_shellScore {k : ℕ} {X t l u : ℝ} (hX : 8≤X) (ht : 0<t) (hl : X/4≤l) (hu : u≤X)
    (s : (Fin k → ℝ) → ℝ) (hm : Measurable ((ordered k t).indicator s)) :
    Measurable (shellScore ((2*X)^t) l u s) := by
  have he : shellScore ((2*X)^t) l u s = (active ((2*X)^t) l u).indicator
      (fun p => (ordered k t).indicator s (normalized p)) := by
    funext p; by_cases hp : p ∈ active ((2*X)^t) l u
    · simp [shellScore,hp,normalized_ordered hX ht hl hu hp]
    · simp [shellScore,hp]
  rw [he];exact (hm.comp (by unfold normalized;fun_prop)).indicator (measurable_active ..)

lemma shellScore_bound {k : ℕ} {X t l u M : ℝ} (hX : 8≤X) (ht : 0<t) (hl : X/4≤l) (hu : u≤X)
    (s : (Fin k → ℝ) → ℝ) (hM : 0 ≤ M) (hs : ∀ x ∈ ordered k t, |s x| ≤ M) (p : Fin k → ℝ) :
    |shellScore ((2*X)^t) l u s p| ≤ M := by
  by_cases hp : p ∈ active ((2*X)^t) l u
  · simpa [shellScore,hp] using hs _ (normalized_ordered hX ht hl hu hp)
  · simpa [shellScore,hp] using hM

private lemma cmp {r x y : ℝ} (h : side (x-r)=side (y-r)) :
    (x<r ↔ y<r) ∧ (x=r ↔ y=r) ∧ (r<x ↔ r<y) ∧ (r≤x ↔ r≤y) ∧ (x≤r ↔ y≤r) := by
  have hh := (side_eq_iff ..).mp h
  simp only [sub_neg,sub_eq_zero] at hh
  grind

def breaks {n : ℕ} (a : Fin n → ℝ) (z l u : ℝ) : Finset ℝ :=
  insert z (insert (l/(∏ i, a i)) (insert (u/(∏ i, a i)) (univ.image a)))

lemma active_slice_iff {n : ℕ} (j : Fin (n+1)) (a : Fin n → ℝ) {x y z l u : ℝ}
    (ha : ∀ i, 0<a i) (he : ∀ r ∈ breaks a z l u, side (x-r)=side (y-r)) :
    j.insertNth x a ∈ active z l u ↔ j.insertNth y a ∈ active z l u := by
  let D := ∏ i, a i
  have hD : 0<D := prod_pos fun i _ => ha i
  have hc (i) := cmp (he (a i) (by simp [breaks]))
  have hz := cmp (he z (by simp [breaks]))
  have hl := cmp (he (l/D) (by simp [breaks,D]))
  have hu := cmp (he (u/D) (by simp [breaks,D]))
  have hord : StrictMono (j.insertNth x a) ↔ StrictMono (j.insertNth y a) := by
    apply forall₂_congr
    intro i i'
    apply forall_congr'
    intro hij
    cases i using j.succAboveCases <;> cases i' using j.succAboveCases <;> simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    all_goals first | exact (hc _).1 | exact (hc _).2.2.1 | simp
  have hcut : (∀ i, z ≤ j.insertNth (α:=fun _ => ℝ) x a i) ↔ ∀ i, z ≤ j.insertNth (α:=fun _ => ℝ) y a i := by
    rw [j.forall_iff_succAbove,j.forall_iff_succAbove]; simp [hz.2.2.2.1]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  simp only [hord,hcut,Fin.prod_insertNth]
  change (_ ∧ _ ∧ l < x*D ∧ x*D ≤ u) ↔ (_ ∧ _ ∧ l < y*D ∧ y*D ≤ u)
  simp only [← div_lt_iff₀ hD,← le_div_iff₀ hD,hl.2.2.1,hu.2.2.2.2]

end PrimeBoxEstimate
end

noncomputable section
open Finset
namespace PrimeBoxEstimate

theorem weighted_subinterval {ι : Type*} (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y l u : ℕ) (W : Finset ι) (F : ι → ℕ → ℕ) (v : ℕ → ℝ) (M : ℝ),
      8 ≤ Y → (Y:ℝ)/4 ≤ l → l ≤ u → u ≤ Y → 0 ≤ M → (∀ i, |v i| ≤ M) →
      (∀ w ∈ W, Monotone (F w) ∨ Antitone (F w)) → (∀ w ∈ W, ∀ i, F w i ≤ 2) →
      (∀ i, (∀ w ∈ W, F w i = F w (i+1)) → v i = v (i+1)) →
      |Real.log Y * ∑ i ∈ (Ioc l u).filter Nat.Prime, v i - ∑ i ∈ Ioc l u, v i| ≤
         (1+4*(W.card:ℝ))*M*(C*Y/Real.log Y) := by
  classical
  obtain ⟨C,hC,h⟩ := subinterval_prime_mean hGRH
  refine ⟨C,hC,?_⟩
  intro Y l u W F v M hY hl hlu hu hM hv hF hb hc
  let g (i : ℕ) : ℝ := if i ∈ Ioc l u then (if Nat.Prime i then Real.log Y else 0) - 1 else 0
  let B := C*Y/Real.log Y
  have hy : 1 < (Y:ℝ) := by exact_mod_cast (by omega : 1 < Y)
  have hB : 0 ≤ B := div_nonneg (by positivity) (Real.log_pos hy).le
  have hp (j : ℕ) (hj : j ≤ u) : |∑ n ∈ range (j+1), g n| ≤ B := by
    have he : (range (j+1)).filter (fun i => i ∈ Ioc l u) = Ioc l j := by
      ext n; simp only [mem_filter,mem_range,mem_Ioc]; omega
    simp only [g,← sum_filter,he,sum_sub_distrib,← sum_filter]
    by_cases hlj : l ≤ j
    · simpa [Nat.card_Ioc,Nat.cast_sub hlj,mul_comm,B] using h Y l j hY hl hlj (hj.trans hu)
    · simpa [Ioc_eq_empty (by omega : ¬ l < j), Nat.sub_eq_zero_of_le (by omega : j ≤ l)] using hB
  have hparts := sum_range_by_parts v g (u+1)
  simp only [Nat.add_sub_cancel,smul_eq_mul] at hparts
  have hestimate : |∑ i ∈ range (u+1), v i * g i| ≤ (1+4*(W.card:ℝ))*M*B := by
    rw [hparts];apply (abs_sub _ _).trans
    have hsum : |∑ i ∈ range u, (v (i+1)-v i)*(∑ n ∈ range (i+1),g n)| ≤
        (4*M*W.card)*B := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (score_variation W F v hF hb hc hM hv u) hB)
      rw [sum_mul]; apply sum_le_sum; intro i hi
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp _ (mem_range.mp hi).le) (abs_nonneg _)
    rw [abs_mul]
    apply (add_le_add (mul_le_mul (hv _) (hp _ le_rfl) (abs_nonneg _) hM) hsum).trans_eq
    ring
  have he : (range (u+1)).filter (fun i => i ∈ Ioc l u) = Ioc l u := by
    ext i; simp only [mem_filter,mem_range,mem_Ioc]; omega
  simpa only [g,mul_ite,mul_zero,← sum_filter,he,mul_sub,mul_one,sum_sub_distrib,← sum_mul,
    mul_comm (Real.log (Y:ℝ)),B] using hestimate

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set
namespace PrimeBoxEstimate

theorem weighted_grid_error {ι : Type*} (W : Finset ι) (F : ι → ℝ → ℕ)
    (v : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, |v y| ≤ M)
    (hF : ∀ w ∈ W, Monotone (F w) ∨ Antitone (F w)) (h2 : ∀ w ∈ W, ∀ x, F w x ≤ 2)
    (hc : ∀ x y, (∀ w ∈ W, F w x = F w y) → v x = v y)
    (l n : ℕ) (hi : ∀ i < n, IntervalIntegrable v volume (l+i : ℕ) (l+i+1 : ℕ)) :
    |(∑ i ∈ range n, v (l+i+1 : ℕ)) - ∫ y in (l:ℝ)..(l+n:ℕ), v y| ≤ 4*M*W.card := by
  classical
  let a (i : ℕ) : ℝ := (l+i:ℕ)
  have am : Monotone a := by intro i j h; exact Nat.cast_le.mpr (Nat.add_le_add_left h l)
  have hi' (i : ℕ) (hin : i<n) : IntervalIntegrable v volume (a i) (a (i+1)) := by simpa [a,Nat.add_assoc] using hi i hin
  let D (w : ι) (i : ℕ) : ℝ := |(F w (a (i+1)):ℝ) - F w (a i)|
  have bound (i : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (a i) (a (i+1))) :
      |v (a (i+1))-v y| ≤ 2*M*∑ w ∈ W, D w i := by
    by_cases h : ∀ w ∈ W, F w (a (i+1)) = F w y
    · rw [hc _ _ h,sub_self,abs_zero];exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
    push Not at h
    obtain ⟨w,hw,hwne⟩ := h
    have hne : F w (a i) ≠ F w (a (i+1)) := by
      intro he
      rcases hF w hw with h|h
      · exact hwne (le_antisymm (he ▸ h hy.1) (h hy.2))
      · exact hwne (le_antisymm (h hy.2) (he ▸ h hy.1))
    have hD : 1 ≤ D w i := by
      rcases lt_or_gt_of_ne hne with h|h
      · dsimp only [D]; rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        exact_mod_cast (by omega : 1 ≤ (F w (a (i+1)):ℤ)-F w (a i))
      · dsimp only [D]; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
        exact_mod_cast (by omega : 1 ≤ -((F w (a (i+1)):ℤ)-F w (a i)))
    have hge := single_le_sum (f:=fun j => D j i) (fun j _ => abs_nonneg _) hw
    exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans
      ((by ring : M+M=2*M).le.trans (le_mul_of_one_le_right (by positivity) (hD.trans hge))))
  have cell (i : ℕ) (hin : i<n) :
      |v (a (i+1)) - ∫ y in a i..a (i+1), v y| ≤ 2*M*∑ w ∈ W, D w i := by
    have hd : a (i+1)-a i = 1 := by simp [a]
    have he : (∫ _y in a i..a (i+1), v (a (i+1))) = v (a (i+1)) := by
      simp [hd,intervalIntegral.integral_const]
    rw [← he,← intervalIntegral.integral_sub intervalIntegrable_const (hi' i hin)]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun y => v (a (i+1))-v y)
      (a:=a i) (b:=a (i+1)) (C:=2*M*∑ w ∈ W, D w i) (fun y hy => by
        rw [Real.norm_eq_abs]
        exact bound i y ⟨(Set.uIoc_of_le (am (Nat.le_succ i)) ▸ hy).1.le,
          (Set.uIoc_of_le (am (Nat.le_succ i)) ▸ hy).2⟩)
    simpa [hd,Real.norm_eq_abs] using H
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=n) hi'
  change |(∑ i ∈ range n, v (a (i+1))) - ∫ y in (l:ℝ)..a n, v y| ≤ _
  have h0 : (l:ℝ) = a 0 := by simp [a]
  rw [h0,← h,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i hi => cell i (mem_range.mp hi))).trans
  rw [← mul_sum,sum_comm]
  have hsum := sum_le_sum (s:=W) (fun w hw => side_variation (fun i => F w (a i))
    ((hF w hw).imp (fun h => h.comp am) (fun h => h.comp_monotone am)) (fun i => h2 w hw _) n)
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*M)).trans_eq
  simp;ring

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set Real
namespace PrimeBoxEstimate

theorem replace_primes_on_slice {ι : Type*} (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y l u : ℕ) (W : Finset ι) (F : ι → ℝ → ℕ) (v : ℝ → ℝ) (M : ℝ),
      8 ≤ Y → (Y:ℝ)/4 ≤ l → l ≤ u → u ≤ Y → 0 ≤ M → (∀ x, |v x| ≤ M) →
      (∀ w ∈ W, Monotone (F w) ∨ Antitone (F w)) → (∀ w ∈ W, ∀ x, F w x ≤ 2) →
      (∀ x y, (∀ w ∈ W, F w x = F w y) → v x = v y) →
      Measurable v →
      |(∑ p ∈ (Finset.Ioc l u).filter Nat.Prime, v p) - ∫ y in (l:ℝ)..u, v y / log y| ≤
         C*((W.card:ℝ)+1)*M*Y/(log Y)^2 := by
  classical
  obtain ⟨C,hC,H⟩ := weighted_subinterval (ι:=ι) hGRH
  refine ⟨4*C+4+3*log 4,by positivity,?_⟩
  intro Y l u W F v M hY hl hlu hu hM hv hF h2 hc hm
  have hYR : 8 ≤ (Y:ℝ) := by exact_mod_cast hY
  have hL := log_pos (show 1 < (Y:ℝ) by linarith)
  have hcon (w : ι) (hw : w ∈ W) : Monotone (fun i : ℕ => F w i) ∨ Antitone (fun i : ℕ => F w i) :=
    (hF w hw).imp (fun h => h.comp Nat.mono_cast) (fun h => h.comp_monotone Nat.mono_cast)
  have h1 := H Y l u W (fun w i => F w i) (fun i => v i) M hY hl hlu hu hM (fun _ => hv _) hcon
    (fun w hw _ => h2 w hw _) (fun i h => hc _ _ h)
  have hi (a b : ℝ) : IntervalIntegrable v volume a b := by
    apply IntervalIntegrable.mono_fun (f:=fun _ : ℝ => M) intervalIntegrable_const hm.aestronglyMeasurable
    filter_upwards with y; simpa [Real.norm_eq_abs,abs_of_nonneg hM] using hv y
  have hg := weighted_grid_error W F v hM hv hF h2 hc l (u-l) (fun i _ => hi _ _)
  have hs : (∑ i ∈ Finset.Ioc l u, v (i:ℝ)) = ∑ j ∈ range (u-l), v (l+j+1 : ℕ) := by
    rw [show Finset.Ioc l u = Finset.Ico (l+1) (u+1) by ext; simp, sum_Ico_eq_sum_range]
    simp [add_assoc,add_comm,add_left_comm]
  rw [← hs,Nat.add_sub_of_le hlu] at hg
  let A := Real.log Y
  have hy0 (y : ℝ) (hy : y ∈ Set.uIcc (l:ℝ) u) : 2 ≤ y ∧ y ≤ (Y:ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hlu)] at hy
    exact ⟨by linarith [hy.1],hy.2.trans (by exact_mod_cast hu)⟩
  have hdiv : IntervalIntegrable (fun y => v y / log y) volume (l:ℝ) u :=
    (hi _ _).mul_continuousOn (g := fun y => (log y)⁻¹) (by
      apply ContinuousOn.inv₀ (continuousOn_log.mono (fun y hy => by
        exact ne_of_gt (by linarith [(hy0 y hy).1]))) (fun y hy => (log_pos (by linarith [(hy0 y hy).1])).ne'))
  have hp (y : ℝ) (hy : y ∈ Set.uIcc (l:ℝ) u) :
      |v y - A*(v y/log y)| ≤ 3*log 4*M/A := by
    obtain ⟨hy2,hyY⟩ := hy0 y hy
    have hly := log_pos (show 1<y by linarith)
    have hcmp := log_le_log (by linarith) hyY
    have h4y := log_le_log (show 0<(Y:ℝ) by linarith) (show (Y:ℝ) ≤ 4*y by
      rw [Set.uIcc_of_le (by exact_mod_cast hlu)] at hy;linarith [hy.1])
    rw [log_mul (by norm_num) (by linarith)] at h4y
    have h2y := log_le_log (by norm_num : (0:ℝ)<2) hy2
    have h4 : log 4=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
    have hpos : 0 ≤ A / log y-1 := sub_nonneg.mpr ((le_div_iff₀ hly).mpr (by dsimp [A];linarith))
    rw [show v y-A*(v y/log y) = -(v y*(A/log y-1)) by ring,abs_neg,abs_mul,abs_of_nonneg hpos]
    apply (mul_le_mul_of_nonneg_right (hv y) hpos).trans
    apply (le_div_iff₀ hL).mpr
    have hdiff : (A/log y-1)*log y ≤ log 4 := by dsimp [A];field_simp;linarith
    have hly3 : A ≤ 3*log y := by dsimp [A];linarith
    have hbound : (A/log y-1)*A ≤ 3*log 4 := by nlinarith only [mul_le_mul_of_nonneg_left hly3 hpos,hdiff]
    nlinarith only [mul_le_mul_of_nonneg_right hbound hM]
  have hE := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(l:ℝ)) (b:=(u:ℝ))
    (f:=fun y => v y - A*(v y/log y)) (C:=3*log 4*M/A) (fun y hy => hp y (Set.uIoc_subset_uIcc hy))
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (hi _ _) (hdiv.const_mul A),
    intervalIntegral.integral_const_mul,abs_of_nonneg (sub_nonneg.mpr (show (l:ℝ) ≤ (u:ℝ) by exact_mod_cast hlu))] at hE
  let P := ∑ i ∈ (Finset.Ioc l u).filter Nat.Prime, v (i:ℝ)
  let I := ∫ y in (l:ℝ)..u, v y/log y
  change |P-I| ≤ _
  have htri := (abs_sub_le (A*P) (∑ i ∈ Finset.Ioc l u, v (i:ℝ)) (A*I)).trans
    (add_le_add h1 ((abs_sub_le _ (∫ y in (l:ℝ)..u, v y) _).trans (add_le_add hg hE)))
  rw [← mul_sub,abs_mul,abs_of_pos hL] at htri
  have hYlog : A ≤ (Y:ℝ) := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hUY : (u:ℝ)-l ≤ Y := (sub_le_self _ (Nat.cast_nonneg l)).trans (Nat.cast_le.mpr hu)
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  change |P-I| * A^2 ≤ _
  dsimp only [A] at *
  field_simp [hL.ne'] at htri
  nlinarith only [htri,mul_le_mul_of_nonneg_left hYlog (show 0 ≤ 4*(W.card:ℝ)*M by positivity),
    mul_le_mul_of_nonneg_left hUY (show 0 ≤ 3*log 4*M by positivity),
    mul_nonneg (show 0≤(W.card:ℝ) by positivity) (show 0 ≤ (3*log 4)*M*Y by positivity),
    mul_nonneg hC.le (show 0≤M*Y by positivity),mul_nonneg hM (Nat.cast_nonneg (α:=ℝ) Y)]

end PrimeBoxEstimate
end

noncomputable section
open Finset Real MeasureTheory
namespace PrimeBoxEstimate

private lemma short_interval_bounds {U : ℝ} (hU : 1 ≤ U) :
    let l := max 2 ⌈U/4⌉₊
    let Y := 4*l
    8 ≤ Y ∧ U ≤ (Y : ℝ) ∧ (Y : ℝ) ≤ 9*U ∧ (l:ℝ)-U/4 ≤ 2 ∧ l-⌊U/4⌋₊ ≤ 2 := by
  intro l Y
  have hc := Nat.le_ceil (U/4)
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ U/4 by linarith)
  have hf := Nat.lt_floor_add_one (U/4)
  have hfc : ⌈U/4⌉₊ ≤ ⌊U/4⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; linarith)
  have hl : (2:ℕ) ≤ l := le_max_left ..
  have hL : U/4 ≤ (l:ℝ) := hc.trans (Nat.cast_le.mpr (le_max_right ..))
  have hR : (l:ℝ) ≤ U/4+2 := by dsimp [l]; push_cast; exact max_le (by linarith) (by linarith)
  have hY : (Y:ℝ) = 4*(l:ℝ) := by dsimp [Y]; push_cast; rfl
  exact ⟨by dsimp [Y]; omega, by linarith, by linarith, by linarith, by dsimp [l]; omega⟩

theorem replace_real_window {ι : Type*} (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U z : ℝ) (P : Finset ℕ) (W : Finset ι) (F : ι → ℝ → ℕ)
      (v : ℝ → ℝ) (M : ℝ), 1 ≤ U → 1 < z → 0 ≤ M → (∀ x, |v x| ≤ M) →
      (∀ x, v x ≠ 0 → U/4 < x ∧ x ≤ U ∧ z ≤ x) →
      (∀ n : ℕ, v n ≠ 0 → (n ∈ P ↔ n.Prime)) →
      (∀ w ∈ W, Monotone (F w) ∨ Antitone (F w)) → (∀ w ∈ W, ∀ x, F w x ≤ 2) →
      (∀ x y, (∀ w ∈ W, F w x = F w y) → v x = v y) → Measurable v →
      |(∑ p ∈ P, v p) - ∫ y, v y / log y| ≤
        2*M + 2*M/log z + C*((W.card:ℝ)+1)*M*(9*U)/(log (4*(max 2 ⌈U/4⌉₊ : ℕ) : ℕ))^2 := by
  classical
  obtain ⟨C,hC,H⟩ := replace_primes_on_slice (ι:=ι) hGRH
  refine ⟨C,hC,?_⟩
  intro U z P W F v M hU hz hM hbound hs hP hF h2 hcell hm
  let l := max 2 ⌈U/4⌉₊
  let Y := 4*l
  let d := ⌊U/4⌋₊
  obtain ⟨hY,hYU,hY9,hlU,hld⟩ := short_interval_bounds hU
  change 8 ≤ Y at hY
  change U ≤ (Y:ℝ) at hYU
  change (Y:ℝ) ≤ 9*U at hY9
  change (l:ℝ)-U/4 ≤ 2 at hlU
  change l-d ≤ 2 at hld
  have hYcast : (Y:ℝ) = 4*(l:ℝ) := by dsimp [Y]; norm_cast
  have hlY : l ≤ Y := by dsimp [Y]; omega
  have hl : U/4 ≤ (l:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have hdl : d ≤ l := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ U/4)).trans hl
  have hmain := H Y l Y W F v M hY (by linarith) hlY le_rfl hM hbound hF h2 hcell hm
  let A := (Finset.Ioc d l).filter Nat.Prime
  let B := (Finset.Ioc l Y).filter Nat.Prime
  have hsum : (∑ p ∈ P, v p) = (∑ p ∈ A, v p) + ∑ p ∈ B, v p := by
    rw [← sum_union (s₁:=A) (s₂:=B) (by
      rw [disjoint_left]
      intro p ha hb
      exact (mem_Ioc.mp (mem_filter.mp hb).1).1.not_ge (mem_Ioc.mp (mem_filter.mp ha).1).2)]
    apply sum_congr_of_eq_on_inter
    · intro n hn hnot
      by_contra hn0
      obtain ⟨hx,hy,_⟩ := hs n hn0
      have hp := (hP n hn0).mp hn
      have hn1 : d < n := (Nat.floor_lt (by linarith : 0 ≤ U/4)).mpr hx
      have hn2 : n ≤ Y := by exact_mod_cast hy.trans hYU
      by_cases hh : n ≤ l
      · exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn1,hh⟩,hp⟩))
      · exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hh,hn2⟩,hp⟩))
    · intro n hn hnot
      by_contra hn0
      apply hnot
      exact (hP n hn0).mpr ((mem_union.mp hn).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2))
    · intros; rfl
  have heA : |∑ p ∈ A, v p| ≤ 2*M := by
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _p ∈ A, M := sum_le_sum fun p _ => hbound p
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           apply mul_le_mul_of_nonneg_right _ hM
           exact_mod_cast (card_filter_le ..).trans (by simpa using hld : (Finset.Ioc d l).card ≤ 2)
  let g := fun y => v y / log y
  have hg (y : ℝ) : |g y| ≤ M/log z := by
    by_cases hv : v y = 0
    · simp [g,hv,div_nonneg hM (log_pos hz).le]
    have hy := (hs y hv).2.2
    have hly := log_le_log (zero_lt_one.trans hz) hy
    rw [show |g y| = |v y| / log y by dsimp only [g]; rw [abs_div,abs_of_pos ((log_pos hz).trans_le hly)]]
    exact div_le_div₀ hM (hbound y) (log_pos hz) hly
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    apply IntervalIntegrable.mono_fun (f:=fun _ : ℝ => M/log z) intervalIntegrable_const (hm.div measurable_log).aestronglyMeasurable
    filter_upwards with y
    change |g y| ≤ |M/log z|
    rw [abs_of_nonneg (div_nonneg hM (log_pos hz).le)]; exact hg y
  have hInt : (∫ y, g y) = (∫ y in U/4..(l:ℝ), g y) + ∫ y in (l:ℝ)..(Y:ℝ), g y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_of_le (by linarith)]
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hh : y ∈ Set.Ioc (U/4) (Y:ℝ)
    · simp [hh]
    · have hv : v y = 0 := by
        by_contra hv; exact hh ⟨(hs y hv).1,(hs y hv).2.1.trans hYU⟩
      simp [hh,g,hv]
  have heI : |∫ y in U/4..(l:ℝ), g y| ≤ 2*M/log z := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=U/4) (b:=(l:ℝ)) (f:=g) (C:=M/log z) (fun y _ => hg y)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hlU (div_nonneg hM (log_pos hz).le)).trans_eq (by ring))
  change |(∑ p ∈ P, v p) - ∫ y, g y| ≤ _
  rw [hsum,hInt,show ∀ a b c d : ℝ, (a+b)-(c+d)=(a-c)+(b-d) by intros;ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add heA heI)) (hmain.trans ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY9 (by positivity)) (sq_nonneg _)

end PrimeBoxEstimate
end

noncomputable section
open Finset Real MeasureTheory
namespace PrimeBoxEstimate

private lemma absorb_endpoints {U X t C W M Y z : ℝ} (ht : 0<t) (hX : 8≤X)
    (hz : z=(2*X)^t) (hzU : z ≤ U) (hUY : U≤Y) (hC : 0≤C) (hW : 1≤W) (hM : 0≤M) :
    2*M + 2*M/log z + C*W*M*(9*U)/(log Y)^2 ≤
      (((2+2/(t*log 8))*4+9*C)/t^2)*W*M*U/(log X)^2 := by
  have hx1 : 1<X := by linarith
  have hxp := log_pos hx1
  have h8 := log_pos (by norm_num : (1:ℝ)<8)
  have hxl := log_le_log (by norm_num : (0:ℝ)<8) hX
  have hz1 : 1<z := by rw [hz];exact one_lt_rpow (by linarith) ht
  have hzlog : t*log X ≤ log z := by
    rw [hz,log_rpow (by linarith)]
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith)) ht.le
  have hu1 := hz1.trans_le hzU
  have hul := log_le_log (by linarith : 0<z) hzU
  have hyL := (hzlog.trans hul).trans (log_le_log (by linarith) hUY)
  have hs := log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0<U))
  rw [log_sqrt (by linarith)] at hs
  have hxroot : t*log X ≤ 2*Real.sqrt U := by linarith
  have hsquare := pow_le_pow_left₀ (mul_nonneg ht.le hxp.le) hxroot 2
  rw [mul_pow,mul_pow, Real.sq_sqrt (by linarith)] at hsquare
  have hden : t * log 8 ≤ log z := (mul_le_mul_of_nonneg_left hxl ht.le).trans hzlog
  let D := 2+2/(t*log 8)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hend : 2*M + 2*M/log z ≤ D*M := by
    dsimp [D]; rw [add_mul]
    apply add_le_add le_rfl
    calc 2*M/log z ≤ 2*M/(t*log 8) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
         _ = _ := by ring
  have hbase : 1 ≤ (4/t^2)*U/(log X)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hxp)]
    field_simp
    nlinarith only [hsquare]
  calc _ ≤ D*M*(W*((4/t^2)*U/(log X)^2)) + C*W*M*(9*U)/(t*log X)^2 := by
         apply add_le_add
         · exact hend.trans (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hW hbase))
         · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (mul_pos ht hxp))
             (pow_le_pow_left₀ (by positivity) hyL 2)
       _ = _ := by dsimp only [D];field_simp

theorem scaled_real_window {ι : Type*} (hGRH : Goldbach.GRH) (t : ℝ) (ht : 0<t) :
    ∃ C : ℝ, 0<C ∧ ∀ (X U : ℝ) (P : Finset ℕ) (W : Finset ι) (F : ι → ℝ → ℕ)
      (v : ℝ → ℝ) (M : ℝ), 8≤X → 0≤U → 0≤M → (∀ x, |v x| ≤ M) →
      (∀ x, v x ≠ 0 → U/4 < x ∧ x ≤ U ∧ (2*X)^t ≤ x) →
      (∀ n : ℕ, v n ≠ 0 → (n ∈ P ↔ n.Prime)) →
      (∀ w ∈ W, Monotone (F w) ∨ Antitone (F w)) → (∀ w ∈ W, ∀ x, F w x ≤ 2) →
      (∀ x y, (∀ w ∈ W, F w x = F w y) → v x = v y) → Measurable v →
      |(∑ p ∈ P, v p) - ∫ y, v y / log y| ≤ C*((W.card:ℝ)+1)*M*U/(log X)^2 := by
  obtain ⟨C,hC,H⟩ := replace_real_window (ι:=ι) hGRH
  have h8 := log_pos (by norm_num : (1:ℝ)<8)
  refine ⟨((2+2/(t*log 8))*4+9*C)/t^2,by positivity,?_⟩
  intro X U P W F v M hX hU hM hb hs hp hF h2 hc hm
  by_cases hzU : (2*X)^t ≤ U
  · have hz : 1 < (2*X)^t := one_lt_rpow (by linarith) ht
    have hy : U ≤ ((4 * (max 2 ⌈U/4⌉₊ : ℕ) : ℕ):ℝ) := by
      push_cast
      have h := Nat.le_ceil (U/4)
      have h' : (⌈U/4⌉₊:ℝ) ≤ max 2 (⌈U/4⌉₊:ℝ) := le_max_right ..
      linarith
    exact (H U ((2*X)^t) P W F v M (hz.le.trans hzU) hz hM hb hs hp hF h2 hc hm).trans
      (absorb_endpoints ht hX rfl hzU hy hC.le (by linarith [Nat.cast_nonneg (α:=ℝ) W.card]) hM)
  · have hzero (y : ℝ) : v y = 0 := by
      by_contra h; exact hzU ((hs y h).2.2.trans (hs y h).2.1)
    simp only [hzero,Finset.sum_const_zero,zero_div,integral_zero,sub_self,abs_zero]
    positivity

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Real Set
namespace PrimeBoxEstimate

private lemma slice_labels {n : ℕ} (j : Fin (n+1)) (a : Fin n → ℝ) {X t l u : ℝ}
    (hX : 8≤X) (ht : 0<t) (hl : X/4 ≤ l) (hu : u≤X) (ha : ∀ i, (2*X)^t ≤ a i)
    (W : Finset (Finset (Fin (n+1)) × ℚ)) (s : (Fin (n+1) → ℝ) → ℝ)
    (hc : ∀ x ∈ ordered (n+1) t, ∀ y ∈ ordered (n+1) t,
      (∀ w ∈ W, (((∑ i ∈ w.1, x i) < (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) < (w.2 : ℝ))) ∧
        (((∑ i ∈ w.1, x i) = (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) = (w.2 : ℝ)))) → s x = s y) :
    let z := (2*X)^t
    let V := W.disjSum (breaks a z l u)
    ∃ F : ((Finset (Fin (n+1)) × ℚ) ⊕ ℝ) → ℝ → ℕ,
      (∀ w ∈ V, Monotone (F w) ∨ Antitone (F w)) ∧ (∀ w ∈ V, ∀ x, F w x ≤ 2) ∧
      ∀ x y, (∀ w ∈ V, F w x = F w y) →
        shellScore z l u s (j.insertNth x a) = shellScore z l u s (j.insertNth y a) := by
  classical
  intro z V
  have hz : 1<z := one_lt_rpow (by linarith) ht
  let h := fun x : ℝ => log (max z x)
  have hm : Monotone h := fun _ _ hxy => log_le_log (lt_of_lt_of_le (by linarith) (le_max_left ..)) (max_le_max_left _ hxy)
  let base := j.insertNth (α:=fun _ => ℝ) 0 (fun i => log (a i))
  let b := fun x => Function.update base j (h x)
  have hbase (x : ℝ) (i : Fin (n+1)) : 0 < b x i := by
    cases i using j.succAboveCases with
    | x => simpa [b,h] using log_pos (hz.trans_le (le_max_left z x))
    | p i => simpa [b,base,Function.update_of_ne (j.succAbove_ne i)] using log_pos (hz.trans_le (ha i))
  have hsum (x) : 0 < ∑ i, b x i := sum_pos (fun i _ => hbase x i) univ_nonempty
  obtain ⟨F,hF,hF2,hFe⟩ := coordinate_walls j base W h hm hsum
  let v := fun w : (Finset (Fin (n+1)) × ℚ) ⊕ ℝ => Sum.elim F (fun r x => side (x-r)) w
  refine ⟨v,?_,?_,?_⟩
  · intro w hw
    cases w with
    | inl w => exact hF w (Finset.inl_mem_disjSum.mp hw)
    | inr r => exact Or.inl (fun _ _ hxy => side_mono (sub_le_sub_right hxy r))
  · intro w _ x
    cases w with
    | inl w => exact hF2 w _
    | inr r => change side _ ≤ 2;unfold side;split_ifs <;> decide
  · intro x y he
    have ha0 (i) := zero_lt_one.trans (hz.trans_le (ha i))
    have hap := active_slice_iff j a (z:=z) (l:=l) (u:=u) ha0
      (fun r hr => he (.inr r) (Finset.inr_mem_disjSum.mpr hr))
    by_cases hx : j.insertNth x a ∈ active z l u
    · have hy := hap.mp hx
      simp only [shellScore,indicator_of_mem hx,indicator_of_mem hy]
      apply hc _ (normalized_ordered hX ht hl hu hx) _ (normalized_ordered hX ht hl hu hy)
      have eq (w : ℝ) (hw : j.insertNth w a ∈ active z l u) :
          normalized (j.insertNth w a) = fun i => b w i / ∑ i, b w i := by
        have hw' : z ≤ w := by simpa using hw.2.1 j
        have hb (i) : b w i = log (j.insertNth (α:=fun _ => ℝ) w a i) := by
          cases i using j.succAboveCases with
          | x => simp [b,h,max_eq_right hw']
          | p i => simp [b,base]
        funext i
        simp only [hb,normalized,log_prod (fun i _ => (zero_lt_one.trans (hz.trans_le (hw.2.1 i))).ne')]
      rw [eq x hx,eq y hy]
      exact fun w hw => (hFe w x y).mp (he (.inl w) (Finset.inl_mem_disjSum.mpr hw))
    · simp [shellScore,hx,mt hap.mpr hx]

theorem marked_slice_error (n : ℕ) (hGRH : Goldbach.GRH) (t : ℝ) (ht : 0<t) :
    ∃ C : ℝ, 0<C ∧ ∀ (X l u : ℝ) (j : Fin (n+1)) (a : Fin n → ℝ)
      (W : Finset (Finset (Fin (n+1)) × ℚ)) (s : (Fin (n+1) → ℝ) → ℝ) (M : ℝ),
      8≤X → X/4 ≤ l → u≤X → (∀ i, (2*X)^t ≤ a i) → 0≤M →
      (∀ x ∈ ordered (n+1) t, |s x| ≤ M) →
      (∀ x ∈ ordered (n+1) t, ∀ y ∈ ordered (n+1) t,
        (∀ w ∈ W, (((∑ i ∈ w.1, x i) < (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) < (w.2 : ℝ))) ∧
          (((∑ i ∈ w.1, x i) = (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) = (w.2 : ℝ)))) → s x = s y) →
      let z := (2*X)^t
      let f := fun y => shellScore z l u s (j.insertNth y a)
      let P := (Finset.Icc ⌈z⌉₊ ⌊X⌋₊).filter Nat.Prime
      |(∑ p ∈ P, f p) - ∫ y, f y / log y| ≤
        C*((W.card:ℝ)+1)*M*X/(log X)^2 * (∏ i, (a i)⁻¹) := by
  classical
  obtain ⟨C,hC,H⟩ := scaled_real_window (ι:=(Finset (Fin (n+1)) × ℚ) ⊕ ℝ) hGRH t ht
  refine ⟨C*(n+4),by positivity,?_⟩
  intro X l u j a W s M hX hl hu ha hM hb hc z f P
  have hz : 1<z := one_lt_rpow (by linarith) ht
  let D := ∏ i, a i
  have hD1 : 1≤D := Finset.one_le_prod₀ (fun i _ => (hz.trans_le (ha i)).le)
  have hD : 0<D := zero_lt_one.trans_le hD1
  let U := X/D
  have hU : 0≤U := div_nonneg (by linarith) hD.le
  have hUX : U≤X := div_le_self (by linarith) hD1
  have hv (y : ℝ) (hy : f y ≠ 0) : U/4 < y ∧ y ≤ U ∧ z ≤ y := by
    have h : j.insertNth y a ∈ active z l u := by
      by_contra h;exact hy (by simp [f,shellScore,h])
    have h1 := h.2.2.1
    have h2 := h.2.2.2
    rw [Fin.prod_insertNth] at h1 h2
    exact ⟨by change X/D/4 < y; rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ hD]; change l < y*D at h1; linarith,
      (le_div_iff₀ hD).mpr (h2.trans hu),by simpa using h.2.1 j⟩
  let V := W.disjSum (breaks a z l u)
  obtain ⟨F,hF,hF2,he⟩ := slice_labels j a hX ht hl hu ha W s hc
  have hmark : (V.card:ℝ)+1 ≤ (n+4)*((W.card:ℝ)+1) := by
    have hn : (breaks a z l u).card ≤ n+3 := by
      dsimp only [breaks]
      refine (card_insert_le ..).trans ?_
      have h1 := card_insert_le (l/(∏ i, a i)) (insert (u/(∏ i, a i)) (univ.image a))
      have h2 := card_insert_le (u/(∏ i, a i)) (univ.image a)
      have h3 := card_image_le (s:=univ) (f:=a)
      simp only [card_univ,Fintype.card_fin] at h3;omega
    dsimp only [V]; rw [card_disjSum,Nat.cast_add]
    have hh : ((breaks a z l u).card:ℝ) ≤ n+3 := by exact_mod_cast hn
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) W.card),
      Nat.cast_nonneg (α:=ℝ) W.card]
  have hh := H X U P V F f M hX hU hM
    (fun y => shellScore_bound hX ht hl hu s hM hb _) hv (fun p hp => by
      obtain ⟨_,hy,hz'⟩ := hv p hp
      simp [P, Nat.ceil_le.mpr hz',Nat.le_floor_iff (by linarith : 0≤X),hy.trans hUX])
    hF hF2 he ((measurable_shellScore hX ht hl hu s (measurable_score t W s hc)).comp (by fun_prop))
  refine hh.trans ?_
  calc C*(V.card+1)*M*U/(log X)^2 ≤ C*((n+4)*((W.card:ℝ)+1))*M*U/(log X)^2 := by gcongr
       _ = _ := by dsimp only [U,D];rw [prod_inv_distrib];ring

end PrimeBoxEstimate
end

noncomputable section
open MeasureTheory Real Finset Set Filter
namespace PrimeBoxEstimate

private lemma shell_coord_upper {k : ℕ} {z l u X : ℝ} {p : Fin k → ℝ} (hz : 1≤z)
    (hu : u≤X) (hp : p ∈ active z l u) (i : Fin k) : p i ≤ X := by
  have he : p i ≤ ∏ j, p j := by simpa only [max_eq_left (hz.trans (hp.2.1 _))] using Finset.le_prod_max_one (mem_univ i) p
  exact he.trans (hp.2.2.2.trans hu)

theorem shell_comparison (n : ℕ) (hGRH : Goldbach.GRH) (t : ℝ) (ht : 0<t) (ht6 : t ≤ 1/6) :
    ∃ C : ℝ, 0<C ∧ ∀ (X l u : ℕ) (W : Finset (Finset (Fin (n+1)) × ℚ))
      (s : (Fin (n+1) → ℝ) → ℝ) (M : ℝ), 8≤X → (X:ℝ)/4 ≤ l → u≤X → 0≤M →
      (∀ x ∈ ordered (n+1) t, |s x| ≤ M) →
      (∀ x ∈ ordered (n+1) t, ∀ y ∈ ordered (n+1) t,
        (∀ w ∈ W, (((∑ i ∈ w.1, x i) < (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) < (w.2 : ℝ))) ∧
          (((∑ i ∈ w.1, x i) = (w.2 : ℝ)) ↔ ((∑ i ∈ w.1, y i) = (w.2 : ℝ)))) → s x = s y) →
      let z := (2*(X:ℝ))^t
      let f := shellScore z l u s
      let P := (Finset.Icc ⌈z⌉₊ X).filter Nat.Prime
      |(∑ p ∈ Fintype.piFinset (fun _ : Fin (n+1) => P), f (fun i => p i)) -
       ∫ x, (∏ i, logDensity z X (x i)) * f x| ≤ C*(W.card+1)*M*X/(log X)^2 := by
  classical
  obtain ⟨C,hC,H⟩ := marked_slice_error n hGRH t ht
  refine ⟨(n+1)*C*(2/t)^n,by positivity,?_⟩
  intro X l u W s M hX hl hu hM hb hc z f P
  have hXR : 8≤(X:ℝ) := by exact_mod_cast hX
  have huX : (u:ℝ) ≤ X := by exact_mod_cast hu
  have hz : 1<z := one_lt_rpow (by linarith) ht
  have hzX : z ≤ (X:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤2*(X:ℝ)) (ht6.trans (by norm_num : (1:ℝ)/6 ≤ 1/2))).trans
    rw [← Real.sqrt_eq_rpow];apply (Real.sqrt_le_iff).mpr;constructor <;> nlinarith
  let μ := atoms P
  let ν := densityMeasure (logDensity z X)
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (atoms P))
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (logDensity_integrable (b:=X) hz).2
  have hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc z (X:ℝ) := by
    change ∀ᵐ x ∂(∑ p ∈ P, Measure.dirac (p:ℝ)), _
    rw [ae_finsetSum_measure_iff]
    intro p hp; rw [ae_dirac_iff (by measurability)]
    obtain ⟨hpc,_⟩ := mem_filter.mp hp
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hpc).1),by exact_mod_cast (mem_Icc.mp hpc).2⟩
  have hν : ∀ᵐ x ∂ν, x ∈ Set.Icc z (X:ℝ) := by
    apply (ae_withDensity_iff ((logDensity_measurable ..).ennreal_ofReal)).mpr
    filter_upwards with x hx
    by_contra hh
    exact hx (by simp [logDensity,hh])
  let w := fun x : ℝ => |x|⁻¹
  have hw (γ : Measure ℝ) [IsFiniteMeasure γ] (hs : ∀ᵐ x ∂γ, x ∈ Set.Icc z (X:ℝ)) :
      Integrable w γ := by
    apply (integrable_const (μ:=γ) (1:ℝ)).mono' (by dsimp [w];fun_prop)
    filter_upwards [hs] with x hx
    have hx1 := hz.trans_le hx.1
    simpa [w,abs_of_pos (zero_lt_one.trans hx1)] using inv_le_one_of_one_le₀ hx1.le
  have hDμ : (∫ x, w x ∂μ) ≤ 2/t := by
    rw [show μ=atoms P from rfl,integral_atoms]
    simpa [w,P,z] using rough_prime_mass (X:=X) (by omega) ht
  have hDν : (∫ x, w x ∂ν) ≤ 2/t := (logDensity_budget (by linarith : 1<(X:ℝ)) ht
    (by apply Real.rpow_le_rpow (by positivity) (by linarith) ht.le : (X:ℝ)^t ≤ z) hzX).trans (by gcongr;norm_num)
  have hmf := measurable_shellScore hXR ht hl huX s (measurable_score t W s hc)
  have hi (m : ℕ) : Integrable f (Measure.pi (mixed μ ν m)) := by
    apply (integrable_const (μ:=Measure.pi (mixed μ ν m)) M).mono' hmf.aestronglyMeasurable
    exact ae_of_all _ (shellScore_bound hXR ht hl huX s hM hb)
  let B := C*((W.card:ℝ)+1)*M*X/(log X)^2
  have hBj (j : Fin (n+1)) : ∀ᵐ a ∂Measure.pi (fun i => mixed μ ν j.val (j.succAbove i)),
      |(∫ y, f (j.insertNth y a) ∂μ) - (∫ y, f (j.insertNth y a) ∂ν)| ≤ B * ∏ i, w (a i) := by
    let γ := fun i => mixed μ ν j.val (j.succAbove i)
    have ha (i : Fin n) : ∀ᵐ a ∂Measure.pi γ, a i ∈ Set.Icc z (X:ℝ) :=
      (Measure.tendsto_eval_ae_ae (μ:=γ) (i:=i)) (by dsimp only [γ,mixed];split <;> assumption)
    filter_upwards [ae_all_iff.mpr ha] with a h
    have h1 := H X l u j a W s M hXR hl huX (fun i => (h i).1) hM hb hc
    rw [show μ=atoms P from rfl,integral_atoms,show ν=densityMeasure (logDensity z X) from rfl,
      densityIntegral (logDensity_measurable ..) (logDensity_nonneg hz)]
    have he (y : ℝ) : logDensity z X y * f (j.insertNth y a) = f (j.insertNth y a)/log y := by
      by_cases hp : j.insertNth y a ∈ active z l u
      · have hy : y ∈ Set.Icc z (X:ℝ) := ⟨by simpa using hp.2.1 j, by simpa using shell_coord_upper hz.le huX hp j⟩
        simp [logDensity,hy,div_eq_mul_inv,mul_comm]
      · simp [f,shellScore,hp]
    simp_rw [he]
    simpa only [w,abs_of_pos (zero_lt_one.trans (hz.trans_le (h _).1)),P,Nat.floor_natCast] using h1
  have hh := replacement_telescope μ ν f hi B (2/t) (by dsimp [B];positivity) w (fun x => by dsimp [w]; positivity)
    (hw μ hμ) (hw ν hν) hDμ hDν hBj
  rw [integral_pi_atoms, densityIntegral_pi (logDensity_measurable ..) (logDensity_nonneg hz) (logDensity_integrable hz)] at hh
  exact hh.trans_eq (by dsimp [B];push_cast;ring)

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set
namespace PrimeBoxEstimate

def slicePoint {k : ℕ} (s : ℝ) (z : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) z (s - ∑ i, z i)

theorem integral_sum_slice {k : ℕ} (f : (Fin (k+1) → ℝ) → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ s : ℝ, ∫ z : Fin k → ℝ, f (slicePoint s z) := by
  let R := fun p : ℝ × (Fin k → ℝ) => (p.1 - ∑ i,p.2 i,p.2)
  have hR : MeasurePreserving R (volume.prod volume) (volume.prod volume) := by
    have hsk : MeasurePreserving (fun p : (Fin k → ℝ) × ℝ => (p.1,p.2 - ∑ i,p.1 i)) (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun (z : Fin k → ℝ) (t : ℝ) => t - ∑ i,z i)
        (by unfold Function.uncurry; fun_prop) (ae_of_all _ (fun z => by simpa [sub_eq_add_neg] using map_add_right_eq_self volume (-(∑ i,z i))))
    exact Measure.measurePreserving_swap.comp (hsk.comp Measure.measurePreserving_swap)
  have hinj : Function.Injective R := by
    rintro ⟨t,z⟩ ⟨u,w⟩ h
    have hzw : z = w := congrArg Prod.snd h
    subst w
    exact Prod.ext (sub_left_injective (congrArg Prod.fst h)) rfl
  have hcont : Continuous R := by dsimp [R]; fun_prop
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have hv := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)).symm
  have he (p : ℝ × (Fin k → ℝ)) : e.symm (R p) = slicePoint p.1 p.2 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [e,R,slicePoint,MeasurableEquiv.piFinSuccAbove]
    · simp [e,R,slicePoint,MeasurableEquiv.piFinSuccAbove]
  have hg : Integrable (fun p => f (e.symm (R p))) (volume.prod volume) :=
    ((hv.comp hR).integrable_comp hf.aestronglyMeasurable).mpr hf
  calc
    (∫ x, f x) = ∫ p : ℝ × (Fin k → ℝ), f (e.symm p) ∂(volume.prod volume) :=
      (hv.integral_comp' f).symm
    _ = ∫ p : ℝ × (Fin k → ℝ), f (e.symm (R p)) ∂(volume.prod volume) :=
      (hR.integral_comp (hcont.measurableEmbedding hinj) (fun p => f (e.symm p))).symm
    _ = _ := by rw [integral_prod _ hg]; simp_rw [he]

theorem slicePoint_scale {k : ℕ} (s : ℝ) (z : Fin k → ℝ) :
    slicePoint s (s • z) = s • slicePoint 1 z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [slicePoint,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_sub]
  · simp [slicePoint]

theorem normalize_slice {k : ℕ} {s : ℝ} (hs : 0 < s) (score : (Fin (k+1) → ℝ) → ℝ) :
    (∫ z : Fin k → ℝ, score (fun i => slicePoint s z i / s) *
      ∏ i, (slicePoint s z i)⁻¹) =
    s⁻¹ * ∫ z : Fin k → ℝ, score (slicePoint 1 z) * ∏ i, (slicePoint 1 z i)⁻¹ := by
  let F := fun z : Fin k → ℝ => score (fun i => slicePoint s z i / s) * ∏ i, (slicePoint s z i)⁻¹
  have H := Measure.integral_comp_smul_of_nonneg volume F s (hR := hs.le)
  simp only [Module.finrank_fin_fun,smul_eq_mul] at H
  have he (z : Fin k → ℝ) : F (s • z) =
      (s⁻¹)^(k+1) * (score (slicePoint 1 z) * ∏ i, (slicePoint 1 z i)⁻¹) := by
    dsimp only [F]
    rw [slicePoint_scale]
    simp only [Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hs.ne',mul_inv_rev,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin]
    ring
  simp_rw [he] at H
  rw [integral_const_mul] at H
  change (∫ z, F z) = _
  rw [pow_succ,inv_pow,mul_assoc] at H
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero k hs.ne')) H.symm

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set
namespace PrimeBoxEstimate

def sliceWeight {k : ℕ} (score : (Fin (k+1) → ℝ) → ℝ) (t : ℝ) (z : Fin k → ℝ) : ℝ :=
  (ordered (k+1) t).indicator score (slicePoint 1 z) * ∏ i, (slicePoint 1 z i)⁻¹

lemma ordered_coord_le_one {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {x : Fin k → ℝ}
    (hx : x ∈ ordered k t) (i : Fin k) : x i ≤ 1 := by
  rw [← hx.2.2]
  exact single_le_sum (fun j _ => ht.trans (hx.2.1 j)) (mem_univ i)

lemma abs_sliceWeight {k : ℕ} {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (score : (Fin (k+1) → ℝ) → ℝ) (hb : ∀ x ∈ ordered (k+1) t, |score x| ≤ M)
    (z : Fin k → ℝ) : |sliceWeight score t z| ≤ M*t⁻¹^(k+1) := by
  by_cases h : slicePoint 1 z ∈ ordered (k+1) t
  · simp only [sliceWeight,indicator_of_mem h,abs_mul,abs_of_nonneg (prod_nonneg fun i _ =>
      inv_nonneg.mpr (ht.le.trans (h.2.1 i)))]
    apply mul_le_mul (hb _ h) _ (prod_nonneg fun i _ => inv_nonneg.mpr (ht.le.trans (h.2.1 i))) hM
    simpa using prod_le_prod₀ (s := (Finset.univ : Finset (Fin (k+1))))
      (f := fun i => (slicePoint 1 z i)⁻¹) (g := fun _ => t⁻¹)
      (fun i _ => inv_nonneg.mpr (ht.le.trans (h.2.1 i))) (fun i _ => inv_anti₀ ht (h.2.1 i))
  · simp only [sliceWeight,indicator_of_notMem h,zero_mul,abs_zero]; positivity

theorem sliceWeight_integrable {k : ℕ} {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (score : (Fin (k+1) → ℝ) → ℝ) (hb : ∀ x ∈ ordered (k+1) t, |score x| ≤ M)
    (hscore : Measurable ((ordered (k+1) t).indicator score)) : Integrable (sliceWeight score t) := by
  let S : Set (Fin k → ℝ) := Set.Icc 0 1
  let B := M*t⁻¹^(k+1)
  have hm : Measurable (slicePoint (k := k) 1) := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [slicePoint,Fin.snoc_last]; fun_prop
    · simpa [slicePoint] using measurable_pi_apply (a := j) (X := fun _ : Fin k => ℝ)
  have hI : Integrable (S.indicator fun _ => B) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := B) (isCompact_Icc.measure_lt_top (μ := volume)).ne)
  apply hI.mono' ((hscore.comp hm).mul (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp hm).inv)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    exact abs_sliceWeight ht hM score hb z
  · have hx : slicePoint 1 z ∉ ordered (k+1) t := by
      intro h
      apply hz
      exact ⟨fun i => by simpa [slicePoint] using ht.le.trans (h.2.1 i.castSucc),
        fun i => by simpa [slicePoint] using ordered_coord_le_one ht.le h i.castSucc⟩
    simp [hx,hz]

theorem cutoff_lipschitz {k : ℕ} {t t' M : ℝ} (ht : 0 < t) (hord : t ≤ t') (hM : 0 ≤ M)
    (score : (Fin (k+2) → ℝ) → ℝ) (hb : ∀ x ∈ ordered (k+2) t, |score x| ≤ M)
    (hi : Integrable (sliceWeight score t)) (hi' : Integrable (sliceWeight score t')) :
    |(∫ z, sliceWeight score t z) - ∫ z, sliceWeight score t' z| ≤
      (t'-t)*(M*t⁻¹^(k+2)) := by
  classical
  let lo : Fin (k+1) → ℝ := fun i => if i=0 then t else 0
  let up : Fin (k+1) → ℝ := fun i => if i=0 then t' else 1
  let S := Set.Icc lo up
  have hbox : lo ≤ up := by intro i; by_cases h : i=0 <;> simp [lo,up,h,hord]
  have hvol : volume.real S = t'-t := by
    rw [measureReal_def,Real.volume_Icc_pi_toReal hbox,Fin.prod_univ_succ]
    simp [lo,up]
  let B := M*t⁻¹^(k+2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdom (z : Fin (k+1) → ℝ) :
      |sliceWeight score t z - sliceWeight score t' z| ≤ S.indicator (fun _ => B) z := by
    let x := slicePoint 1 z
    by_cases hx' : x ∈ ordered (k+2) t'
    · have hx : x ∈ ordered (k+2) t := ⟨hx'.1,fun i => hord.trans (hx'.2.1 i),hx'.2.2⟩
      simp only [sliceWeight,← show x = slicePoint 1 z from rfl,indicator_of_mem hx,
        indicator_of_mem hx',sub_self,abs_zero]
      exact Set.indicator_nonneg (fun _ _ => hB) _
    by_cases hx : x ∈ ordered (k+2) t
    · have h0 : x 0 < t' := by
        by_contra! hge
        exact hx' ⟨hx.1,fun i => hge.trans (hx.1 (Fin.zero_le i)),hx.2.2⟩
      have hz (i : Fin (k+1)) : x i.castSucc = z i := by simp [x,slicePoint]
      have hz0 : z 0 < t' := by simpa [x,slicePoint] using h0
      have hzS : z ∈ S := by
        constructor
        · intro i; have h := hx.2.1 i.castSucc; rw [hz] at h
          by_cases h' : i=0
          · simpa [lo,h'] using h
          · simpa [lo,h'] using ht.le.trans h
        · intro i; have h := ordered_coord_le_one ht.le hx i.castSucc;rw [hz] at h
          by_cases h' : i=0
          · subst i; simpa [up] using hz0.le
          · simpa [up,h'] using h
      rw [indicator_of_mem hzS]
      have hz' : sliceWeight score t' z = 0 := by simp [sliceWeight,← show x=slicePoint 1 z from rfl,hx']
      rw [hz',sub_zero]
      exact abs_sliceWeight ht hM score hb z
    · simp only [sliceWeight,← show x=slicePoint 1 z from rfl,indicator_of_notMem hx,
        indicator_of_notMem hx',zero_mul,sub_zero,abs_zero]
      exact Set.indicator_nonneg (fun _ _ => hB) _
  rw [← integral_sub hi hi']
  have hI : Integrable (S.indicator fun _ => B) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := B) (isCompact_Icc.measure_lt_top (μ := volume)).ne)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (f := fun z => sliceWeight score t z - sliceWeight score t' z) hI (ae_of_all _ hdom)).trans_eq
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,hvol]

end PrimeBoxEstimate
end

noncomputable section
open Real Set MeasureTheory
namespace PrimeBoxEstimate

theorem window_density_point {X y t B : ℝ} (hX : 8 ≤ X) (hy : X/4 ≤ y) (hyX : y ≤ X)
    (ht : 0 ≤ t) (hB : 0 ≤ B) (μ : ℝ → ℝ) (hb : |μ t| ≤ B)
    (hLip : ∀ v ≥ t, |μ v - μ t| ≤ (v-t)*B) :
    |(log X/log y)*μ (t*log (2*X)/log y) - μ t| ≤
       ((9*t*log 8+3*log 4)*B)/log X := by
  have hx : 0 < X := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hL := log_pos (show 1<X by linarith)
  have hY := log_pos (show 1<y by linarith)
  have hcmp := log_le_log hy0 hyX
  have h4y := log_le_log hx (show X ≤ 4*y by linarith)
  rw [log_mul (by norm_num) hy0.ne'] at h4y
  have h2 := log_le_log (by norm_num : (0:ℝ)<2) hy2
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have h8 : log 8 = log 2+log 4 := by rw [← log_mul (by norm_num : (2:ℝ)≠0) (by norm_num)];norm_num
  have hrel : log X ≤ 3*log y := by linarith
  let A := log X / log y
  let v := t*log (2*X)/log y
  have ha0 : 0 ≤ A := div_nonneg hL.le hY.le
  have ha1 : 1 ≤ A := (le_div_iff₀ hY).mpr (by linarith)
  have ha3 : A ≤ 3 := (div_le_iff₀ hY).mpr hrel
  have ha : (A-1)*log y ≤ log 4 := by dsimp [A]; field_simp; linarith
  have he : (v-t)*log y = t*(log (2*X)-log y) := by dsimp [v];field_simp
  have h2X := log_mul (by norm_num : (2:ℝ)≠0) hx.ne'
  have hvt : t ≤ v := by
    apply (le_div_iff₀ hY).mpr
    exact mul_le_mul_of_nonneg_left (by linarith [log_nonneg (by norm_num : (1:ℝ)≤2)]) ht
  have hv : (v-t)*log y ≤ t*log 8 := by
    rw [he]; exact mul_le_mul_of_nonneg_left (by linarith) ht
  have hA : (A-1)*log X ≤ 3*log 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hrel (sub_nonneg.mpr ha1),ha]
  have hV : (v-t)*log X ≤ 3*(t*log 8) := by
    nlinarith only [mul_le_mul_of_nonneg_left hrel (sub_nonneg.mpr hvt),hv]
  change |A*μ v-μ t| ≤ _
  rw [show A*μ v-μ t=A*(μ v-μ t)+(A-1)*μ t by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha0,abs_of_nonneg (sub_nonneg.mpr ha1)]
  apply (le_div_iff₀ hL).mpr
  have h1 := mul_le_mul ha3 (hLip v hvt) (abs_nonneg _) (by norm_num : (0:ℝ)≤3)
  have h2' := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ha1)
  nlinarith only [mul_le_mul_of_nonneg_right (add_le_add h1 h2') hL.le,
    mul_le_mul_of_nonneg_right hA hB,mul_le_mul_of_nonneg_right hV hB]

end PrimeBoxEstimate
end

noncomputable section
open Finset Set MeasureTheory
namespace PrimeBoxEstimate

theorem sliceWeight_mass {k : ℕ} {t M : ℝ} (ht : 0<t) (hM : 0≤M)
    (score : (Fin (k+1) → ℝ) → ℝ) (hb : ∀ x ∈ ordered (k+1) t, |score x| ≤ M) :
    |∫ z, sliceWeight score t z| ≤ M*t⁻¹^(k+1) := by
  let S : Set (Fin k → ℝ) := Set.Icc 0 1
  have hs : ∀ z ∉ S, sliceWeight score t z = 0 := by
    intro z hz
    have hx : slicePoint 1 z ∉ ordered (k+1) t := by
      intro h; apply hz
      exact ⟨fun i => by simpa [slicePoint] using ht.le.trans (h.2.1 i.castSucc),
        fun i => by simpa [slicePoint] using ordered_coord_le_one ht.le h i.castSucc⟩
    simp [sliceWeight,hx]
  have he : (∫ z, sliceWeight score t z) = ∫ z in S, sliceWeight score t z := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae; filter_upwards with z
    change sliceWeight score t z = S.indicator (sliceWeight score t) z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz,hs z hz]
  rw [he,← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun z _ => abs_sliceWeight ht hM score hb z)).trans_eq
  have hbox : (0 : Fin k → ℝ) ≤ 1 := zero_le_one
  have hv : volume.real S = 1 := by
    rw [measureReal_def,Real.volume_Icc_pi_toReal hbox];simp
  rw [hv,mul_one]

theorem moving_slice_density {k : ℕ} {t M X y : ℝ} (ht : 0<t) (hM : 0≤M)
    (hX : 8≤X) (hy : X/4≤y) (hyX : y≤X)
    (score : (Fin (k+2) → ℝ) → ℝ) (hb : ∀ x ∈ ordered (k+2) t, |score x| ≤ M)
    (hm : Measurable ((ordered (k+2) t).indicator score)) :
    |(Real.log X/Real.log y) * (∫ z, sliceWeight score (t*Real.log (2*X)/Real.log y) z) -
        (∫ z, sliceWeight score t z)| ≤
      ((9*t*Real.log 8+3*Real.log 4)*(M*t⁻¹^(k+2)))/Real.log X := by
  apply window_density_point hX hy hyX ht.le (by positivity) (fun s => ∫ z, sliceWeight score s z)
    (sliceWeight_mass ht hM score hb)
  intro v hv
  rw [abs_sub_comm]
  have hsub : ordered (k+2) v ⊆ ordered (k+2) t := fun _ h => ⟨h.1,fun i => hv.trans (h.2.1 i),h.2.2⟩
  have he : (ordered (k+2) v).indicator score =
      (ordered (k+2) v).indicator ((ordered (k+2) t).indicator score) := by
    funext x
    by_cases hx : x ∈ ordered (k+2) v
    · simp [hx,hsub hx]
    · simp [hx]
  apply cutoff_lipschitz ht hv hM score hb (sliceWeight_integrable ht hM score hb hm)
  apply sliceWeight_integrable (ht.trans_le hv) hM score (fun x hx => hb x (hsub hx))
  rw [he]
  exact hm.indicator (measurable_ordered _ _)

theorem moving_slice_window {k : ℕ} {t M X l u : ℝ} (ht : 0<t) (hM : 0≤M)
    (hX : 8≤X) (hl : X/4≤l) (hlu : l≤u) (hu : u≤X)
    (score : (Fin (k+2) → ℝ) → ℝ) (hb : ∀ x ∈ ordered (k+2) t, |score x| ≤ M)
    (hm : Measurable ((ordered (k+2) t).indicator score))
    (hi : IntervalIntegrable (fun y => (Real.log X/Real.log y) *
      (∫ z, sliceWeight score (t*Real.log (2*X)/Real.log y) z)) volume l u) :
    |(∫ y in l..u, (Real.log X/Real.log y) *
      (∫ z, sliceWeight score (t*Real.log (2*X)/Real.log y) z)) -
      (u-l)*(∫ z, sliceWeight score t z)| ≤
      ((9*t*Real.log 8+3*Real.log 4)*(M*t⁻¹^(k+2)))*X/Real.log X := by
  let μ := ∫ z, sliceWeight score t z
  let f := fun y => (Real.log X/Real.log y) * (∫ z, sliceWeight score (t*Real.log (2*X)/Real.log y) z)
  let B := (9*t*Real.log 8+3*Real.log 4)*(M*t⁻¹^(k+2))
  have hpoint (y : ℝ) (hy : y ∈ Set.uIoc l u) : ‖f y-μ‖ ≤ B/Real.log X := by
    rw [Set.uIoc_of_le hlu] at hy
    exact moving_slice_density ht hM hX (hl.trans hy.1.le) (hy.2.trans hu) score hb hm
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,abs_of_nonneg (sub_nonneg.mpr hlu)] at hh
  apply hh.trans
  calc B/Real.log X*(u-l) ≤ B/Real.log X*X :=
         mul_le_mul_of_nonneg_left (by linarith) (by have hx := Real.log_pos (show 1<X by linarith); dsimp [B]; positivity)
       _ = _ := by ring

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set
namespace PrimeBoxEstimate

theorem shell_integral {k : ℕ} (H : ℝ → ℝ) (hH : ∀ s ≤ 0, H s = 0)
    (score : (Fin (k+1) → ℝ) → ℝ)
    (hi : Integrable (fun x : Fin (k+1) → ℝ => H (∑ i, x i) *
      (score (fun i => x i / ∑ j, x j) * ∏ i, (x i)⁻¹))) :
    (∫ x : Fin (k+1) → ℝ, H (∑ i,x i) * (score (fun i => x i / ∑ j,x j) * ∏ i,(x i)⁻¹)) =
    (∫ s : ℝ, H s / s) * ∫ z : Fin k → ℝ, score (slicePoint 1 z) * ∏ i,(slicePoint 1 z i)⁻¹ := by
  rw [integral_sum_slice _ hi, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with s
  have hsum (z : Fin k → ℝ) : (∑ i, slicePoint s z i) = s := by
    rw [Fin.sum_univ_castSucc]
    simp [slicePoint]
  simp only [hsum]
  rw [integral_const_mul]
  by_cases hs : 0 < s
  · rw [normalize_slice hs,div_eq_mul_inv,mul_assoc]
  · simp [hH s (le_of_not_gt hs)]

theorem exp_density {k : ℕ} (F : (Fin k → ℝ) → ℝ) :
    (∫ p in {p : Fin k → ℝ | ∀ i, 0 < p i}, F (fun i => Real.log (p i)) * ∏ i, (Real.log (p i))⁻¹) =
      ∫ x : Fin k → ℝ, Real.exp (∑ i, x i) * (F x * ∏ i, (x i)⁻¹) := by
  classical
  let E (x : Fin k → ℝ) (i : Fin k) := Real.exp (x i)
  let D := fun (x : Fin k → ℝ) => ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.toSpanSingleton ℝ (E x i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i)
  have hD (x : Fin k → ℝ) : HasFDerivAt E (D x) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact (Real.hasDerivAt_exp (x i)).hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have hd (x : Fin k → ℝ) : (D x).det = ∏ i, Real.exp (x i) := by
    simp only [D,E,ContinuousLinearMap.det_pi,ContinuousLinearMap.det_toSpanSingleton]
  have hE : Function.Injective E := fun x y h => funext (fun i => Real.exp_injective (congrFun h i))
  have him : E '' univ = {p : Fin k → ℝ | ∀ i, 0 < p i} := by
    ext p
    constructor
    · rintro ⟨x,_,rfl⟩; exact fun i => Real.exp_pos _
    · intro hp; exact ⟨fun i => Real.log (p i),mem_univ _,funext fun i => Real.exp_log (hp i)⟩
  rw [← him,integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (hD x).hasFDerivWithinAt) hE.injOn, setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with x
  simp only [hd,E,Real.log_exp,Real.exp_sum,smul_eq_mul]
  rw [abs_of_nonneg (prod_nonneg fun i _ => (Real.exp_pos (x i)).le)]

end PrimeBoxEstimate
end
