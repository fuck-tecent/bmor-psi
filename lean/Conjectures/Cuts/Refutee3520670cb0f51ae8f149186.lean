import Mathlib
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval

open Finset
namespace JutilaJump
noncomputable section
def common (p : ℕ) : ℝ := 1 - 1 / (((p:ℝ)-1)^2)
def corr (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)
def sing (P k : ℕ) : ℝ := 2 * (∏ p ∈ (Icc 3 P).filter Nat.Prime, common p) *
  ∏ p ∈ (Icc 3 P).filter (fun p => Nat.Prime p ∧ p ∣ k), corr p

theorem integer_product {P : ℕ} (hP : 2 ≤ P) :
    (∏ p ∈ Icc 3 P, common p) = (P:ℝ)/(2*((P:ℝ)-1)) := by
  induction P, hP using Nat.le_induction with
  | base => norm_num [common]
  | succ P hP ih =>
    rw [prod_Icc_succ_top (by omega) common, ih]
    unfold common
    push_cast
    have h : (2:ℝ) ≤ P := by exact_mod_cast hP
    have hp : (P:ℝ) ≠ 0 := by linarith
    have hm : (P:ℝ)-1 ≠ 0 := by linarith
    simp only [add_sub_cancel_right]
    field_simp
    ring

theorem sing_lower {P : ℕ} (hP : 2 ≤ P) (k : ℕ) : 1 ≤ sing P k := by
  have h : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hb : (1:ℝ)/2 ≤ ∏ p ∈ (Icc 3 P).filter Nat.Prime, common p := calc
    _ ≤ (P:ℝ)/(2*((P:ℝ)-1)) := by apply (le_div_iff₀ (by linarith)).mpr; linarith
    _ = ∏ p ∈ Icc 3 P, common p := (integer_product hP).symm
    _ ≤ _ := prod_le_prod_of_subset_of_le_one₀ (filter_subset ..)
      (fun p hp => by
        have hp' : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
        unfold common
        apply sub_nonneg.mpr
        apply (div_le_one (sq_pos_of_pos (by linarith : (0:ℝ) < p-1))).mpr
        nlinarith [sq_nonneg ((p:ℝ)-3)])
      (fun _ _ _ => by unfold common; apply sub_le_self; positivity)
  have hc : 1 ≤ ∏ p ∈ (Icc 3 P).filter (fun p => Nat.Prime p ∧ p ∣ k), corr p := by
    apply one_le_prod₀
    intro p hp
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le (by linarith) hc

theorem jump {p : ℕ} (hp : 3 ≤ p) (prime : (p+1).Prime) (k : ℕ) :
    1 / ((p:ℝ)+1)^2 ≤ |sing (p+1) k - sing p k| := by
  classical
  have notin : p+1 ∉ Icc 3 p := by simp
  have hi : Icc 3 (p+1) = insert (p+1) (Icc 3 p) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have pos : (3:ℝ) ≤ p := by exact_mod_cast hp
  have old := sing_lower (P:=p) (by omega) k
  have hm : (p:ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hg : 1 / ((p:ℝ)+1)^2 ≤ 1 / (p:ℝ)^2 := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  by_cases hd : p+1 ∣ k
  · have he : sing (p+1) k - sing p k = sing p k / p := by
      have factor : common (p+1)*corr (p+1) = 1+1/(p:ℝ) := by
        unfold common corr
        push_cast
        rw [show (p:ℝ)+1-2 = p-1 by ring, add_sub_cancel_right]
        field_simp
        ring
      have hrec : sing (p+1) k = sing p k * (common (p+1)*corr (p+1)) := by
        unfold sing
        simp [hi, Finset.filter_insert, prime, hd, notin]; ring
      rw [hrec, factor]
      ring
    rw [he, abs_of_nonneg (by positivity)]
    refine hg.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right old (sq_nonneg (p:ℝ)), sq_nonneg ((p:ℝ)-1)]
  · have he : sing (p+1) k - sing p k = -(sing p k / (p:ℝ)^2) := by
      unfold sing
      simp [hi, Finset.filter_insert, prime, hd, notin, common]
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity)]
    exact hg.trans (div_le_div_of_nonneg_right old (sq_nonneg _))

end
end JutilaJump

namespace JutilaJump
open MeasureTheory Finset KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
noncomputable section
def wave (n : ℕ) (x : ℝ) : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ))
def phase (k : ℕ) (x : ℝ) : ℂ := Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(x:ℂ))
def S (N : ℕ) (x : ℝ) : ℂ := ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n:ℂ)*wave n x
def coeff (E : Set ℝ) (N k : ℕ) : ℂ := ∫ x in E, S N x ^ 2 * phase k x

theorem wave_ee (n : ℕ) (x : ℝ) : wave n x = ee ((n:ℝ)*x) := by
  unfold wave ee; push_cast; ring_nf
theorem phase_norm (k : ℕ) (x : ℝ) : ‖phase k x‖ = 1 := by
  rw [show phase k x = ee (-(k:ℝ)*x) by unfold phase ee; push_cast; ring_nf, norm_ee]
theorem S_cont (N : ℕ) : Continuous (S N) := by
  unfold S wave
  fun_prop
theorem energy (N : ℕ) : (∫ x in Set.Icc (0:ℝ) 1, ‖S N x‖^2) ≤ (N:ℝ)*Real.log N^2 := by
  have pv (s : Finset ℕ) (c : ℕ → ℂ) :
      (∫ x in (0:ℝ)..1, ‖∑ n ∈ s, c n * ee ((n:ℝ)*x)‖^2) = ∑ n ∈ s, ‖c n‖^2 := by
    have hi : ∀ a ∈ s, ∀ b ∈ s, (a:ℤ) = b → a=b := fun _ _ _ _ h => by exact_mod_cast h
    simpa only [Finset.sum_image hi, Int.toNat_natCast, Int.cast_natCast] using
      (parseval_trig_poly_unit (I := s.image (fun n : ℕ => (n:ℤ))) (fun z => c z.toNat))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [S, wave_ee]
  rw [pv]
  calc _ ≤ ∑ _n ∈ Icc 1 N, Real.log (N:ℝ)^2 := by
          apply sum_le_sum
          intro n hn
          obtain ⟨h1,h2⟩ := mem_Icc.mp hn
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
            (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))) 2
       _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

theorem update_bound (E : Set ℝ) (hE : E ⊆ Set.Icc 0 1) (N k : ℕ) {T : ℝ} (hT : 0<T) :
    ‖coeff E (N+1) k - coeff E N k‖ ≤
      (N:ℝ)*Real.log N^2/T + (T+1)*Real.log ((N+1:ℕ):ℝ)^2 := by
  let w := Real.log ((N+1:ℕ):ℝ)
  let U := Set.Icc (0:ℝ) 1
  let f := fun n x => S n x ^ 2 * phase k x
  let g := fun x => ‖S N x‖^2 / T + (T+1)*w^2
  have cf (n : ℕ) : Continuous (f n) := by
    exact ((S_cont n).pow 2).mul (by unfold phase; fun_prop)
  have cg : Continuous g := by
    exact (((S_cont N).norm.pow 2).div_const T).add continuous_const
  have iF (n : ℕ) : IntegrableOn (f n) E := ((cf n).integrableOn_Icc).mono_set hE
  have hn : 0 ≤ w := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N+1 by omega))
  have point (x : ℝ) : ‖f (N+1) x - f N x‖ ≤ g x := by
    let d := (ArithmeticFunction.vonMangoldt (N+1):ℂ)*wave (N+1) x
    have hd : ‖d‖ ≤ w := by
      dsimp [d]; rw [norm_mul,wave_ee,norm_ee,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log
    have step : S (N+1) x = S N x + d := by
      unfold S; rw [sum_Icc_succ_top (by omega)]
    dsimp only [f]
    rw [← sub_mul,norm_mul,phase_norm,mul_one,step,
      show (S N x + d)^2 - S N x ^2 = 2*S N x*d + d^2 by ring]
    calc _ ≤ ‖2*S N x*d‖ + ‖d^2‖ := norm_add_le .. 
         _ = 2*‖S N x‖*‖d‖+‖d‖^2 := by simp [norm_pow]
         _ ≤ 2*‖S N x‖*w+w^2 := by gcongr
         _ ≤ g x := by
           dsimp [g]
           field_simp
           nlinarith [sq_nonneg (‖S N x‖-T*w)]
  change ‖(∫ x in E, f (N+1) x) - (∫ x in E, f N x)‖ ≤ _
  rw [← integral_sub (iF _) (iF _)]
  calc _ ≤ ∫ x in E, ‖f (N+1) x - f N x‖ := norm_integral_le_integral_norm _
       _ ≤ ∫ x in E, g x := integral_mono ((iF _).sub (iF _)).norm ((cg.integrableOn_Icc).mono_set hE) point
       _ ≤ ∫ x in U, g x := setIntegral_mono_set (cg.integrableOn_Icc)
          (Filter.Eventually.of_forall fun x => by dsimp [g]; positivity) (Filter.Eventually.of_forall hE)
       _ = (∫ x in U, ‖S N x‖^2) / T + (T+1)*w^2 := by
          have ci : Continuous (fun x => ‖S N x‖^2 / T) := ((S_cont N).norm.pow 2).div_const T
          dsimp only [g]
          rw [integral_add (ci.integrableOn_Icc) (continuous_const.integrableOn_Icc),
            integral_div, setIntegral_const]
          simp [U]
       _ ≤ _ := by gcongr; exact energy N

end
end JutilaJump

namespace JutilaJump
open Filter Real
noncomputable section
structure Grid (C : ℝ) where
  p : ℕ
  N : ℕ
  X : ℕ
  H : ℕ
  prime : p.Prime
  large : 16 ≤ p
  hX : 16 ≤ X
  eqN : X+H = N
  length : H+1 ≤ X
  width : X ≤ 2*H
  bigX : 128*(p:ℝ)^10 ≤ X
  bigP : 16384*C < (p:ℝ)^2
  loLog : (p:ℝ)/2 ≤ log X
  hiLog : log ((N+1:ℕ):ℝ) ≤ 2*p
  cut0 : max 3 ⌊log (N:ℝ)⌋₊ = p-1
  cut1 : max 3 ⌊log ((N+1:ℕ):ℝ)⌋₊ = p

theorem grid_exists (C : ℝ) : Nonempty (Grid C) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_exp_div_pow_atTop 10).eventually_ge_atTop 256)
  obtain ⟨m,hm⟩ := exists_nat_gt (max M (max 16 (16384*C)))
  obtain ⟨p,hmp,prime⟩ := Nat.exists_infinite_primes m
  have bounds : max M (max 16 (16384*C)) < (p:ℝ) := hm.trans_le (by exact_mod_cast hmp)
  have hp16 : (16:ℝ) ≤ p := le_trans (le_trans (le_max_left ..) (le_max_right ..)) bounds.le
  have hp0 : (0:ℝ) < p := by linarith
  have hpC : 16384*C < (p:ℝ) := lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) bounds
  have expbig : 256*(p:ℝ)^10 ≤ exp (p:ℝ) :=
    (le_div_iff₀ (pow_pos hp0 10)).mp (hM _ ((le_max_left ..).trans bounds.le))
  let L := ⌈exp (p:ℝ)⌉₊
  let N := L-1
  let X := N/2+1
  let H := N-X
  have hL : exp (p:ℝ) ≤ (L:ℝ) := Nat.le_ceil _
  have hL' : (L:ℝ) < exp (p:ℝ)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have ep := add_one_le_exp (p:ℝ)
  have hLn : 17 ≤ L := by exact_mod_cast (show (17:ℝ) ≤ L by linarith)
  have hN1 : N+1 = L := by dsimp [N]; omega
  have eN : (N:ℝ)+1 = (L:ℝ) := by exact_mod_cast hN1
  have bigL : 64 ≤ L := by
    exact_mod_cast (show (64:ℝ) ≤ L by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ p by linarith) (n:=10)])
  have hX : 16 ≤ X := by dsimp [X,N]; omega
  have eqN : X+H = N := by dsimp [X,H,N]; omega
  have length : H+1 ≤ X := by dsimp [X,H]; omega
  have width : X ≤ 2*H := by dsimp [H,X,N]; omega
  have LX : L ≤ 2*X := by dsimp [X,N]; omega
  have rLX : (L:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast LX
  have hex : exp ((p:ℝ)-1) * exp 1 = exp (p:ℝ) := by rw [← exp_add]; congr 1; ring
  have e2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have past : exp ((p:ℝ)-1) ≤ (X:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left e2 (exp_pos ((p:ℝ)-1)).le]
  have hlx : (p:ℝ)-1 ≤ log X := (le_log_iff_exp_le (by positivity)).mpr past
  have xN : X ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hLpos : (0:ℝ) < L := by positivity
  have hbefore : (p:ℝ)-1 ≤ log N := hlx.trans (log_le_log (by positivity) (by exact_mod_cast xN))
  have hbefore' : log N < (p:ℝ) := (log_lt_iff_lt_exp hNpos).mpr (by linarith)
  have hafter : (p:ℝ) ≤ log L := (le_log_iff_exp_le hLpos).mpr hL
  have hafter' : log L < (p:ℝ)+1 := by
    apply (log_lt_iff_lt_exp hLpos).mpr
    rw [exp_add]
    nlinarith [mul_le_mul_of_nonneg_left e2 (exp_pos (p:ℝ)).le]
  have hpn : 16 ≤ p := by exact_mod_cast hp16
  have pc : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have f0 : ⌊log (N:ℝ)⌋₊ = p-1 := by
    apply (Nat.floor_eq_iff (by linarith : 0 ≤ log (N:ℝ))).mpr
    rw [pc]; exact ⟨hbefore, by linarith⟩
  have f1 : ⌊log (L:ℝ)⌋₊ = p := (Nat.floor_eq_iff (by linarith)).mpr ⟨hafter,hafter'⟩
  refine ⟨⟨p,N,X,H,prime,hpn,hX,eqN,length,width,by linarith,?_,by linarith,?_,?_,?_⟩⟩
  · nlinarith [sq_nonneg ((p:ℝ)-1)]
  · rw [hN1]; linarith
  · rw [f0]; omega
  · rw [hN1,f1]; omega

end
end JutilaJump

open Finset Real
namespace JutilaJump
noncomputable section
def evens (X N : ℕ) := (Ioc X N).filter (fun k : ℕ => 2 ∣ k)

theorem many_evens {X H N : ℕ} (hx : 16 ≤ X) (hw : X ≤ 2*H) (he : X+H=N) :
    (X:ℝ)/8 ≤ ((evens X N).card:ℝ) := by
  let f := fun i : ℕ => 2*(X/2+1+i)
  have count : (range (X/4)).card ≤ (evens X N).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' := mem_range.mp hi
      apply mem_filter.mpr
      exact ⟨mem_Ioc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, dvd_mul_right ..⟩
    · intro i _ j _ hij
      dsimp [f] at hij; omega
  rw [card_range] at count
  have nat : X ≤ 8*(evens X N).card := by omega
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show X ≤ (evens X N).card*8 by omega))

theorem scale_update {C : ℝ} (g : Grid C) :
    (g.N:ℝ)*log g.N^2/(g.p:ℝ)^6 + ((g.p:ℝ)^6+1)*log ((g.N+1:ℕ):ℝ)^2 ≤
      ((g.X:ℝ)/(g.p:ℝ)^2)/2 := by
  let p : ℝ := g.p
  let X : ℝ := g.X
  have p16 : (16:ℝ) ≤ p := by dsimp [p]; exact_mod_cast g.large
  have p0 : 0 < p := by linarith
  have p1 : 1 ≤ p := by linarith
  have x0 : 0 ≤ X := Nat.cast_nonneg _
  have huge : 128*p^10 ≤ X := g.bigX
  have hN : g.N ≤ 2*g.X := by have := g.eqN; have := g.length; omega
  have npos : 1 ≤ g.N := by have := g.hX; have := g.eqN; omega
  have nle : (g.N:ℝ) ≤ 2*X := by dsimp [X]; exact_mod_cast hN
  have log0 : 0 ≤ log g.N := log_nonneg (by exact_mod_cast npos)
  have log1 : 0 ≤ log ((g.N+1:ℕ):ℝ) := log_nonneg (by exact_mod_cast (show 1≤g.N+1 by omega))
  have l1 : log ((g.N+1:ℕ):ℝ) ≤ 2*p := g.hiLog
  have l0 : log g.N ≤ 2*p := (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ g.N)).trans l1
  have a : (g.N:ℝ)*log g.N^2/p^6 ≤ X/(4*p^2) := calc
    _ ≤ (2*X)*(2*p)^2/p^6 := by gcongr
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h32 : 32 ≤ p^2 := by nlinarith [sq_nonneg (p-16)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h32) (mul_nonneg x0 (pow_nonneg p0.le 4))]
  have b : (p^6+1)*log ((g.N+1:ℕ):ℝ)^2 ≤ X/(4*p^2) := calc
    _ ≤ (2*p^6)*(2*p)^2 := by gcongr; linarith [one_le_pow₀ p1 (n:=6)]
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [huge, pow_nonneg p0.le 10]
  change _ ≤ (X/p^2)/2
  linarith only [a,b,show X/(4*p^2)+X/(4*p^2) = (X/p^2)/2 by ring]

theorem budget {C : ℝ} (hc : 0 < C) (g : Grid C) :
    2*C*(g.X:ℝ)^3 / (log g.X)^6 < ((g.X:ℝ)/8)*(((g.X:ℝ)/(g.p:ℝ)^2)^2/8) := by
  let p : ℝ := g.p
  let X : ℝ := g.X
  let L : ℝ := log g.X
  have h1 : (16:ℝ) ≤ p := by change (16:ℝ) ≤ g.p; exact_mod_cast g.large
  have h2 : (16:ℝ) ≤ X := by dsimp [X]; exact_mod_cast g.hX
  have hp : 0<p := by linarith
  have hx : 0<X := by linarith
  have hL : p/2 ≤ L := g.loLog
  have hl : 0<L := by linarith
  have hb : 16384*C < p^2 := g.bigP
  have hb' : 8192*C < p^2 := by linarith
  have six : (p/2)^6 ≤ L^6 := by gcongr
  have hmain : 128*C*p^4 < L^6 := by
    nlinarith only [six, mul_pos (sub_pos.mpr hb') (pow_pos hp 4)]
  change 2*C*X^3/L^6 < X/8*((X/p^2)^2/8)
  field_simp
  nlinarith only [hmain]

theorem two_errors (u v a b : ℂ) (d : ℝ) (hd : 0 ≤ d) (hmain : d ≤ ‖b-a‖)
    (hstep : ‖v-u‖ ≤ d/2) : d^2/8 ≤ ‖u-a‖^2 + ‖v-b‖^2 := by
  have h1 := dist_triangle b v u
  have h2 := dist_triangle b u a
  rw [dist_comm b v] at h1
  simp only [dist_eq_norm] at h1 h2
  have h3 : d/2 ≤ ‖u-a‖+‖v-b‖ := by linarith
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ d/2) h3 2
  nlinarith [sq_nonneg (‖u-a‖-‖v-b‖)]

end
end JutilaJump

namespace JutilaJump
open Finset Real MeasureTheory
open scoped Classical
noncomputable section
def arcs (B : ℝ) (X : ℕ) : Set ℝ :=
  let Q : ℕ := max 1 ⌊(log X)^B⌋₊
  {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ ∃ q ∈ Icc 1 Q, ∃ a ∈ Icc 0 q,
    Nat.Coprime a q ∧ |α-(a:ℝ)/(q:ℝ)| ≤ (Q:ℝ)/(X:ℝ)}
def cutoff (N : ℕ) := max 3 ⌊log (N:ℝ)⌋₊
def err (E : Set ℝ) (N P k : ℕ) : ℝ := ‖coeff E N k - ((sing P k*(k:ℝ):ℝ):ℂ)‖^2
def Fits (B C : ℝ) : Prop := ∀ (X H : ℕ), 16 ≤ X → (X:ℝ)^((1:ℝ)/3+1/6) ≤ H → H ≤ X →
    (∑ k ∈ evens X (X+H), err (arcs B X) (X+H) (cutoff (X+H)) k) ≤
      C*(H:ℝ)*(X:ℝ)^2*((log X)^(-(6:ℝ)))

theorem incompatible (B C : ℝ) (hc : 0 < C) (hf : Fits B C) : False := by
  obtain ⟨g⟩ := grid_exists C
  let E := arcs B g.X
  let d := (g.X:ℝ)/(g.p:ℝ)^2
  let a := fun k => err E g.N (g.p-1) k
  let b := fun k => err E (g.N+1) g.p k
  let s := evens g.X g.N
  let t := evens g.X (g.N+1)
  have hx := g.hX
  have hw := g.width
  have he := g.eqN
  have len := g.length
  have hp16 := g.large
  have hp : (0:ℝ) < g.p := by exact_mod_cast (show 0 < g.p by omega)
  have hE : E ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1,h.2.1⟩
  have hfloor (k : ℕ) : 1/(g.p:ℝ)^2 ≤ |sing g.p k-sing (g.p-1) k| := by
    have hsucc : g.p-1+1 = g.p := by omega
    have pc : ((g.p-1:ℕ):ℝ)+1 = (g.p:ℝ) := by exact_mod_cast hsucc
    have hj := jump (p:=g.p-1) (by omega) (hsucc ▸ g.prime) k
    rw [pc,hsucc] at hj
    exact hj
  have per (k : ℕ) (hk : k ∈ s) : d^2/8 ≤ a k+b k := by
    have hXk := (mem_Ioc.mp (mem_filter.mp hk).1).1
    have hXkr : (g.X:ℝ) ≤ k := by exact_mod_cast hXk.le
    apply two_errors _ _ _ _ d (by dsimp [d]; positivity)
    · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_mul,abs_mul]
      simp only [abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      calc d = (1/(g.p:ℝ)^2)*(g.X:ℝ) := by dsimp [d]; ring
           _ ≤ _ := mul_le_mul (hfloor k) hXkr (Nat.cast_nonneg _) (abs_nonneg _)
    · exact (update_bound E hE g.N k (T:=(g.p:ℝ)^6) (by positivity)).trans (scale_update g)
  have st : s ⊆ t := by
    intro k hk
    obtain ⟨hm,hd⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans (Nat.le_succ _)⟩,hd⟩
  have left : (g.X:ℝ)/8*(d^2/8) ≤ (∑ k ∈ s,a k)+(∑ k ∈ t,b k) := calc
    _ ≤ (s.card:ℝ)*(d^2/8) := mul_le_mul_of_nonneg_right (many_evens hx hw he) (by positivity)
    _ = ∑ _k ∈ s, d^2/8 := by simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ s, (a k+b k) := sum_le_sum per
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (f:=b) st (fun i _ _ => sq_nonneg _))
  have minH : (g.X:ℝ)^((1:ℝ)/3+1/6) ≤ g.H := by
    rw [show (1:ℝ)/3+1/6 = 1/2 by norm_num, ← sqrt_eq_rpow, sqrt_le_iff]
    constructor
    · positivity
    · have h2 : 2 ≤ g.H := by omega
      have hr : (2:ℝ) ≤ g.H := by exact_mod_cast h2
      have hw' : (g.X:ℝ) ≤ 2*(g.H:ℝ) := by exact_mod_cast hw
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg g.H)]
  have low := hf g.X g.H hx minH (by omega)
  have next := hf g.X (g.H+1) hx (minH.trans (by exact_mod_cast Nat.le_succ g.H)) len
  rw [he,show cutoff g.N = g.p-1 from g.cut0] at low
  rw [show g.X+(g.H+1)=g.N+1 by omega,show cutoff (g.N+1) = g.p from g.cut1] at next
  have low' : (∑ k ∈ s,a k) ≤ _ := low
  have next' : (∑ k ∈ t,b k) ≤ _ := next
  have joined := left.trans (add_le_add low' next')
  have logpos : 0 < log (g.X:ℝ) := log_pos (by exact_mod_cast (show 1<g.X by omega))
  rw [rpow_neg logpos.le,show (log (g.X:ℝ))^(6:ℝ) = (log (g.X:ℝ))^6 from rpow_natCast _ 6] at joined
  have right : C*(g.H:ℝ)*(g.X:ℝ)^2*((log g.X)^6)⁻¹ +
        C*((g.H+1:ℕ):ℝ)*(g.X:ℝ)^2*((log g.X)^6)⁻¹ ≤ 2*C*(g.X:ℝ)^3/(log g.X)^6 := by
    have h1 : (g.H:ℝ) ≤ g.X := by exact_mod_cast (show g.H ≤ g.X by omega)
    have h2 : ((g.H+1:ℕ):ℝ) ≤ g.X := by exact_mod_cast len
    calc _ ≤ C*(g.X:ℝ)*(g.X:ℝ)^2*((log g.X)^6)⁻¹ + C*(g.X:ℝ)*(g.X:ℝ)^2*((log g.X)^6)⁻¹ := by gcongr
         _ = _ := by ring
  exact (not_lt_of_ge (joined.trans right)) (budget hc g)

end
end JutilaJump

theorem JutilaJump.refute_from_fits (block : ∀ B C : ℝ, 0 < C → JutilaJump.Fits B C → False) : ¬ (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (X H : ℕ), 16 ≤ X → ((X : ℝ) ^ ((1 : ℝ) / 3 + ε)) ≤ (H : ℝ) → H ≤ X →
      let Q : ℕ := max 1 (Nat.floor ((Real.log (X : ℝ)) ^ B));
      let major_arcs : Set ℝ := {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.Icc 0 q,
          Nat.Coprime a q ∧ |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
      let S : ℝ → ℂ := fun α =>
        ∑ n ∈ Finset.Icc 1 (X + H),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
      let P : ℕ := max 3 (Nat.floor (Real.log ((X + H : ℕ) : ℝ)));
      let sing : ℕ → ℝ := fun k =>
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
        ‖MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
          (fun α : ℝ => ((S α) ^ 2) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
          ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2) ≤
        C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  intro estimate
  obtain ⟨B,C,_,hc,bound⟩ := estimate 6 (1/6) (by norm_num) (by norm_num)
  apply block B C hc
  intro X H hX hmin hmax
  specialize bound X H hX hmin hmax
  unfold JutilaJump.evens JutilaJump.err JutilaJump.arcs JutilaJump.cutoff JutilaJump.coeff JutilaJump.sing JutilaJump.phase JutilaJump.S JutilaJump.wave JutilaJump.common JutilaJump.corr
  convert! bound using 1; congr!
theorem Conjectures.Cuts.Refutee3520670cb0f51ae8f149186 : ¬ (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (X H : ℕ), 16 ≤ X → ((X : ℝ) ^ ((1 : ℝ) / 3 + ε)) ≤ (H : ℝ) → H ≤ X →
      let Q : ℕ := max 1 (Nat.floor ((Real.log (X : ℝ)) ^ B));
      let major_arcs : Set ℝ := {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.Icc 0 q,
          Nat.Coprime a q ∧ |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
      let S : ℝ → ℂ := fun α =>
        ∑ n ∈ Finset.Icc 1 (X + H),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
      let P : ℕ := max 3 (Nat.floor (Real.log ((X + H : ℕ) : ℝ)));
      let sing : ℕ → ℝ := fun k =>
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
        ‖MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
          (fun α : ℝ => ((S α) ^ 2) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
          ((sing k * (k : ℝ) : ℝ) : ℂ)‖ ^ 2) ≤
        C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  exact JutilaJump.refute_from_fits JutilaJump.incompatible
