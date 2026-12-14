import Conjectures.Goldbach.Green2024SarkozyShiftedPrimesPowerSaving.FourierTools
-- Portions adapted from the Left to Solve proof by @harvitronix, revision bae1992357332e9d0a67ea089a110732d6fdc330.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
-- Ported to version 4.36.0. The repository LICENSE provides the full license.

open DirichletCharacter Filter Finset MeasureTheory Metric Topology
noncomputable section
section

namespace GreenLocalGrid

section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def diskZeros (c : ℂ) (R : ℝ) : Set ℂ :=
  {w | ‖w-c‖≤R ∧ (χ≠1 ∨ w≠1) ∧ LFunction χ w=0}
def multiplicity (w : ℂ) := analyticOrderNatAt (LFunction χ) w
end
end GreenLocalGrid
namespace GreenLocalGrid
open Complex Real
theorem padded {ι : Type*} [Fintype ι] (f : ι→ℂ) (i : ι) (K : ℕ) (hn : Fintype.card ι≤K) :
    ∃ j : ℕ,K+1≤j ∧ j≤2*K ∧ (1/144:ℝ)^K*‖f i‖^j≤‖∑ a,f a^j‖ := by
  classical
  have hK : 0<K := (Fintype.card_pos_iff.mpr ⟨i⟩).trans_le hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  let X := ι ⊕ Fin ((n+1)-Fintype.card ι)
  have hcard : Fintype.card X=n+1 := by simp [X]; omega
  let e := Fintype.equivFinOfCardEq hcard
  let g : X → ℂ := Sum.elim f (fun _=>0)
  obtain ⟨j,hj,H⟩ := GreenPower.double_power_sum n (fun a => g (e.symm a)) (e (Sum.inl i))
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  refine ⟨j,lo,by omega,?_⟩
  have hj0 : j≠0 := by omega
  have hg : (∑ a : X,g a^j)=∑ a,f a^j := by simp [X,g,Fintype.sum_sum_type,hj0]
  have hsum := e.symm.sum_comp (fun z=>g z^j)
  rw [hsum,hg,Equiv.symm_apply_apply] at H
  exact H
theorem weighted {α : Type*} [DecidableEq α] (S : Finset α) (m : α→ℕ) (z : α→ℂ)
    {K : ℕ} {u : α} (hu : u∈S) (hm : 0 < m u) (hc : ∑ a∈S,m a≤K) :
    ∃ j : ℕ,K+1≤j ∧ j≤2*K ∧ (1/144:ℝ)^K*‖z u‖^j≤‖∑ a∈S,(m a:ℂ)*z a^j‖ := by
  classical
  let X := Σ a : S, Fin (m a)
  have hcard : Fintype.card X≤K := by simpa [X,Fintype.card_sigma,sum_attach] using hc
  obtain ⟨j,h1,h2,H⟩ := padded (ι:=X) (fun a=>z a.1) ⟨⟨u,hu⟩,⟨0,hm⟩⟩ K hcard
  refine ⟨j,h1,h2,?_⟩
  rw [←S.sum_attach (fun a=> (m a:ℂ)*z a^j)]
  simpa [X,Fintype.sum_sigma,nsmul_eq_mul] using H
end GreenLocalGrid
namespace GreenLocalGrid
open Real Complex
theorem moment {α : Type*} [DecidableEq α] (S : Finset α) (m : α→ℕ) (z : α→ℂ)
    {K : ℕ} (hK : 1≤K) (hE : (∑ a∈S,(m a:ℝ)*‖z a‖^2)≤K)
    {u : α} (hu : u∈S) (hm : 0 < m u) (hZ : 576≤‖z u‖) :
    ∃ j : ℕ,K+1≤j ∧ j≤2*K ∧ 2*(K:ℝ)+1≤‖∑ a∈S,(m a:ℂ)*z a^j‖ := by
  classical
  let A := S.filter (fun a=>1≤‖z a‖)
  let B := S.filter (fun a=>¬1≤‖z a‖)
  have energy (U : Finset α) (h : U⊆S) : (∑ a∈U,(m a:ℝ)*‖z a‖^2)≤K :=
    (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)).trans hE
  have count : ∑ a∈A,m a≤K := by
    exact_mod_cast (show (∑ a∈A,(m a:ℝ))≤K from (sum_le_sum fun a ha=>
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (mem_filter.mp ha).2)).trans (energy A (filter_subset ..)))
  obtain ⟨j,hj,hj',h⟩ := weighted A m z (mem_filter.mpr ⟨hu,by linarith⟩) hm count
  have head : (4:ℝ)^j≤‖∑ a∈A,(m a:ℂ)*z a^j‖ := by
    rw [show (4:ℝ)=(1/144)*576 by norm_num,mul_pow]
    exact (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : K≤j))
      (pow_le_pow_left₀ (by norm_num) hZ j) (by positivity) (by positivity)).trans h
  have tail : ‖∑ a∈B,(m a:ℂ)*z a^j‖ ≤ K := by
    apply (norm_sum_le ..).trans ((sum_le_sum ?_).trans (energy B (filter_subset ..)))
    intro a ha; rw [norm_mul,Complex.norm_natCast,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (lt_of_not_ge (mem_filter.mp ha).2).le (by omega : 2≤j)) (by positivity)
  have split := sum_filter_add_sum_filter_not S (fun a=>1≤‖z a‖) (fun a=>(m a:ℂ)*z a^j)
  have ht := norm_sub_le (∑ a∈S,(m a:ℂ)*z a^j) (∑ a∈B,(m a:ℂ)*z a^j)
  rw [←split,add_sub_cancel_right] at ht
  have hpow : 1+3*(j:ℝ) ≤ (4:ℝ)^j := by
    simpa only [show (1:ℝ)+3=4 by norm_num,mul_comm (j:ℝ) 3] using one_add_mul_le_pow (by norm_num : (-2:ℝ)≤3) j
  refine ⟨j,hj,hj',?_⟩
  rw [←split]
  linarith only [head,tail,ht,hpow,show (K:ℝ)≤j by exact_mod_cast (show K≤j by omega)]
end GreenLocalGrid
namespace GreenLocalGrid
open Complex ArithmeticFunction
theorem der_zero : ∃ D : ℝ, 1≤D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t r : ℝ),
    0<r → r≤1 → ‖GreenMean.logDerivativeSeries (fun n : ℕ=>χ (n:ZMod q)) 0 ((1+r:ℝ)+(t:ℂ)*I)‖≤D/r := by
  refine ⟨12,by norm_num,?_⟩
  intro q _ χ t r hr hr1
  let s := ((1+r:ℝ):ℂ)+(t:ℂ)*I
  let c (n : ℕ) := (Λ n:ℂ)*χ (n:ZMod q)*(n:ℂ)^(-s)
  obtain ⟨F,H⟩ := GreenMean.mangoldt_mass (by linarith : 1<1+r)
  have hc (n : ℕ) : ‖c n‖≤Λ n*(n:ℝ)^(-(1+r)) := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [c]
    have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [c,norm_mul,norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
    rw [← ofReal_natCast n,norm_cpow_eq_rpow_re_of_pos hn0]
    simp only [s,neg_re,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    gcongr
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  have G := F.of_nonneg_of_le (fun n=>norm_nonneg (c n)) hc
  have h : GreenMean.logDerivativeSeries (fun n : ℕ=>χ (n:ZMod q)) 0 s=∑' n,c n := by simp [GreenMean.logDerivativeSeries,c]
  rw [h]
  apply (norm_tsum_le_tsum_norm G).trans ((G.tsum_le_tsum hc F).trans (H.trans ?_))
  rw [add_sub_cancel_left,div_le_div_iff_of_pos_right hr]
  linarith
theorem moment_energy {α : Type*} (S : Finset α) (m : α→ℕ) (s : ℂ) (w : α→ℂ)
    {r D C L : ℝ} (hr : 0<r) (hL : 1≤r*L) (hD : 0≤D)
    (hs : ∀ a∈S,r≤(s-w a).re) (f p : ℂ) (hf : ‖f‖≤D/r) (hp : ‖p‖≤1)
    (h0 : ‖f-p+(∑ a∈S,(m a:ℂ)/(s-w a))‖≤C*L) (hr1 : r≤1) :
    (∑ a∈S,(m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2) ≤ (D+1+C)*(r*L) := by
  have each (a) (ha : a∈S) : (m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2 ≤ r*((m a:ℂ)/(s-w a)).re := by
    have hn : s-w a≠0 := fun e=>by simpa [e,hr.not_ge] using hs a ha
    have hnorm : 0<normSq (s-w a) := Complex.normSq_pos.mpr hn
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_pow,Complex.sq_norm,Complex.div_re]
    simp only [natCast_re,natCast_im,zero_mul]
    field_simp; nlinarith only [mul_le_mul_of_nonneg_left (hs a ha) (Nat.cast_nonneg (m a))]
  let z := ∑ a∈S,(m a:ℂ)/(s-w a)
  have hZ : z.re ≤ C*L+D/r+1 := by
    have h := (re_le_norm (f-p+z)).trans h0
    simp only [add_re,sub_re] at h
    linarith [abs_re_le_norm f,re_le_norm p,neg_le_abs f.re]
  calc ∑ a∈S,(m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2 ≤ r*z.re := by
         dsimp [z]; rw [re_sum,mul_sum]; exact sum_le_sum each
       _ ≤ r*(C*L+D/r+1) := mul_le_mul_of_nonneg_left hZ hr.le
       _ ≤ _ := by
         have e : r*(C*L+D/r+1)=C*(r*L)+D+r := by field_simp
         rw [e]; nlinarith [mul_le_mul_of_nonneg_left hL hD]
end GreenLocalGrid
namespace GreenLocalGrid
open Complex Real
theorem recover {α : Type*} (S : Finset α) (m : α→ℕ) (s : ℂ) (w : α→ℂ)
    (F P : ℕ→ℂ) (hP : ∀ k, ‖P k‖≤1) {C B r L : ℝ}
    (hB : 1≤B) (hr : 0<r) (hsmall : r*B ≤ (1/1152:ℝ)^2)
    (hL : 1≤r*L) {K : ℕ} (hK : 1≤K) (hKL : (C+1)*(r*L)≤K)
    (hE : (1152:ℝ)^2*(∑ a∈S,(m a:ℝ)*‖(r:ℂ)/(s-w a)‖^2)≤K)
    {u : α} (hu : u∈S) (hm : 0 < m u) (hnear : 1/2≤‖(r:ℂ)/(s-w u)‖)
    (hF : ∀ k, ‖F k-P k+∑ a∈S,(m a:ℂ)/(s-w a)^(k+1)‖≤C*L*B^k) :
    ∃ k : ℕ,K≤k ∧ k≤2*K ∧ 1/(1152*r)^(k+1)≤‖F k‖ := by
  classical
  let t (a : α) := (1152:ℂ)*((r:ℂ)/(s-w a))
  have mass : (∑ a∈S,(m a:ℝ)*‖t a‖^2)≤K := by
    apply le_trans (le_of_eq ?_) hE; rw [mul_sum]; apply sum_congr rfl
    intro a _; dsimp [t]; rw [norm_mul]; norm_num; ring
  have close : 576≤‖t u‖ := by dsimp [t]; rw [norm_mul,show ‖(1152:ℂ)‖=1152 by norm_num]; linarith
  obtain ⟨j,hj,h2j,hSum⟩ := moment S m t hK mass hu hm close
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have hk : 1≤k := by omega
  let z := ∑ a∈S,(m a:ℂ)/(s-w a)^(k+1)
  have eq : ∑ a∈S,(m a:ℂ)*(t a)^(k+1)=((1152*r:ℝ):ℂ)^(k+1)*z := by
    rw [mul_sum]; apply sum_congr rfl; intro a _; dsimp [t]; push_cast; rw [mul_pow,div_pow,mul_pow]; ring
  rw [eq,norm_mul,norm_pow,norm_real,norm_of_nonneg (by positivity : 0≤1152*r)] at hSum
  have tri : ‖z‖ ≤ ‖F k‖ + (C*L*B^k+1) := by
    have h := norm_sub_le (F k-P k+z) (F k-P k)
    rw [add_sub_cancel_left] at h
    linarith [norm_sub_le (F k) (P k),hP k,hF k]
  have hr1 : r≤1 := by nlinarith [mul_le_mul_of_nonneg_left hB hr.le]
  have hL1 : 1≤L := by by_contra! he; nlinarith [mul_lt_mul_of_pos_left he hr]
  have hB1 : 1≤B^k := one_le_pow₀ hB
  have hCoef : r*(C*L*B^k+1) ≤ (K:ℝ)*B^k := by
    have H := mul_le_mul_of_nonneg_right hKL (show 0≤B^k by positivity)
    have H1 : 1≤L*B^k := one_le_mul_of_one_le_of_one_le hL1 hB1
    nlinarith only [H,mul_le_mul_of_nonneg_left H1 hr.le]
  have small : 1152*r*B ≤ 1/1152 := by nlinarith only [hsmall]
  have err : (1152*r)^(k+1)*(C*L*B^k+1) ≤ K := by
    calc _ = 1152*((1152*r)^k*(r*(C*L*B^k+1))) := by ring
         _ ≤ 1152*((1152*r)^k*(K*B^k)) := by gcongr
         _ = 1152*(K*(1152*r*B)^k) := by rw [mul_pow]; ring
         _ ≤ 1152*(K*(1/1152:ℝ)^k) := by gcongr
         _ ≤ 1152*(K*(1/1152:ℝ)^1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)) (by norm_num)
         _ = _ := by ring
  refine ⟨k,by omega,by omega,?_⟩
  rw [div_le_iff₀' (pow_pos (by positivity : 0<1152*r) _)]
  have h := mul_le_mul_of_nonneg_left tri (by positivity : 0≤(1152*r)^(k+1))
  rw [mul_add] at h
  linarith only [hSum,h,err,show (0:ℝ)≤K by positivity]
end GreenLocalGrid
open Complex
namespace GreenLocalGrid
def Expansion (R C B : ℝ) := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ),
    1<σ → σ≤2 → (diskZeros χ (2+t*I) R).Finite ∧ ∀ k : ℕ,
      ‖GreenMean.logDerivativeSeries (fun n : ℕ=>χ (n:ZMod q)) k (σ+t*I) -
        (if χ=1 then 1/((σ:ℂ)+t*I-1)^(k+1) else 0) +
        ∑ᶠ w ∈ diskZeros χ (2+t*I) R,(multiplicity χ w:ℂ)/((σ:ℂ)+t*I-w)^(k+1)‖
        ≤ C*Real.log (q*(|t|+2))*B^k
end GreenLocalGrid
end

namespace GlobalTheory.Lin

variable {q : ℕ} [NeZero q]
section
variable (χ : DirichletCharacter ℂ q)
def zerosBox (σ T : ℝ) : Set ℂ :=
  {z : ℂ | σ ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0}
def ord (w : ℂ) := analyticOrderNatAt (LFunction χ) w
def zerosDisc := GreenLocalGrid.diskZeros χ
end
def derSeries := GreenMean.logDerivativeSeries
end GlobalTheory.Lin

namespace GreenLevel
open Complex GlobalTheory.Lin
open scoped Topology
theorem zero_order {m M : ℕ} [NeZero m] [NeZero M] (h : m ∣ M) (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    (LFunction (changeLevel h χ) s = 0 ↔ LFunction χ s = 0) ∧
      ord (changeLevel h χ) s = ord χ s := by
  let E (z : ℂ) := ∏ p ∈ M.primeFactors, (1 - χ p * (p:ℂ)^(-z))
  have ha : Differentiable ℂ E := by
    intro z
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    fun_prop
  have he : E s ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnorm : ‖χ (p:ZMod m) * (p:ℂ)^(-s)‖ < 1 := by
      rw [norm_mul, norm_natCast_cpow_of_pos hprime.pos, neg_re]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) (χ.norm_le_one _)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_lt_zero.mpr hs))
    exact sub_ne_zero.mpr (fun eq ↦ (by simpa [←eq] using hnorm : False))
  have hg : LFunction (changeLevel h χ) =ᶠ[𝓝 s] LFunction χ * E := by
    filter_upwards [eventually_ne_nhds h1] with z hz using LFunction_changeLevel h χ (.inr hz)
  refine ⟨by rw [hg.eq_of_nhds]; simp [he], ?_⟩
  have hL : AnalyticAt ℂ (LFunction χ) s :=
    (show DifferentiableOn ℂ (LFunction χ) ({1}:Set ℂ)ᶜ from fun z hz ↦
      (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt).analyticOnNhd isOpen_compl_singleton s h1
  simp only [ord, analyticOrderNatAt, analyticOrderAt_congr hg, analyticOrderAt_mul hL (ha.analyticAt s),
    (ha.analyticAt s).analyticOrderAt_eq_zero.mpr he, add_zero]
end GreenLevel

namespace GreenDisk
open Complex
theorem center_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    1/4 ≤ ‖χ.LFunction s‖ := by
  have hr : 1 < s.re := by rw [hs]; norm_num
  let f := LSeries.term (fun n : ℕ ↦ χ n) s
  have hsum : Summable f := χ.LSeriesSummable_of_one_lt_re hr
  have hf : χ.LFunction s = 1 + ∑' n : ℕ, f (n+2) := by
    rw [χ.LFunction_eq_LSeries hr, LSeries, ← hsum.sum_add_tsum_nat_add 2]
    congr 1
    simp [f, sum_range_succ]
  let b := fun n : ℕ ↦ 1 / (n : ℝ)^2
  have hζ : HasSum b (Real.pi^2/6) := hasSum_zeta_two
  have hshift : Summable (fun n : ℕ ↦ b (n+2)) := (summable_nat_add_iff 2).mpr hζ.summable
  have hz := hζ.summable.sum_add_tsum_nat_add 2
  rw [hζ.tsum_eq] at hz
  have hinit : ∑ n ∈ range 2, b n = 1 := by simp [b, sum_range_succ]
  rw [hinit] at hz
  have htail := tsum_of_norm_bounded hshift.hasSum (f := fun n : ℕ ↦ f (n+2)) (fun n ↦ by
    change ‖LSeries.term (fun n : ℕ ↦ χ n) s (n+2)‖ ≤ 1 / ((n+2 : ℕ):ℝ)^2
    rw [LSeries.norm_term_eq, if_neg (by omega), hs, Real.rpow_two]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity))
  have h1 : (1 : ℝ) ≤ ‖χ.LFunction s‖ + ‖∑' n : ℕ, f (n+2)‖ := by
    calc
      _ = ‖χ.LFunction s - ∑' n : ℕ, f (n+2)‖ := by rw [hf, add_sub_cancel_right]; norm_num
      _ ≤ _ := norm_sub_le _ _
  nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le)
    (show 0 ≤ Real.pi + 3.15 by positivity)]
end GreenDisk

namespace GreenDisk

noncomputable def prefixSum (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, χ (k+1 : ℕ)
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)
noncomputable def average : ℂ := prefixSum q χ q / q
theorem prefixSum_Icc (n : ℕ) :
    prefixSum q χ n = ∑ k ∈ Icc 1 n, χ k := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum, sum_range_succ, ← prefixSum, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1)]
theorem prefixSum_norm (n : ℕ) : ‖prefixSum q χ n‖ ≤ n := by
  calc
    _ ≤ ∑ _ ∈ range n, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ χ.norm_le_one _)
    _ = _ := by simp
end
theorem discrepancy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖prefixSum q χ ⌊t⌋₊ - average χ * (t : ℂ)‖ ≤ 3 * q := by
  let A := fun n : ℕ ↦ prefixSum q χ n - average χ * (n:ℂ)
  have hq : 0 < q := NeZero.pos _
  have hmean : ‖average χ‖ ≤ 1 := by
    rw [average, norm_div, Complex.norm_natCast, div_le_one (by positivity : (0:ℝ) < q)]
    exact prefixSum_norm χ _
  have hper : Function.Periodic A q := by
    intro n
    have hp : prefixSum q χ (n+q) = prefixSum q χ q + prefixSum q χ n := by
      rw [Nat.add_comm n q, prefixSum, sum_range_add]
      simp [prefixSum, Nat.cast_add]
    dsimp only [A]
    rw [hp, Nat.cast_add, mul_add, average]
    field_simp [(Nat.cast_ne_zero.mpr hq.ne' : (q:ℂ) ≠ 0)]
    ring
  have hAn (n : ℕ) : ‖A n‖ ≤ 2*q := by
    rw [← hper.map_mod_nat n]
    have hb : ((n % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n hq).le
    calc
      _ ≤ ‖prefixSum q χ (n % q)‖ + ‖average χ * ((n % q:ℕ):ℂ)‖ := norm_sub_le _ _
      _ ≤ ((n % q:ℕ):ℝ) + ((n % q:ℕ):ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        exact add_le_add (prefixSum_norm χ _) (mul_le_of_le_one_left (by positivity) hmean)
      _ ≤ _ := by linarith
  have hfrac : ‖(⌊t⌋₊ : ℂ) - (t:ℂ)‖ ≤ 1 := by
    change ‖((⌊t⌋₊ : ℝ) : ℂ) - (t:ℂ)‖ ≤ 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]
  calc
    _ = ‖A ⌊t⌋₊ + average χ * ((⌊t⌋₊ : ℂ) - (t:ℂ))‖ := by congr 1; dsimp [A]; ring
    _ ≤ ‖A ⌊t⌋₊‖ + ‖average χ * ((⌊t⌋₊ : ℂ)-(t:ℂ))‖ := norm_add_le _ _
    _ ≤ 2 * q + 1 := by rw [norm_mul]; gcongr <;> first | exact hAn _ | exact mul_le_one₀ hmean (norm_nonneg _) hfrac
    _ ≤ _ := by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      linarith
end GreenDisk

namespace GreenDisk
open Set Complex Asymptotics
open scoped Topology
noncomputable def tail (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1:ℝ), g t * (t : ℂ) ^ (-(s+1))
theorem differentiable_tail {g : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : Measurable g) (h : ∀ t ∈ Set.Ioi 1, ‖g t‖ ≤ C) :
    DifferentiableOn ℂ (tail g) {s | 0 < s.re} := by
  let G := (Set.Ioi 1).indicator g
  have hmG : Measurable G := hg.indicator measurableSet_Ioi
  have hG (t : ℝ) : ‖G t‖ ≤ C := by
    by_cases ht : 1 < t
    · change ‖(Set.Ioi 1).indicator g t‖ ≤ C
      rw [indicator_of_mem (show t ∈ Set.Ioi 1 from ht)]
      exact h t ht
    · simp [G, ht, hC]
  have hloc : LocallyIntegrableOn G (Set.Ioi 0) :=
    (locallyIntegrableOn_const C).mono hmG.aestronglyMeasurable (.of_forall fun t ↦
      (hG t).trans (le_abs_self _))
  have htop : G =O[atTop] fun t : ℝ ↦ t ^ (-(0:ℝ)) :=
    IsBigO.of_bound C (.of_forall fun t ↦ by simpa using hG t)
  have heq : tail g = fun s ↦ mellin G (-s) := by
    ext1 s
    rw [tail, mellin]
    simp_rw [G, ← indicator_smul, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)),
      smul_eq_mul, mul_comm (g _) _, neg_add']
  rw [heq]
  intro s hs
  have hbot : G =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-((-s).re - 1)) :=
    IsBigO.of_bound 0 (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
      dsimp only [G]
      rw [indicator_of_notMem (s := Set.Ioi (1:ℝ)) (not_lt.mpr ht.2.le : t ∉ Set.Ioi 1)]
      simp)
  have hdiff := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by simpa using hs) hbot (sub_one_lt _)
  exact (hdiff.comp s differentiableAt_id.neg).differentiableWithinAt
section
variable {g : ℝ → ℂ} {C a : ℝ}
private theorem ae_norm_mul_cpow_le_of_bound (ha : 0 < a)
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) (s : ℂ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi a), ‖g t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (ha.trans ht)]
  simp only [neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (hg t ht) (Real.rpow_nonneg (ha.trans ht).le _)
/-- If `g` is measurable with `‖g t‖ ≤ C` on `(a, ∞)`, `a > 0`, then `t ↦ g t * t ^ (-(s + 1))` is
integrable on `(a, ∞)` for `0 < Re s`. -/
theorem integrableOn_mul_cpow_of_bound (ha : 0 < a)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi a)))
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi a) :=
  Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) ha).const_mul C)
    (hgm.mul (measurable_ofReal.pow_const _).aestronglyMeasurable)
    (ae_norm_mul_cpow_le_of_bound ha hg s)
/-- If `‖g t‖ ≤ C` on `(a, ∞)`, `a > 0`, then
`‖∫ t in Set.Ioi a, g t * t ^ (-(s + 1))‖ ≤ C * a ^ (-s.re) / s.re` on `Re(s) > 0`. -/
theorem norm_integral_mul_cpow_le_of_bound (ha : 0 < a)
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * a ^ (-s.re) / s.re := by
  calc
    _ ≤ ∫ t in Set.Ioi a, C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt
        (by linarith : -(s.re + 1) < -1) ha).const_mul C) (ae_norm_mul_cpow_le_of_bound ha hg s)
    _ = C * a ^ (-s.re) / s.re := by
      have hexp : -(s.re + 1) + 1 = -s.re := by ring
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha, hexp, neg_div_neg_eq,
        mul_div_assoc]
end
end GreenDisk

namespace GreenDisk
open Complex Set Asymptotics
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def regular (s : ℂ) : ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s
  else (s-1) * χ.LFunction s
theorem regular_diff : Differentiable ℂ (regular χ) := by
  change Differentiable ℂ (fun s ↦ regular χ s)
  by_cases h : χ = 1
  · simpa [regular, h] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simp only [regular, if_neg h]
    exact (differentiable_id.sub_const (1:ℂ)).fun_mul (DirichletCharacter.differentiable_LFunction h)
theorem regular_eq {s : ℂ} (hs : s ≠ 1) : regular χ s = (s-1)*χ.LFunction s := by
  by_cases h : χ = 1
  · simp [regular, h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs, DirichletCharacter.LFunctionTrivChar]
  · simp [regular, h]
noncomputable def residual (t : ℝ) : ℂ := prefixSum q χ ⌊t⌋₊ - average χ * (t:ℂ)
theorem residual_measurable : Measurable (residual χ) :=
  ((measurable_of_countable (prefixSum q χ)).comp Nat.measurable_floor).sub (measurable_const.mul measurable_ofReal)
theorem regular_integral {s : ℂ} (hs : 0 < s.re) :
    regular χ s = s * average χ + (s-1)*s*tail (residual χ) s := by
  have hd := differentiable_tail (show 0 ≤ 3*(q:ℝ) by positivity) (residual_measurable χ)
    (fun t ht ↦ discrepancy χ (zero_le_one.trans (le_of_lt ht)))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hR : DifferentiableOn ℂ (fun s : ℂ ↦ s*average χ + (s-1)*s*tail (residual χ) s) {s | 0 < s.re} :=
    (differentiableOn_id.mul_const _).add (((differentiableOn_id.sub_const _).mul differentiableOn_id).mul hd)
  apply (regular_diff χ).differentiableOn.analyticOnNhd hopen |>.eqOn_of_preconnected_of_eventuallyEq
    (hR.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2:ℂ) ∈ {s : ℂ | 0 < s.re}) _ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (2:ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
  change 1 < z.re at hz
  have h0 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hs' : (-z).re < -1 := by simpa using hz
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k) =O[atTop] fun n : ℕ ↦ (n:ℝ)^((1:ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by simpa [← prefixSum_Icc] using prefixSum_norm χ n)
  have hsum := LSeries_eq_mul_integral (fun n : ℕ ↦ χ n) zero_le_one hz (χ.LSeriesSummable_of_one_lt_re hz) hO
  have hdecomp : (∫ t in Set.Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t:ℂ)^(-(z+1))) =
      tail (residual χ) z + average χ * ∫ t in Set.Ioi (1:ℝ), (t:ℂ)^(-z) := by
    rw [tail, ← integral_const_mul, ← integral_add]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      dsimp only [Pi.add_apply, residual]
      rw [prefixSum_Icc, neg_add', cpow_sub _ _ ht0, cpow_one]
      field_simp
      ring
    · exact integrableOn_mul_cpow_of_bound one_pos ((residual_measurable χ).aestronglyMeasurable)
        (fun t ht ↦ discrepancy χ (zero_le_one.trans (le_of_lt ht))) (zero_lt_one.trans hz)
    · exact (integrableOn_Ioi_cpow_of_lt hs' zero_lt_one).const_mul _
  rw [regular_eq χ h0, χ.LFunction_eq_LSeries hz, hsum, hdecomp,
    integral_Ioi_cpow_of_lt hs' one_pos, ofReal_one, one_cpow]
  rw [show -z + 1 = -(z-1) by ring, neg_div_neg_eq]
  field_simp [sub_ne_zero.mpr h0]
  ring
theorem regular_bound {s : ℂ} (hs : (1:ℝ)/4 ≤ s.re) :
    ‖regular χ s‖ ≤ 13 * q * (‖s‖ + 1)^2 := by
  have hsp : 0 < s.re := by linarith
  have hb := norm_integral_mul_cpow_le_of_bound (g := residual χ) one_pos
    (fun t ht ↦ discrepancy χ (zero_le_one.trans (le_of_lt ht))) hsp
  simp only [Real.one_rpow, mul_one] at hb
  have hbound : ‖tail (residual χ) s‖ ≤ 12*q := hb.trans ((div_le_iff₀ hsp).mpr (by nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q : (0:ℝ) ≤ q)]))
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le (n := q))
  have hmean : ‖average χ‖ ≤ 1 := by
    rw [average, norm_div, norm_natCast, div_le_one (by positivity : (0:ℝ) < q)]
    exact prefixSum_norm χ _
  rw [regular_integral χ hsp]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ‖s‖ * 1 + ((‖s‖+1) * ‖s‖) * (12*q) := by
      gcongr
      simpa using norm_sub_le s 1
    _ ≤ _ := by nlinarith [norm_nonneg s, mul_nonneg (norm_nonneg s) (sub_nonneg.mpr hq),
      mul_nonneg (sq_nonneg ‖s‖) (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
end GreenDisk

section
open Set Function
open scoped Topology
theorem AnalyticOnNhd.meromorphicOrderAt_ne_top_of_exists_ne_zero
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {U : Set 𝕜} {f : 𝕜 → E} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsConnected U)
    (h0 : ∃ z ∈ U, f z ≠ 0) {z : 𝕜} (hz : z ∈ U) : meromorphicOrderAt f z ≠ ⊤ := by
  have hfin := (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hU).mp
  have hex : ∃ z : U, meromorphicOrderAt f z ≠ ⊤ := by
    obtain ⟨z, hz, hzero⟩ := h0
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [(hf z hz).meromorphicOrderAt_eq, (hf z hz).analyticOrderAt_eq_zero.mpr hzero]
    simp
  exact hfin hex ⟨z, hz⟩
namespace GreenDisk
open MeromorphicOn Function
/-- Remove the inner disk's zeros by putting the quotient in meromorphic normal form on
the outer disk. Its local order there is the order of the function minus the inner divisor. -/
theorem factor {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hsub : r≤R) (hR : 0≤R) (hc : f c≠0) :
    let D := divisor f (closedBall c r)
    let P : ℂ→ℂ := ∏ᶠ w, (fun z:ℂ => z-w)^D w
    ∃ g : ℂ→ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z∈closedBall c r, g z≠0) ∧ f=P*g := by
  classical
  let U := closedBall c r
  let V := closedBall c R
  let D := divisor f U
  let P : ℂ→ℂ := ∏ᶠ w, (fun z:ℂ=>z-w)^D w
  let Q := P⁻¹*f
  let g := toMeromorphicNFOn Q V
  have hUV : U⊆V := closedBall_subset_closedBall hsub
  have hP (z : ℂ) : AnalyticAt ℂ P z := Function.FactorizedRational.analyticAt ((hf.mono hUV).divisor_nonneg z)
  have horder (z : ℂ) : meromorphicOrderAt P z=(D z:WithTop ℤ) :=
    Function.FactorizedRational.meromorphicOrderAt_eq _ (D.finiteSupport (isCompact_closedBall _ _))
  have hQ : MeromorphicOn Q V := fun z hz=>(hP z).meromorphicAt.inv.mul (hf z hz).meromorphicAt
  have hnf : MeromorphicNFOn g V := meromorphicNFOn_toMeromorphicNFOn _ _
  have ho (z : ℂ) (hz : z∈V) : meromorphicOrderAt g z= -(D z:WithTop ℤ)+meromorphicOrderAt f z := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hQ hz,meromorphicOrderAt_mul (hP z).meromorphicAt.inv (hf z hz).meromorphicAt,
      meromorphicOrderAt_inv,horder]
  have hinner (z : ℂ) (hz : z∈U) : meromorphicOrderAt g z=0 := by
    have hconn := (convex_closedBall c R).isConnected ⟨c,mem_closedBall_self hR⟩
    have hn := hf.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn ⟨c,mem_closedBall_self hR,hc⟩ (hUV hz)
    rw [ho z (hUV hz),(hf.mono hUV).meromorphicOn.divisor_apply hz,WithTop.coe_untop₀_of_ne_top hn]
    obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp hn
    rw [←hm]; simp
  have hg : AnalyticOnNhd ℂ g V := by
    intro z hz
    apply (hnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    by_cases hm : z∈U
    · exact (hinner z hm).ge
    · rw [ho z hz,Function.notMem_support.mp (fun h=>hm (D.supportWithinDomain h))]
      simpa using (hf z hz).meromorphicOrderAt_nonneg
  refine ⟨g,hg,fun z hz=>(hnf (hUV hz)).meromorphicOrderAt_eq_zero_iff.mp (hinner z hz),?_⟩
  funext z
  by_cases hz : z∈V
  · apply ((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ((hP z).mul (hg z hz)).continuousAt).mp ?_ |>.eq_of_nhds
    have hp := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hP z).meromorphicAt).mp (by rw [horder]; simp)
    filter_upwards [hQ.toMeromorphicNFOn_eq_self_on_nhdsNE hz,hp] with w hw hn
    change f w=P w*g w
    rw [show g w=Q w from hw]; simp [Q,hn]
  · have hn : P z≠0 := Function.FactorizedRational.ne_zero
      (Function.notMem_support.mp (fun h=>hz (hUV (D.supportWithinDomain h))))
    change f z=P z*g z
    rw [show g z=Q z from toMeromorphicNFOn_eq_self_on_compl hQ hz]; simp [Q,hn]
end GreenDisk
namespace Function.FactorizedRational
open scoped Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : 𝕜 → ℤ}
/-- The value at `y` of the finitely supported product `∏ᶠ u, (· - u) ^ d u`, as a finite
product over the support of `d`. -/
theorem finprod_apply_eq_prod (hd : d.support.Finite) (y : 𝕜) :
    (∏ᶠ u, (· - u) ^ d u) y = ∏ u ∈ hd.toFinset, (y - u) ^ d u :=
  (congrFun (finprod_eq_fun hd) y).trans <|
    finprod_eq_prod_of_mulSupport_subset _ fun u hu ↦
      hd.mem_toFinset.2 fun h ↦ hu (by simp [h])
/-- **Logarithmic derivative of a factorized rational function.** If `d` has finite support,
then at a point `z` with `d z = 0` the logarithmic derivative of `∏ᶠ u, (· - u) ^ d u` is
`∑ᶠ u, d u / (z - u)`. -/
theorem logDeriv_eq_finsum (hd : d.support.Finite) {z : 𝕜} (hz : d z = 0) :
    logDeriv (∏ᶠ u, (· - u) ^ d u) z = ∑ᶠ u, (d u : 𝕜) / (z - u) := by
  classical
  have hzu (u : 𝕜) (hu : u ∈ hd.toFinset) : z - u ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hd.mem_toFinset.1 hu (h ▸ hz)
  rw [show (∏ᶠ u, (· - u) ^ d u) = fun w ↦ ∏ u ∈ hd.toFinset, (w - u) ^ d u from
    funext (finprod_apply_eq_prod hd)]
  rw [logDeriv_fun_prod (f := fun u w ↦ (w - u) ^ d u) (fun u hu ↦ zpow_ne_zero _ (hzu u hu))
      fun u hu ↦ (differentiableAt_id.sub_const u).zpow (.inl (hzu u hu)),
    finsum_eq_sum_of_support_subset (s := hd.toFinset)]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [logDeriv_fun_zpow (f := fun w ↦ w - u) (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  · exact fun u hu ↦ hd.mem_toFinset.2 fun h ↦ hu (by simp [h])
/-- A local factorization into a factorized rational function and a differentiable nonzero
cofactor identifies the remaining logarithmic derivative, with the same integer multiplicities
as the factorization. -/
theorem logDeriv_sub_sum_eq {f g : 𝕜 → 𝕜} (hd : d.support.Finite) {z : 𝕜}
    (hdz : d z = 0) (hg : DifferentiableAt 𝕜 g z) (hg₀ : g z ≠ 0)
    (hfg : f =ᶠ[𝓝 z] (∏ᶠ u, (· - u) ^ d u) * g) :
    logDeriv f z - ∑ u ∈ hd.toFinset, (d u : 𝕜) / (z - u) = logDeriv g z := by
  rw [(logDeriv_congr_nhds hfg).eq_of_nhds, Pi.mul_def,
    logDeriv_fun_mul (f := ∏ᶠ u, (· - u) ^ d u) z (ne_zero hdz) hg₀
      (analyticAt (by simp [hdz])).differentiableAt hg,
    logDeriv_eq_finsum hd hdz,
    finsum_eq_sum_of_support_subset _ (s := hd.toFinset)
      (fun u hu ↦ hd.mem_toFinset.mpr fun hzero ↦ hu (by simp [hzero]))]
  simp
end Function.FactorizedRational
end

namespace GreenDisk
open Set Complex MeromorphicOn
open scoped Topology
theorem divisor_factor_bounds {f : ℂ → ℂ} {c : ℂ} {A : ℝ} (hA : 0 < A)
    (hf : AnalyticOnNhd ℂ f (closedBall c (7/4)))
    (hc : Real.exp (-A) ≤ ‖f c‖) (hm : ∀ z ∈ sphere c (7/4), ‖f z‖ ≤ Real.exp A) :
    let D := divisor f (closedBall c (27/16))
    let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
    let n := ∑ u ∈ S, (D u).toNat
    let P : ℂ → ℂ := ∏ᶠ u, (fun z : ℂ ↦ z - u) ^ D u
    (n : ℝ) ≤ 2 * A / Real.log (28/27) ∧
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c (7/4)) ∧
      (∀ z ∈ closedBall c (27/16), g z ≠ 0) ∧ f = P * g ∧
      ∀ z ∈ ball c (27/16), ‖g z‖ ≤ Real.exp ((2 + 2 * Real.log 32 / Real.log (28/27)) * A) * ‖g c‖ := by
  classical
  let D := divisor f (closedBall c (27/16))
  let hfin := D.finiteSupport (isCompact_closedBall _ _)
  let S := hfin.toFinset
  let n := ∑ u ∈ S, (D u).toNat
  let P : ℂ → ℂ := ∏ᶠ u, (fun z : ℂ ↦ z - u) ^ D u
  have hsub := closedBall_subset_closedBall (x := c) (by norm_num : (27:ℝ)/16 ≤ 7/4)
  have hD (u : ℂ) : 0 ≤ D u := (hf.mono hsub).divisor_nonneg u
  have hn (u : ℂ) : ((D u).toNat : ℤ) = D u := Int.toNat_of_nonneg (hD u)
  have hf0 := (Real.exp_pos (-A)).trans_le hc
  have h0 := norm_pos_iff.mp hf0
  have hcount : (n : ℝ) ≤ 2 * A / Real.log (28/27) := by
    have hj := AnalyticOnNhd.sum_divisor_le (r := 27/16) (R := 7/4)
      (by norm_num) (by norm_num) (Real.one_le_exp hA.le) (by simpa only [abs_of_pos (by norm_num : (0:ℝ) < 7/4)] using hf) h0 (by simpa only [abs_of_pos (by norm_num : (0:ℝ) < 7/4)] using hm)
    norm_num [abs_of_pos (by norm_num : (0:ℝ) < 27/16)] at hj
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 27/16)] at hj
    change ((∑ᶠ u, D u : ℤ) : ℝ) ≤ _ at hj
    rw [show (∑ᶠ u, D u) = (n : ℤ) from by
      rw [finsum_eq_sum_of_support_subset _ (s := S) (by simp [S])]
      simp [n, hn]] at hj
    push_cast at hj
    have hlog := Real.log_le_log (Real.exp_pos _) hc
    rw [Real.log_exp] at hlog
    rw [Real.log_div (Real.exp_ne_zero _) hf0.ne', Real.log_exp] at hj
    exact hj.trans (div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num)))
  obtain ⟨g,hg,hg0,he⟩ := factor hf (by norm_num : (27:ℝ)/16≤7/4) (by norm_num) h0
  refine ⟨hcount, g, hg, hg0, he, ?_⟩
  have heval (w : ℂ) : ‖P w‖ = ∏ u ∈ S, dist w u ^ (D u).toNat := by
    rw [show P w = _ from Function.FactorizedRational.finprod_apply_eq_prod hfin w, norm_prod]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [← hn u, zpow_natCast, norm_pow, dist_eq_norm, Int.toNat_natCast]
  have hroot (u : ℂ) (hu : u ∈ S) : dist u c ≤ 27/16 :=
    D.supportWithinDomain (hfin.mem_toFinset.mp hu)
  have hcen : ‖P c‖ ≤ 2^n := by
    rw [heval, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro u hu
    rw [dist_comm]; gcongr
    linarith [hroot u hu]
  have hb (w : ℂ) (hw : w ∈ sphere c (7/4)) : (1/16 : ℝ)^n ≤ ‖P w‖ := by
    rw [heval, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro u hu
    gcongr
    linarith [dist_triangle w u c, hroot u hu, mem_sphere.mp hw]
  have hgw (w : ℂ) (hw : w ∈ sphere c (7/4)) : ‖g w‖ ≤ Real.exp A * 16^n := by
    have hb' := mul_le_mul_of_nonneg_right (hb w hw) (norm_nonneg (g w))
    have hmw := hm w hw
    rw [he, Pi.mul_apply, norm_mul] at hmw
    have h := hb'.trans hmw
    rw [one_div, inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)] at h
    exact h
  have hfg : ‖f c‖ ≤ 2^n * ‖g c‖ := by
    nth_rw 1 [he]; rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hcen (norm_nonneg _)
  have hgc : 1 ≤ Real.exp A * (2^n * ‖g c‖) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans hfg) (Real.exp_pos A).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  intro z hz
  have hgw' := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := c) (r := 7/4))
    (hg.differentiableOn.diffContOnCl_ball Subset.rfl)
    (fun w hw ↦ hgw w (frontier_ball_subset_sphere hw))
    (subset_closure (ball_subset_ball (by norm_num : (27:ℝ)/16 ≤ 7/4) hz))
  have hh := mul_le_mul_of_nonneg_left hgc (show 0 ≤ Real.exp A * 16^n by positivity)
  have he' : Real.exp A * 16^n * (Real.exp A * (2^n * ‖g c‖)) =
      Real.exp (2*A + n * Real.log 32) * ‖g c‖ := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), two_mul, Real.exp_add]
    rw [show (32:ℝ)^n = 16^n * 2^n from by rw [← mul_pow]; norm_num]
    ring
  rw [mul_one, he'] at hh
  refine (hgw'.trans hh).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  calc
    _ ≤ 2 * A + (2*A / Real.log (28/27)) * Real.log 32 := by gcongr
    _ = _ := by ring
end GreenDisk

namespace GreenDisk
open Complex Set
open scoped Topology
section
variable {g : ℂ → ℂ} {c : ℂ}
theorem primitive_log {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ H : ℂ → ℂ, H c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt H (logDeriv g z) z) ∧
      ∀ z ∈ ball c r, g z = g c * exp (H z) := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball c r) := (hg.deriv isOpen_ball).div hg hn
  obtain ⟨H, hc, hH⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨H, hc, hH, ?_⟩
  have hzero (z : ℂ) (hz : z ∈ ball c r) :
      HasDerivAt (fun w ↦ g w * exp (-H w)) 0 z := by
    have h := ((hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hH z hz).neg.cexp
    have heq : deriv g z * exp (-H z) + g z * (exp (-H z) * -logDeriv g z) = 0 := by
      rw [logDeriv_apply]
      field_simp [hn z hz]
      ring
    exact heq ▸ h
  have hconst : EqOn (fun w ↦ g w * exp (-H w)) (fun _ ↦ g c) (ball c r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
      (fun z hz ↦ (hzero z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun z hz ↦ by rw [(hzero z hz).deriv]; simp)
      (mem_ball_self hr) (by simp [hc])
  intro z hz
  have := hconst hz
  simp only [exp_neg] at this
  exact (mul_inv_eq_iff_eq_mul₀ (exp_ne_zero _)).mp this
theorem log_envelope {r t A : ℝ}
    (ht : 0 < t) (htr : t < r) (hA : 0 < A)
    (hg : DifferentiableOn ℂ g (ball c r)) (hn : ∀ z ∈ ball c r, g z ≠ 0)
    (hM : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp A * ‖g c‖) :
    ∃ H : ℂ → ℂ, (∀ z ∈ ball c r, HasDerivAt H (logDeriv g z) z) ∧
      ∀ z ∈ closedBall c t, ‖H z‖ ≤ 2 * A * t / (r - t) := by
  have hr := ht.trans htr
  obtain ⟨H, hc, hH, hE⟩ := primitive_log hr hg hn
  refine ⟨H, hH, ?_⟩
  let F := fun w : ℂ ↦ H (w + c)
  have hmem (w : ℂ) (hw : w ∈ ball 0 r) : w + c ∈ ball c r := by
    simpa [mem_ball, dist_eq_norm] using hw
  have hF : DifferentiableOn ℂ F (ball 0 r) := fun w hw ↦
    ((hH _ (hmem w hw)).differentiableAt.comp w (differentiableAt_id.add_const c)).differentiableWithinAt
  have hRe : MapsTo F (ball 0 r) {z | z.re ≤ A} := by
    intro w hw
    have hb := hM _ (hmem w hw)
    rw [hE _ (hmem w hw), norm_mul, norm_exp, mul_comm] at hb
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hb (norm_pos_iff.mpr (hn _ (mem_ball_self hr))))
  intro z hz
  have hzt := mem_closedBall_iff_norm.mp hz
  have hz' : z - c ∈ ball 0 r := mem_ball_zero_iff.mpr (hzt.trans_lt htr)
  have h := borelCaratheodory_zero hA hF hRe hr hz' (by simpa [F] using hc)
  simpa [F] using h.trans (div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith) :
    2 * A * ‖z - c‖ / (r - ‖z - c‖) ≤ 2 * A * t / (r - t))
end
end GreenDisk

namespace GreenDisk
open Complex Set
theorem log_taylor {g : ℂ → ℂ} {c s : ℂ} {A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hs : d + dist s c ≤ 8 / 5)
    (hg : DifferentiableOn ℂ g (ball c (27/16)))
    (hn : ∀ z ∈ ball c (27/16), g z ≠ 0)
    (hM : ∀ z ∈ ball c (27/16), ‖g z‖ ≤ Real.exp A * ‖g c‖) (k : ℕ) :
    ‖iteratedDeriv k (logDeriv g) s / (k.factorial : ℂ)‖ ≤ 3392 * A / d ^ k := by
  obtain ⟨H, hH, hB⟩ := log_envelope (t := 53/32) (by norm_num) (by norm_num) hA hg hn hM
  have hH' : DifferentiableOn ℂ H (ball c (27/16)) := fun z hz ↦
    (hH z hz).differentiableAt.differentiableWithinAt
  have hbound (z : ℂ) (hz : dist z c ≤ 8/5) : ‖logDeriv g z‖ ≤ 3392 * A := by
    have hm : z ∈ ball c (27/16) := by rw [mem_ball]; linarith
    rw [← (hH z hm).deriv]
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/32)
      (hH'.diffContOnCl_ball (closedBall_subset_ball' (by linarith : 1/32 + dist z c < 27/16)))
      (fun w hw ↦ hB w (by
        rw [mem_closedBall]
        linarith [dist_triangle w z c, mem_sphere.mp hw]))
    convert h using 1 <;> ring
  have hdiff : DifferentiableOn ℂ (logDeriv g) (ball c (27/16)) :=
    (hg.deriv isOpen_ball).div hg hn
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hd
    (hdiff.diffContOnCl_ball (closedBall_subset_ball' (by linarith : d + dist s c < 27/16)))
    (fun z hz ↦ hbound z (by linarith [dist_triangle z s c, mem_sphere.mp hz]))
  rw [norm_div, norm_natCast, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)
end GreenDisk

section
open scoped Nat
namespace TauCeti
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
@[simp]
theorem iteratedDeriv_const_div (k : ℕ) (c x : 𝕜) :
    iteratedDeriv k (fun y ↦ c / y) x = (-1) ^ k * k ! * c / x ^ (k + 1) := by
  simp_rw [div_eq_mul_inv c, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    iter_deriv_inv]
  rw [show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  ring
end TauCeti
open scoped Nat
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
private theorem contDiffAt_div_sub (a ρ c : 𝕜) (n : WithTop ℕ∞) (h : ρ = c → a = 0) :
    ContDiffAt 𝕜 n (fun z ↦ a / (z - ρ)) c := by
  by_cases hρ : ρ = c
  · simp [hρ, h hρ, contDiffAt_const]
  · have hne := sub_ne_zero.mpr (Ne.symm hρ)
    fun_prop
namespace Finset
section
variable (S : Finset 𝕜) (m : 𝕜 → 𝕜) (c : 𝕜)
/-- A finite sum of simple fractions `z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)` is `C^n` at `c`, provided any pole
at `c` itself has weight `m c = 0`. -/
theorem contDiffAt_sum_div_sub (n : WithTop ℕ∞)
    (hc : c ∈ S → m c = 0) : ContDiffAt 𝕜 n (fun z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)) c :=
  ContDiffAt.sum fun ρ hρ ↦ contDiffAt_div_sub _ _ _ _ (by rintro rfl; exact hc hρ)
/-- The `k`-th iterated derivative of `z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)` at `c` is
`(-1) ^ k * k ! * ∑ ρ ∈ S, m ρ / (c - ρ) ^ (k + 1)`. A pole at `c` itself is allowed when its
weight `m c` is zero. -/
theorem iteratedDeriv_sum_div_sub (k : ℕ)
    (hc : c ∈ S → m c = 0) :
    iteratedDeriv k (fun z ↦ ∑ ρ ∈ S, m ρ / (z - ρ)) c =
      ((-1 : 𝕜) ^ k * k !) * ∑ ρ ∈ S, m ρ / (c - ρ) ^ (k + 1) := by
  have ha (ρ : 𝕜) (hρ : ρ ∈ S) : ContDiffAt 𝕜 k (fun z ↦ m ρ / (z - ρ)) c :=
    contDiffAt_div_sub _ _ _ _ (by rintro rfl; exact hc hρ)
  rw [iteratedDeriv_fun_sum ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun y ↦ m ρ / y) (s := ρ)) c,
    TauCeti.iteratedDeriv_const_div]
  ring
end
end Finset
end

namespace GreenDisk
open Set Complex MeromorphicOn
open scoped Topology
theorem expansion {f : ℂ → ℂ} {c s : ℂ} {A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hs : d + dist s c ≤ 8 / 5) (hfs : f s ≠ 0)
    (hf : AnalyticOnNhd ℂ f (closedBall c (7/4)))
    (hc : Real.exp (-A) ≤ ‖f c‖) (hm : ∀ z ∈ sphere c (7/4), ‖f z‖ ≤ Real.exp A) (k : ℕ) :
    let D := divisor f (closedBall c (27/16))
    let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
    (∑ u ∈ S, ((D u).toNat : ℝ)) ≤ 2 * A / Real.log (28/27) ∧
    ‖(-1 : ℂ)^k * iteratedDeriv k (logDeriv f) s / (k.factorial : ℂ) -
        ∑ u ∈ S, (D u : ℂ) / (s-u)^(k+1)‖ ≤
      3392 * ((2 + 2 * Real.log 32 / Real.log (28/27)) * A) / d^k := by
  classical
  let D := divisor f (closedBall c (27/16))
  let hfin := D.finiteSupport (isCompact_closedBall _ _)
  let S := hfin.toFinset
  obtain ⟨hcount, g, hg, hgn, hfg, hgb⟩ := divisor_factor_bounds hA hf hc hm
  refine ⟨by simpa [Nat.cast_sum] using hcount, ?_⟩
  have hin : s ∈ ball c (27/16) := by rw [mem_ball]; linarith
  have hsub := closedBall_subset_closedBall (x := c) (by norm_num : (27:ℝ)/16 ≤ 7/4)
  have hfr := hf.mono hsub
  have hzD (z : ℂ) (hz : z ∈ closedBall c (27/16)) (h0 : f z ≠ 0) : D z = 0 := by
    dsimp only [D]
    rw [hfr.meromorphicOn.divisor_apply hz, (hfr z hz).meromorphicOrderAt_eq,
      (hfr z hz).analyticOrderAt_eq_zero.mpr h0]
    simp
  have hfs' := hfr s (ball_subset_closedBall hin)
  have hgs := hg s (hsub (ball_subset_closedBall hin))
  have hcoef := log_taylor (g := g) (c := c) (by positivity) hd hs
    (hg.differentiableOn.mono (ball_subset_closedBall.trans hsub))
    (fun z hz ↦ hgn z (ball_subset_closedBall hz)) hgb k
  let V := fun z ↦ ∑ u ∈ S, (D u : ℂ) / (z-u)
  have heq : (fun z ↦ logDeriv f z - V z) =ᶠ[𝓝 s] logDeriv g := by
    filter_upwards [isOpen_ball.mem_nhds hin, hfs'.continuousAt.eventually_ne hfs] with z hz h0
    exact Function.FactorizedRational.logDeriv_sub_sum_eq hfin (hzD z (ball_subset_closedBall hz) h0)
      (hg z (hsub (ball_subset_closedBall hz))).differentiableAt (hgn z (ball_subset_closedBall hz))
      (.of_eq hfg)
  have hsn : s ∈ S → (D s : ℂ) = 0 := fun _ ↦ by simp [hzD s (ball_subset_closedBall hin) hfs]
  have hlog : ContDiffAt ℂ k (logDeriv f) s := (hfs'.deriv.div hfs' hfs).contDiffAt
  have hpol : ContDiffAt ℂ k V s := S.contDiffAt_sum_div_sub (fun u ↦ (D u : ℂ)) s k hsn
  have hiter := heq.iteratedDeriv_eq (n := k)
  rw [iteratedDeriv_fun_sub hlog hpol] at hiter
  change iteratedDeriv k (logDeriv f) s - iteratedDeriv k (fun z ↦ ∑ u ∈ S, (D u : ℂ) / (z-u)) s
      = iteratedDeriv k (logDeriv g) s at hiter
  rw [S.iteratedDeriv_sum_div_sub _ s k hsn] at hiter
  have sign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    _ = ‖(-1 : ℂ)^k * (iteratedDeriv k (logDeriv g) s / (k.factorial : ℂ))‖ := by
      rw [← hiter, ← mul_div_assoc, mul_sub, sub_div]
      simp only [← mul_assoc, sign, one_mul, mul_div_cancel_left₀ _ hk]
      rfl
    _ ≤ _ := by simpa using hcoef
end GreenDisk

namespace GreenDisk
open Complex Set
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def entire : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
theorem entire_diff : Differentiable ℂ (entire χ) := by
  by_cases h : χ = 1
  · simpa [entire, h] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simpa [entire, h] using DirichletCharacter.differentiable_LFunction h
theorem entire_growth {s : ℂ} (hs : (1:ℝ)/4 ≤ s.re) :
    ‖entire χ s‖ ≤ 200 * q * (‖s‖+1)^2 := by
  by_cases hχ : χ = 1
  · have h := regular_bound χ hs
    simpa only [entire, regular, if_pos hχ] using h.trans
      (show 13 * q * (‖s‖+1)^2 ≤ 200 * q * (‖s‖+1)^2 by gcongr; norm_num)
  rw [entire, if_neg hχ]
  have haway (w : ℂ) (hw : (1:ℝ)/4 ≤ w.re) (hw' : 1/2 ≤ ‖w-1‖) :
      ‖χ.LFunction w‖ ≤ 26*q*(‖w‖+1)^2 := by
    have h := regular_bound χ hw
    rw [regular, if_neg hχ, norm_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right hw' (norm_nonneg (χ.LFunction w))]
  by_cases h : 1/2 ≤ ‖s-1‖
  · exact (haway s hs h).trans (by gcongr; norm_num)
  have hb (w : ℂ) (hw : w ∈ sphere 1 (1/2)) : ‖χ.LFunction w‖ ≤ 200*q := by
    have hd := mem_sphere_iff_norm.mp hw
    have hr := (abs_le.mp (abs_re_le_norm (w-1))).1
    have hwre : 1/4 ≤ w.re := by simp only [sub_re, one_re, hd] at hr; linarith
    have hwN : ‖w‖+1 ≤ 5/2 := by linarith [norm_le_norm_sub_add w 1, norm_one (α := ℂ)]
    refine (haway w hwre hd.ge).trans ?_
    calc
      _ ≤ 26*q*((5/2:ℝ)^2) := by gcongr
      _ ≤ _ := by nlinarith [Nat.cast_nonneg q (α := ℝ)]
  have hsmall := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (1:ℂ)) (r := 1/2))
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
    (fun w hw ↦ hb w (frontier_ball_subset_sphere hw))
    (subset_closure (mem_ball_iff_norm.mpr (lt_of_not_ge h)))
  exact hsmall.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [norm_nonneg s])))
theorem disk_data (t : ℝ) :
    let c : ℂ := 2 + t*I
    let L := Real.log ((q:ℝ)*(|t|+2))
    Real.exp (-(13*L)) ≤ ‖entire χ c‖ ∧
      ∀ z ∈ sphere c (7/4), ‖entire χ z‖ ≤ Real.exp (13*L) := by
  let c : ℂ := 2+t*I
  let U : ℝ := q*(|t|+2)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le (n := q))
  have ht : 2 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hu : |t|+2 ≤ U := le_mul_of_one_le_left (by linarith) hq
  have hU : 2 ≤ U := ht.trans hu
  have hu0 : 0 < U := by linarith
  have he : Real.exp (13*Real.log U) = U^(13:ℕ) := by
    rw [show (13:ℝ) = ((13:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hu0]
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hmul : |t| + 2 ≤ U := hu
  have hpow : (2:ℝ)^10 ≤ U^10 := pow_le_pow_left₀ (by norm_num) hU _
  constructor
  · have h4 : (4:ℝ) ≤ U^13 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU 13
      norm_num at this
      linarith
    have hL := center_lower χ hc
    have hlower : 1/4 ≤ ‖entire χ c‖ := by
      by_cases hχ : χ = 1
      · have hne : c ≠ 1 := by intro heq; rw [heq] at hc; norm_num at hc
        have hreg := regular_eq χ hne
        rw [regular, if_pos hχ] at hreg
        rw [entire, if_pos hχ, hreg, norm_mul]
        exact hL.trans (le_mul_of_one_le_left (norm_nonneg _) (by
          have h := re_le_norm (c-1)
          norm_num [sub_re, hc] at h
          exact h))
      · simpa [entire, hχ] using hL
    change Real.exp (-(13*Real.log U)) ≤ ‖entire χ c‖
    rw [Real.exp_neg, he]
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) h4).trans hlower
  · intro z hz
    have hz' := mem_sphere_iff_norm.mp hz
    change ‖z-c‖ = 7/4 at hz'
    have hr := (abs_le.mp (abs_re_le_norm (z-c))).1
    have hre : 1/4 ≤ z.re := by simp only [sub_re, hc, hz'] at hr; linarith
    have hcen : ‖c‖ ≤ |t|+2 := by simpa [hc,hcim,add_comm] using norm_le_abs_re_add_abs_im c
    have hn : ‖z‖+1 ≤ 3*(|t|+2) := by linarith [norm_le_norm_sub_add z c]
    change ‖entire χ z‖ ≤ Real.exp (13*Real.log U)
    rw [he]
    calc
      _ ≤ 200*q*(‖z‖+1)^2 := entire_growth χ hre
      _ ≤ 200*q*(3*(|t|+2))^2 := by gcongr
      _ = 1800*U*(|t|+2) := by unfold U; ring
      _ ≤ 1800*U*U := by gcongr
      _ ≤ U^13 := by
        have h11 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU 11
        norm_num at h11
        calc 1800*U*U ≤ U^11*(U*U) := by
               rw [mul_assoc]
               gcongr
               linarith
             _ = _ := by ring
end GreenDisk

namespace GreenDisk
open Complex ArithmeticFunction Set GlobalTheory.Lin
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
private noncomputable abbrev coeff (n : ℕ) : ℂ := χ n * (vonMangoldt n : ℂ)
private noncomputable def pole : ℂ := if χ=1 then 1 else 0
theorem entire_pole {z : ℂ} (hz : z ≠ 1) (hL : χ.LFunction z ≠ 0) :
    logDeriv (entire χ) z = pole χ / (z-1) + logDeriv χ.LFunction z := by
  by_cases hχ : χ=1
  · have he : entire χ =ᶠ[𝓝 z] ((fun w : ℂ ↦ w-1)*χ.LFunction) := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      simpa [entire, regular, hχ] using (show regular χ w = _ from regular_eq χ hw)
    rw [(logDeriv_congr_nhds he).eq_of_nhds, Pi.mul_def, logDeriv_fun_mul (f := fun w : ℂ ↦ w-1) (g := χ.LFunction) z (sub_ne_zero.mpr hz) hL
      (differentiableAt_id.sub_const _) (χ.differentiableAt_LFunction _ (.inl hz))]
    simp [pole, hχ, logDeriv_apply, deriv_sub_const]
  · simp [entire, pole, hχ]
theorem regularized_taylor {s : ℂ} (hs : 1<s.re) (k : ℕ) :
    (-1 : ℂ)^k * iteratedDeriv k (logDeriv (entire χ)) s / (k.factorial:ℂ) =
      (if χ=1 then 1/(s-1)^(k+1) else 0) - derSeries (fun n : ℕ ↦ χ n) k s := by
  have hsn : s ≠ 1 := by rintro rfl; norm_num at hs
  have heq : logDeriv (entire χ) =ᶠ[𝓝 s] fun z ↦ pole χ / (z-1) - LSeries (coeff χ) z := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) continuous_re).mem_nhds hs] with z hz
    have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
    rw [entire_pole χ h1 (χ.LFunction_ne_zero_of_one_le_re (.inr h1) hz.le),
      show LSeries (coeff χ) z = _ from χ.LSeries_twist_vonMangoldt_eq hz, logDeriv_apply,
      χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, neg_div, sub_neg_eq_add]
  have habs : LSeries.abscissaOfAbsConv (coeff χ) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := (1:ℝ))
      (fun u hu ↦ χ.LSeriesSummable_twist_vonMangoldt (by simpa using hu))).trans_lt (by exact_mod_cast hs)
  have hptr : ContDiffAt ℂ k (fun z : ℂ ↦ pole χ / (z-1)) s := by fun_prop (disch := exact sub_ne_zero.mpr hsn)
  have hr := heq.iteratedDeriv_eq (n := k)
  rw [iteratedDeriv_fun_sub hptr ((LSeries_analyticOnNhd _ s habs).contDiffAt), LSeries_iteratedDeriv k habs,
    congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun y ↦ pole χ / y) (s := 1)) s,
    TauCeti.iteratedDeriv_const_div] at hr
  have hpow (j n : ℕ) : (LSeries.logMul^[j] (coeff χ)) n = Complex.log n^j*coeff χ n := by
    induction j with
    | zero => simp
    | succ j ih => simp only [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ]; ring
  have hDS : LSeries (LSeries.logMul^[k] (coeff χ)) s / (k.factorial:ℂ) =
      derSeries (fun n : ℕ ↦ χ n) k s := by
    rw [LSeries, derSeries, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, hpow, coeff, cpow_neg,
        ← ofReal_natCast n, ← ofReal_log (Nat.cast_nonneg n)]
      ring
  have hsign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  rw [hr, ← hDS]
  have hk : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  by_cases hχ : χ=1 <;> simp only [pole, hχ, if_true, if_false, mul_sub, sub_div, mul_div_assoc',
      ← mul_assoc, hsign, one_mul, mul_one, mul_zero, zero_div]
  all_goals field_simp
end GreenDisk

namespace GreenDisk
open Complex Set GlobalTheory.Lin MeromorphicOn
open scoped Topology
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
theorem analytic_L :
    AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
  (show DifferentiableOn ℂ χ.LFunction {1}ᶜ from fun w hw =>
    (χ.differentiableAt_LFunction w (.inl hw)).differentiableWithinAt).analyticOnNhd isClosed_singleton.isOpen_compl
theorem order_finite {w : ℂ} (h1 : w≠1) :
    analyticOrderAt χ.LFunction w≠⊤ := by
  apply (analytic_L χ).analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1:ℂ)).isPreconnected (x:=2) (by simp) h1
  rw [((analytic_L χ) 2 (by simp)).analyticOrderAt_eq_zero.mpr
    (χ.LFunction_ne_zero_of_one_le_re (.inr (by norm_num)) (by norm_num))]
  simp
theorem entire_one : entire χ 1≠0 := by
  by_cases h : χ=1
  · simpa [entire,h] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa [entire,h] using LFunction_apply_one_ne_zero h
theorem entire_zero_iff {w : ℂ} (h1 : w≠1) :
    entire χ w=0 ↔ χ.LFunction w=0 := by
  by_cases h : χ=1
  · have he := regular_eq χ h1
    rw [regular,if_pos h] at he
    rw [entire,if_pos h,he]
    simp [sub_ne_zero.mpr h1]
  · simp [entire,h]
theorem divisor_order {w c : ℂ} {r : ℝ}
    (hw : w ∈ closedBall c r) (h1 : w ≠ 1) :
    (divisor (entire χ) (closedBall c r) w).toNat = ord χ w := by
  have hD := (entire_diff χ).analyticAt w
  have hU : AnalyticOnNhd ℂ (entire χ) (closedBall c r) := fun z _ ↦ (entire_diff χ).analyticAt z
  have hdiv : divisor (entire χ) (closedBall c r) w = (analyticOrderNatAt (entire χ) w : ℤ) := by
    rw [hU.meromorphicOn.divisor_apply hw, hD.meromorphicOrderAt_eq, analyticOrderNatAt]
    cases analyticOrderAt (entire χ) w <;> simp
  rw [hdiv, Int.toNat_natCast]
  change (analyticOrderAt (entire χ) w).toNat=(analyticOrderAt χ.LFunction w).toNat
  by_cases hχ : χ = 1
  · have hev : entire χ =ᶠ[𝓝 w] ((fun z : ℂ ↦ z-1)*χ.LFunction) := by
      filter_upwards [eventually_ne_nhds h1] with z hz
      simpa [entire, regular, hχ] using regular_eq χ hz
    have hL := analytic_L χ w h1
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z-1) w := analyticAt_id.sub analyticAt_const
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul ha hL, ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1), zero_add]
  · simp [entire, hχ]
theorem divisor_support (t : ℝ) :
    let c := (2:ℂ)+t*I
    let D := divisor (entire χ) (closedBall c (27/16))
    let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
    (S : Set ℂ) = zerosDisc χ c (27/16) ∧
      ∀ w ∈ S, (D w).toNat = ord χ w ∧ (D w : ℂ) = (ord χ w : ℂ) := by
  classical
  let c := (2:ℂ)+t*I
  let D := divisor (entire χ) (closedBall c (27/16))
  let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  have hreg := entire_diff χ
  have hU : AnalyticOnNhd ℂ (entire χ) (closedBall c (27/16)) := fun z _ ↦ hreg.analyticAt z
  have hconn := (convex_closedBall c (27/16:ℝ)).isConnected ⟨c,mem_closedBall_self (by norm_num)⟩
  obtain ⟨hl,hu⟩ := disk_data χ t
  have hf0 : entire χ c ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hl)
  have hz0 := hU.meromorphicNFOn.zero_set_eq_divisor_support (fun w ↦
    hU.meromorphicOrderAt_ne_top_of_exists_ne_zero hconn ⟨c,mem_closedBall_self (by norm_num),hf0⟩ w.property)
  have hS : (S : Set ℂ) = zerosDisc χ c (27/16) := by
    ext w
    change w ∈ (D.finiteSupport (isCompact_closedBall _ _)).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    change w ∈ Function.support ((divisor (entire χ) (closedBall c (27/16))) : ℂ → ℤ) ↔ _
    rw [← hz0]
    change (w ∈ closedBall c (27/16) ∧ entire χ w=0) ↔ ‖w-c‖≤27/16 ∧ (χ≠1 ∨ w≠1) ∧ χ.LFunction w=0
    rw [mem_closedBall_iff_norm]
    by_cases hw : w=1
    · subst w
      simp [entire_one χ]
      exact fun _ hχ=>LFunction_apply_one_ne_zero hχ
    · simp [entire_zero_iff χ hw,hw]
  have hmult {w : ℂ} (hw : w∈S) : (D w).toNat=ord χ w := by
    have hZ : w∈zerosDisc χ c (27/16) := hS ▸ Finset.mem_coe.mpr hw
    exact divisor_order χ (mem_closedBall_iff_norm.mpr hZ.1)
      (fun e=>χ.LFunction_ne_zero_of_one_le_re hZ.2.1 (by simp [e]) hZ.2.2)
  have hcast {w : ℂ} (hw : w ∈ S) : (D w : ℂ) = (ord χ w : ℂ) := by
    have hh : D w = (ord χ w : ℤ) := (Int.toNat_of_nonneg (hU.divisor_nonneg w)).symm.trans (congrArg (fun n : ℕ ↦ (n:ℤ)) (hmult hw))
    exact_mod_cast hh
  exact ⟨hS, fun _ hw ↦ ⟨hmult hw, hcast hw⟩⟩
theorem one_le_order {w : ℂ}
    (h1 : w ≠ 1) (hz : χ.LFunction w = 0) : 1 ≤ ord χ w := by
  exact ENat.toNat_pos (fun h=>(analytic_L χ w h1).analyticOrderAt_eq_zero.mp h hz) (order_finite χ h1)
theorem box_finite {σ T : ℝ} (hσ : 0<σ) :
    (zerosBox χ σ T).Finite := by
  let D := divisor (entire χ) (closedBall 0 (1+T))
  apply (D.finiteSupport (isCompact_closedBall ..)).subset
  intro z hz
  obtain ⟨hl,hr,hi,hz⟩ := hz
  have h1 : z≠1 := fun e => by simp [e] at hr
  have hm : z∈closedBall (0:ℂ) (1+T) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_nonneg (hσ.le.trans hl)]; linarith)
  have he : (D z).toNat = ord χ z := divisor_order χ hm h1
  change D z ≠ 0
  intro e
  have hp := one_le_order χ h1 hz
  rw [e] at he
  simp at he
  omega
end
end GreenDisk

namespace GreenDisk
open Complex Set GlobalTheory.Lin MeromorphicOn
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def diskConstant : ℝ := 13*(2/Real.log (28/27) +
    2*3392*(2 + 2*Real.log 32/Real.log (28/27)))
theorem diskConstant_pos : 0 < diskConstant := by unfold diskConstant; positivity
theorem entire_ne {s : ℂ} (h1 : s≠1) (hL : χ.LFunction s≠0) : entire χ s≠0 := by
  exact mt (entire_zero_iff χ h1).mp hL
theorem entire_expansion (t : ℝ) (k : ℕ) {s : ℂ} {d : ℝ} (hd : 0<d)
    (hsub : d+dist s (2+t*I)≤8/5) (hs : entire χ s≠0) :
    let Z := zerosDisc χ (2+t*I) (27/16)
    Z.Finite ∧ (∑ᶠ w∈Z,(ord χ w:ℝ))≤diskConstant*Real.log (q*(|t|+2)) ∧
      ‖(-1:ℂ)^k*iteratedDeriv k (logDeriv (entire χ)) s / (k.factorial:ℂ) -
        ∑ᶠ w∈Z,(ord χ w:ℂ)/(s-w)^(k+1)‖ ≤ diskConstant*Real.log (q*(|t|+2))/d^k := by
  classical
  let c := (2:ℂ)+t*I
  let A := Real.log ((q:ℝ)*(|t|+2))
  have hA : 0<A := Real.log_pos (by
    have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le (n := q))
    have ht : 1 < |t|+2 := by linarith [abs_nonneg t]
    exact lt_of_lt_of_le ht (le_mul_of_one_le_left (by linarith) hq))
  let D := divisor (entire χ) (closedBall c (27/16))
  let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  have hreg := entire_diff χ
  obtain ⟨hl,hu⟩ := disk_data χ t
  obtain ⟨hS,hm⟩ := divisor_support χ t
  change (S : Set ℂ) = zerosDisc χ c (27/16) at hS
  have hfin : (zerosDisc χ c (27/16)).Finite := hS ▸ S.finite_toSet
  have hset : hfin.toFinset = S := by ext w; simpa using Set.ext_iff.mp hS.symm w
  have hb := expansion (A := 13*A) (by positivity) hd hsub hs
    (fun w _ ↦ hreg.analyticAt w) hl hu k
  obtain ⟨hcount,herr⟩ := hb
  change (∑ w ∈ S, ((D w).toNat:ℝ)) ≤ _ at hcount
  change ‖_ - ∑ w ∈ S, (D w : ℂ) / (s-w)^(k+1)‖ ≤ _ at herr
  rw [Finset.sum_congr rfl (fun w hw ↦ congrArg ((↑):ℕ→ℝ) (hm w hw).1)] at hcount
  rw [Finset.sum_congr rfl (fun w hw ↦ congrArg (· / (s-w)^(k+1)) (hm w hw).2)] at herr
  refine ⟨hfin, ?_, ?_⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin,hset]
    apply hcount.trans
    change 2*(13*A)/Real.log (28/27) ≤ diskConstant*A
    unfold diskConstant
    have hpos : 0≤2*3392*(2+2*Real.log 32/Real.log (28/27))*A := by positivity
    simp only [div_eq_mul_inv] at hpos ⊢
    nlinarith only [hpos]
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin,hset]
    apply herr.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hd.le _))
    change 3392*((2+2*Real.log 32/Real.log (28/27))*(13*A)) ≤ diskConstant*A
    unfold diskConstant
    have h0 : 0 ≤ 2/Real.log (28/27)*A := by positivity
    have haux : 0 ≤ 3392*(2+2*Real.log 32/Real.log (28/27))*A := by positivity
    simp only [div_eq_mul_inv] at h0 haux ⊢
    nlinarith only [h0,haux]
theorem detector_expansion (σ t : ℝ) (k : ℕ) (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    let c := (2:ℂ) + t*I
    let s := (σ:ℂ) + t*I
    let Z := zerosDisc χ c (27/16)
    Z.Finite ∧ (∑ᶠ w ∈ Z, (ord χ w : ℝ)) ≤ diskConstant*Real.log (q*(|t|+2)) ∧
    ‖derSeries (fun n : ℕ ↦ χ n) k s - (if χ=1 then 1/(s-1)^(k+1) else 0) +
      ∑ᶠ w ∈ Z, (ord χ w : ℂ)/(s-w)^(k+1)‖ ≤
      diskConstant*Real.log (q*(|t|+2)) / (σ-2/5)^k := by
  classical
  let c := (2:ℂ)+t*I
  let s := (σ:ℂ)+t*I
  have hsr : s.re=σ := by simp [s]
  have hsn : s≠1 := by intro h; rw [h] at hsr; norm_num at hsr; linarith
  have hsL := χ.LFunction_ne_zero_of_one_le_re (s := s) (.inr hsn) (by linarith)
  have hsub : σ-2/5 + dist s c ≤ 8/5 := by
    rw [dist_eq_norm, show s-c = ((σ-2:ℝ):ℂ) by dsimp [s,c]; push_cast; ring,
      norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨hfin,hct,hh⟩ := entire_expansion χ t k (by linarith : 0<σ-2/5) hsub (entire_ne χ hsn hsL)
  refine ⟨hfin,hct,?_⟩
  rw [regularized_taylor χ (by linarith : 1<s.re) k] at hh
  rw [←norm_neg]
  rw [neg_add_rev,neg_sub,add_comm,←sub_eq_add_neg]
  exact hh
end GreenDisk

namespace GreenLocalGrid
open Complex GlobalTheory.Lin
theorem positive_expansion : Expansion (27/16) GreenDisk.diskConstant (5/3) := by
  intro q _ χ σ t hσ hσ2
  refine ⟨(GreenDisk.detector_expansion χ σ t 0 hσ hσ2).1,?_⟩
  intro k
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have h0 := mul_nonneg GreenDisk.diskConstant_pos.le (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t]) : 1≤(q:ℝ)*(|t|+2)))
  have h := (GreenDisk.detector_expansion χ σ t k hσ hσ2).2.2
  apply h.trans
  rw [div_eq_mul_inv,←inv_pow]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0≤σ-2/5)) _ _) h0
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  linarith
end GreenLocalGrid

namespace GreenFamilyDetector
open Complex ArithmeticFunction GlobalTheory.Lin
open scoped Classical
theorem count_le (Z : Finset ℂ) (w : ℂ → ℝ) (F : ℝ → ℝ) (U h δ M : ℝ) (hh : 0 ≤ h) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hZ : ∀ ρ ∈ Z, |ρ.im| + h ≤ U)
    (hF : IntervalIntegrable F volume (-U) U) (hF0 : ∀ τ, 0 ≤ F τ)
    (h1 : ∀ ρ ∈ Z, ∀ τ, |τ - ρ.im| ≤ h → δ ≤ F τ ∧
      ∑ z ∈ Z.filter (fun z => |τ - z.im| ≤ h), w z ≤ M) :
    δ * (2 * h) * ∑ ρ ∈ Z, w ρ ≤ M * ∫ τ in (-U)..U, F τ := by
  have hU' : -U ≤ U := by linarith
  set g : ℂ → ℝ → ℝ := fun ρ => (Set.Icc (ρ.im - h) (ρ.im + h)).indicator (fun _ => δ * w ρ) with hg
  have hgi : ∀ ρ, IntegrableOn (g ρ) (Set.Icc (-U) U) := fun ρ =>
    (integrableOn_const (by simp)).indicator measurableSet_Icc
  have hint : ∀ ρ ∈ Z, ∫ τ in Set.Icc (-U) U, g ρ τ = δ * (2 * h) * w ρ := by
    intro ρ hρ
    have := hZ ρ hρ
    have h2 := le_abs_self ρ.im
    have h3 := neg_abs_le ρ.im
    rw [hg]
    simp only
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc (by linarith) (by linarith))]
    simp only [setIntegral_const, smul_eq_mul]
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [Finset.mul_sum, ← Finset.sum_congr rfl hint, ← integral_finsetSum _ (fun ρ _ => hgi ρ),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hU',
    ← integral_Icc_eq_integral_Ioc]
  refine integral_mono (integrable_finsetSum _ (fun ρ _ => hgi ρ)) ?_ fun τ => ?_
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hU').1 hF).const_mul M
  · have he : ∑ ρ ∈ Z, g ρ τ = δ * ∑ z ∈ Z.filter (fun z => |τ - z.im| ≤ h), w z := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [hg, Set.indicator, Set.mem_Icc]
      congr 1
      rw [abs_le]
      apply propext
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    simp only
    rw [he]
    rcases (Z.filter (fun z => |τ - z.im| ≤ h)).eq_empty_or_nonempty with h0 | ⟨ρ, hρ⟩
    · rw [h0]; simpa using mul_nonneg hM (hF0 τ)
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 hρ
      obtain ⟨c, d⟩ := h1 ρ a τ b
      calc _ ≤ δ * M := mul_le_mul_of_nonneg_left d hδ
        _ ≤ F τ * M := mul_le_mul_of_nonneg_right c hM
        _ = _ := mul_comm _ _
theorem norm_cpow_le (n : ℕ) (τ : ℝ) : ‖(n : ℂ) ^ (-(τ * I))‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · by_cases h : (-(τ * I) : ℂ) = 0
    · rw [h]; simp
    · rw [Nat.cast_zero, zero_cpow h]; simp
  · rw [norm_natCast_cpow_of_pos hn]; simp
theorem derSeries_twist {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (x τ : ℝ) :
    derSeries (fun n : ℕ => χ (n : ZMod q)) k ((x : ℝ) + τ * I) =
      derSeries (fun n : ℕ => χ (n : ZMod q) * (n : ℂ) ^ (-(τ * I))) k (x : ℝ) := by
  unfold derSeries
  refine tsum_congr fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [neg_add, cpow_add _ _ (by exact_mod_cast hn.ne')]
    ring
theorem finite_zerosBox {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (T : ℝ) (hσ : 0 < σ) :
    (zerosBox χ σ T).Finite := GreenDisk.box_finite χ hσ
open Finset in
theorem principal_height : ∃ η : ℝ, 0 < η ∧ ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 - η ≤ s.re → s.re < 1 →
    LFunction (1 : DirichletCharacter ℂ q) s = 0 → 3 ≤ |s.im| := by
  classical
  let B := (finite_zerosBox (1 : DirichletCharacter ℂ 1) 3
    (σ:=1/2) (by norm_num)).toFinset
  let S := insert (1/2:ℂ) B
  have hn : S.Nonempty := insert_nonempty ..
  let m := S.sup' hn Complex.re
  have hm : m<1 := by
    simp only [m,sup'_lt_iff]
    intro z hz; rcases mem_insert.mp hz with rfl|hb
    · norm_num
    · simp only [B,Set.Finite.mem_toFinset] at hb; exact hb.2.1
  refine ⟨(1-m)/2,by linarith,?_⟩
  intro q _ z hre hr hz
  by_contra! ht
  have hhalf : (1/2:ℝ) ≤ m := by simpa using S.le_sup' Complex.re (mem_insert_self ..)
  have hz1 := (GreenLevel.zero_order (one_dvd q) (1:DirichletCharacter ℂ 1) (s:=z) (by linarith) (by rintro rfl; simpa using hr)).1.mp (by simpa using hz)
  have hb : z∈B := by simp only [B,Set.Finite.mem_toFinset]; exact ⟨by linarith,hr,ht.le,hz1⟩
  have := S.le_sup' Complex.re (mem_insert_of_mem hb)
  linarith
theorem near {ρ : ℂ} {σ r τ : ℝ} (h1 : σ ≤ ρ.re) (h2 : ρ.re < 1) (h3 : 2 * (1 - σ) ≤ r)
    (h4 : |τ - ρ.im| ≤ r / 2) : ‖ρ - (1 + τ * I)‖ ≤ r := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (ρ - (1 + τ * I)).re = ρ.re - 1 := by simp
  have e2 : (ρ - (1 + τ * I)).im = ρ.im - τ := by simp
  rw [e1, e2, abs_sub_comm ρ.im, abs_of_neg (by linarith)]
  linarith
end GreenFamilyDetector

namespace GreenPureClip
open GreenMean Complex Real ArithmeticFunction
open scoped Classical
theorem off_point (c : ℕ→ℂ) (hc : ∀ n, ‖c n‖≤1) {H r : ℝ} (hH : 1≤H) (hr : 0<r)
    (hrH : 4*r≤1/H) {K k : ℕ} (hk : K≤k) (hk' : k≤2*K) (n : ℕ) (hm : n∉span H K r) :
    ‖raw c k r n‖ ≤ (1/H)^k * (Λ n*(n:ℝ)^(-(1+r/4)) + pp n*(n:ℝ)^(-(3/4:ℝ))) := by
  have hH0 : 0<H := by linarith
  have hp : 0≤pp n := by unfold pp; split <;> simp
  by_cases hn : n=0
  · subst n; simp [raw,pp]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let x := r*Real.log n
  have hx : 0≤x := mul_nonneg hr.le (log_natCast_nonneg _)
  have hw : 0≤w k (r*Real.log n) := w_nonneg k hx
  have hc' : ‖((Λ n:ℝ):ℂ)*c n/n‖ ≤ Λ n/n := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (hc n) vonMangoldt_nonneg) hn0.le
  have fpos : 0≤Λ n*(n:ℝ)^(-(1+r/4)) := by positivity
  have gpos : 0≤pp n*(n:ℝ)^(-(3/4:ℝ)) := by positivity
  have nfull : Λ n/n*Real.exp (-x/4) = Λ n*(n:ℝ)^(-(1+r/4)) := by
    rw [show -(1+r/4)=(-1)+(-r/4) by ring,rpow_add hn0,rpow_neg_one,rpow_def_of_pos hn0]
    dsimp [x]; rw [show Real.log n*(-r/4)= -(r*Real.log n)/4 by ring]; ring
  by_cases prime : n.Prime
  · have hg : pp n=0 := by simp [pp,prime]
    rw [hg,zero_mul,add_zero]
    let lo := (K:ℝ)/(4*H)
    let hi := 16*H*K
    have iffmem : n∈span H K r ↔ lo<x ∧ x≤hi := by
      unfold span primeWindow
      rw [mem_filter,mem_Ioc,and_iff_left prime,Nat.floor_lt (exp_nonneg _),Nat.le_floor_iff (exp_nonneg _),
         ←Real.log_lt_log_iff (Real.exp_pos _) hn0,←Real.log_le_log_iff hn0 (Real.exp_pos _),Real.log_exp,Real.log_exp]
      dsimp [x,lo,hi]
      rw [div_lt_iff₀ hr,le_div_iff₀ hr]; ring_nf
    have h : w k x ≤ (1/H)^k*Real.exp (-x/4) := by
      by_cases hlo : lo<x
      · apply kernel_large hH hk'; by_contra! he; exact hm (iffmem.mpr ⟨hlo,he.le⟩)
      · exact kernel_small hH hx hk (le_of_not_gt hlo)
    rw [raw,norm_mul,norm_real,norm_of_nonneg hw,←nfull]
    exact (mul_le_mul hc' h hw (by positivity)).trans_eq (by ring)
  · have wpp : w k x ≤ (1/H)^k * (n:ℝ)^(1/4:ℝ) := by
      have h := tilt k (t:=1/(4*r)) (by positivity) hx
      rw [one_div_one_div] at h
      rw [rpow_def_of_pos hn0]
      refine h.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hrH _) (Real.exp_le_exp.mpr ?_) (exp_nonneg _) (by positivity))
      dsimp [x]
      rw [sub_mul,one_mul,show 1/(4*r)*(r*Real.log n)=Real.log n/4 by field_simp]
      linarith only [hx]
    have h := mul_le_mul hc' wpp hw (by positivity)
    simp only [raw,norm_mul,norm_real,norm_of_nonneg hw]
    apply h.trans
    apply le_trans (le_of_eq (b:=(1/H)^k*(pp n*(n:ℝ)^(-(3/4:ℝ)))) ?_) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left fpos) (by positivity))
    rw [pp,if_neg prime,show -(3/4:ℝ) = (-1)+(1/4) by norm_num,rpow_add hn0,rpow_neg_one]; ring
theorem clipped {D : ℝ} (mass : ∀ r : ℝ, 0<r → r≤1 →
    let f := fun n : ℕ => Λ n*(n:ℝ)^(-(1+r/4))
    let g := fun n : ℕ => pp n*(n:ℝ)^(-(3/4:ℝ))
    Summable f ∧ Summable g ∧ (∑' n,f n)+(∑' n,g n) ≤ D/r)
    {H r : ℝ} (hH : 1≤H) (hr : 0<r) (hr1 : r≤1) (hrH : 4*r≤1/H)
    (c : ℕ→ℂ) (hc : ∀ n,‖c n‖≤1) {K k : ℕ} (hk : K≤k) (hk' : k≤2*K) :
    ‖(r:ℂ)^k*logDerivativeSeries c k (1+(r:ℂ)) - ∑ n∈span H K r,raw c k r n‖ ≤ (1/H)^k*(D/r) := by
  obtain ⟨F,G,hm⟩ := mass r hr hr1
  let f (n : ℕ) := if n∈span H K r then raw c k r n else 0
  let E := fun n => raw c k r n-f n
  have C := ((F.hasSum.add G.hasSum).mul_left ((1/H)^k))
  have B (n : ℕ) : ‖E n‖ ≤ (1/H)^k * (Λ n*(n:ℝ)^(-(1+r/4)) + pp n*(n:ℝ)^(-(3/4:ℝ))) := by
    by_cases hm : n∈span H K r
    · simp only [E,f,if_pos hm,sub_self,norm_zero]
      have hpp : 0≤pp n := by unfold pp; split <;> simp
      positivity
    · simpa [E,f,hm] using off_point c hc hH hr hrH hk hk' n hm
  have S : Summable E := Summable.of_norm_bounded C.summable B
  have J : HasSum f (∑ n∈span H K r,raw c k r n) := by
    have J₀ : HasSum f (∑ n∈span H K r,f n) := hasSum_sum_of_ne_finset_zero (fun n hn=>by simp [f,hn])
    exact (sum_congr rfl fun n hn=>by simp [f,hn] : (∑ n∈span H K r,f n)=∑ n∈span H K r,raw c k r n) ▸ J₀
  have P := S.hasSum.add J
  have e (n : ℕ) : E n+f n=raw c k r n := by simp [E]
  simp_rw [e] at P
  rw [←raw_series c k r,P.tsum_eq,add_sub_cancel_right]
  have Sn := S.norm
  apply (norm_tsum_le_tsum_norm Sn).trans
  exact (Sn.tsum_le_tsum B C.summable).trans (C.tsum_eq ▸ mul_le_mul_of_nonneg_left hm (by positivity))
end GreenPureClip

namespace GreenSharedDisk
open Complex GlobalTheory.Lin GreenLocalGrid
variable {q : ℕ} [NeZero q]
def center (x t : ℝ) : ℂ := x+t*I
section
variable (χ : DirichletCharacter ℂ q)
include χ
def wide (t : ℝ) := zerosDisc χ (center 2 t) (27/16)
theorem finite (t:ℝ) : (wide χ t).Finite :=
  (GreenDisk.detector_expansion χ 2 t 0 (by norm_num) (by norm_num)).1
def W (t : ℝ) := (finite χ t).toFinset
def P (s : ℂ) (k : ℕ) := if χ=1 then 1/(s-1)^(k+1) else 0
def F (s : ℂ) (k : ℕ) := derSeries (fun n : ℕ=>χ (n:ZMod q)) k s
end
section
variable {χ : DirichletCharacter ℂ q}
theorem pole {r t : ℝ} (ht : χ≠1 ∨ 2≤|t|) (k : ℕ) :
    ‖P χ (center (1+r) t) k‖≤1 := by
  by_cases hc : χ=1
  · have he : 1≤‖center (1+r) t-1‖ := by
      have hi := abs_im_le_norm (center (1+r) t-1)
      rw [show (center (1+r) t-1).im=t by simp [center]] at hi; linarith [ht.resolve_left (by simp [hc])]
    rw [P,if_pos hc,norm_div,norm_one,norm_pow,div_le_one (by positivity)]
    exact one_le_pow₀ he
  · simp [P,hc]
theorem distance {r t : ℝ} {w : ℂ} (hw : w∈W χ t) :
    r≤(center (1+r) t-w).re := by
  obtain ⟨_,hm,hz⟩ := (finite χ t).mem_toFinset.mp hw
  have := lt_of_not_ge (fun hg=>LFunction_ne_zero_of_one_le_re χ hm hg hz)
  simp [center]; linarith
theorem inc {t r : ℝ} (hr : r≤1/2) :
    zerosDisc χ (1+t*I) r ⊆ wide χ t := by
  rintro w ⟨hw,hp,hz⟩
  refine ⟨?_,hp,hz⟩
  have d := norm_sub_le_norm_sub_add_norm_sub w (1+t*I) (center 2 t)
  rw [show (1+(t:ℂ)*I)-center 2 t= -1 by dsimp [center]; push_cast; ring,norm_neg,norm_one] at d
  linarith
theorem near_score {t r : ℝ} {w : ℂ} (hr : 0<r)
    (hw : w∈W χ t) (hd : ‖w-(1+t*I)‖≤r) : 1/2≤‖(r:ℂ)/(center (1+r) t-w)‖ := by
  let s := center (1+r) t
  have hpos : 0<‖s-w‖ := hr.trans_le ((distance hw).trans (re_le_norm _))
  have d := norm_sub_le_norm_sub_add_norm_sub s (1+t*I) w
  rw [show s-(1+t*I)=(r:ℂ) by dsimp [s,center]; push_cast; ring,norm_real,Real.norm_of_nonneg hr.le,norm_sub_rev (1+t*I)] at d
  change 1/2≤‖(r:ℂ)/(s-w)‖
  rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,le_div_iff₀ hpos]; linarith
end
theorem expansion (χ : DirichletCharacter ℂ q) {r t L : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hL : Real.log (q*(|t|+2))≤L) (k : ℕ) :
    let s := center (1+r) t
    ‖F χ s k-P χ s k+∑ w∈W χ t,(ord χ w:ℂ)/(s-w)^(k+1)‖≤GreenDisk.diskConstant*L*(5/3)^k := by
  obtain ⟨hf,H⟩ := positive_expansion q χ (1+r) t (by linarith) (by linarith)
  have h := (H k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL GreenDisk.diskConstant_pos.le) (by positivity))
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h; exact h
theorem score_energy (χ : DirichletCharacter ℂ q) {r t L D : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hL : Real.log (q*(|t|+2))≤L) (hL0 : 0≤L) (ht : χ≠1 ∨ 2≤|t|) (hD : 0≤D)
    (hd : ‖F χ (center (1+r) t) 0‖≤D/r) :
    let s := center (1+r) t
    ∑ w∈W χ t,(ord χ w:ℝ)*‖(r:ℂ)/(s-w)‖^2 ≤ (D+1+GreenDisk.diskConstant)*(1+r*L) := by
  let s := center (1+r) t
  let U := 1/r+L
  have hu : r*U=1+r*L := by dsimp [U]; field_simp
  have hx : 1≤r*U := by rw [hu]; linarith [mul_nonneg hr.le hL0]
  have he := expansion χ hr hr1 (hL.trans (le_add_of_nonneg_left (one_div_nonneg.mpr hr.le) : L≤U)) 0
  simp only [Nat.zero_add,pow_one,pow_zero,mul_one] at he
  have E := moment_energy (W χ t) (ord χ) s id hr hx hD (fun _ hw=>distance hw)
    (F χ s 0) (P χ s 0) hd (pole ht 0) he hr1
  rwa [hu] at E
end GreenSharedDisk

namespace GreenSharedDisk
open Complex GlobalTheory.Lin GreenLocalGrid
theorem detected : ∃ A J r₀ : ℝ, 1≤A ∧ 0<J ∧ 0<r₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (t r L : ℝ) (K : ℕ) (u : ℂ), (χ≠1 ∨ 2≤|t|) → Real.log (q*(|t|+2))≤L →
      1/L≤r → r≤r₀ → J*r*L≤K → LFunction χ u=0 → ‖u-(1+t*I)‖≤r →
      ∃ k : ℕ,K≤k ∧ k≤2*K ∧ 1/(A*r)^(k+1)≤‖derSeries (fun n : ℕ=>χ (n:ZMod q)) k ((1+r:ℝ)+t*I)‖ := by
  obtain ⟨D,hD,dh⟩ := der_zero
  let C := GreenDisk.diskConstant
  have hC : 0<C := GreenDisk.diskConstant_pos
  let J := 2*1152^2*(D+1+C)
  refine ⟨1152,J,(1/1152)^2/(5/3),by norm_num,by dsimp [J]; positivity,by norm_num,?_⟩
  intro q _ χ t r L K u ht hL hl hr hK hz hn
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hL0 : 0<L := (Real.log_pos (one_lt_mul_of_le_of_lt hq (by linarith [abs_nonneg t]))).trans_le hL
  have hr0 := (one_div_pos.mpr hL0).trans_le hl
  have hRL : 1≤r*L := (div_le_iff₀ hL0).mp hl
  have hr2 : r≤1/2 := by linarith
  have neq : u≠1 := by
    rintro rfl
    rcases ht with hc|hc
    · exact LFunction_apply_one_ne_zero hc hz
    · simp [show (1:ℂ)-(1+t*I)= -(t*I) by ring,Real.norm_eq_abs] at hn; linarith
  have hw : u∈W χ t := (finite χ t).mem_toFinset.mpr (inc hr2 (show u∈zerosDisc χ (1+t*I) r from ⟨hn,Or.inr neq,hz⟩))
  let s := center (1+r) t
  have E := score_energy χ hr0 (by linarith) hL hL0.le ht (by linarith : 0≤D) (dh q χ t r hr0 (by linarith))
  have he : 1152^2*(∑ w∈W χ t,(ord χ w:ℝ)*‖(r:ℂ)/(s-w)‖^2) ≤ K := by
    apply (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ)≤1152^2)).trans
    calc _ ≤ 1152^2*((D+1+C)*(2*(r*L))) := by gcongr; linarith
         _ = J*r*L := by dsimp [J]; ring
         _ ≤ _ := hK
  have hJ : C+1≤J := by dsimp [J]; linarith
  have hCoeff : (C+1)*(r*L)≤K := (mul_le_mul_of_nonneg_right hJ (by positivity)).trans (by simpa [mul_assoc] using hK)
  have hK1 : 1≤(K:ℝ) := (one_le_mul_of_one_le_of_one_le (by linarith : 1≤C+1) hRL).trans hCoeff
  exact recover (W χ t) (ord χ) s id (F χ s) (P χ s) (pole ht) (by norm_num : (1:ℝ)≤5/3) hr0
    (by linarith) hRL (by exact_mod_cast hK1) hCoeff he hw (GreenDisk.one_le_order χ neq hz)
    (near_score hr0 hw hn) (expansion χ hr0 (by linarith) hL)
theorem few : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t r : ℝ),
    (χ≠1 ∨ 2≤|t|) → 0<r → r≤1/2 → (zerosDisc χ (1+t*I) r).Finite ∧
      (∑ᶠ w ∈ zerosDisc χ (1+t*I) r,(ord χ w:ℝ))≤C*(1+r*Real.log (q*(|t|+2))) := by
  obtain ⟨D,hD,dh⟩ := der_zero
  have hC := GreenDisk.diskConstant_pos
  refine ⟨4*(D+1+GreenDisk.diskConstant),by positivity,?_⟩
  intro q _ χ t r ht hr hr2
  let L := Real.log (q*(|t|+2))
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hL : 0≤L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t]))
  have hy := (finite χ t).subset (inc hr2)
  have sub : hy.toFinset ⊆ W χ t := fun _ hw => (finite χ t).mem_toFinset.mpr (inc hr2 (hy.mem_toFinset.mp hw))
  refine ⟨hy,?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hy]
  let wgt (w:ℂ) := (ord χ w:ℝ)*‖(r:ℂ)/(center (1+r) t-w)‖^2
  have E := score_energy χ hr (by linarith) le_rfl hL ht (by linarith : 0≤D) (dh q χ t r hr (by linarith))
  calc ∑ w∈hy.toFinset,(ord χ w:ℝ) ≤ ∑ w∈hy.toFinset,4*wgt w := by
         apply sum_le_sum; intro w hw
         have s := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (near_score hr (sub hw) (hy.mem_toFinset.mp hw).1) 2
         dsimp [wgt]; nlinarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (ord χ w))]
       _ ≤ 4*∑ w∈W χ t,wgt w := by rw [←mul_sum]; apply mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold wgt; positivity)) (by norm_num)
       _ ≤ _ := (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
end GreenSharedDisk

namespace GreenPolynomialDetector
open Complex ArithmeticFunction GlobalTheory.Lin GreenMean
open scoped Classical
def coeff (H r : ℝ) (K k p : ℕ) : ℂ :=
  (Real.log p/p*w k (r*Real.log p):ℝ)
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (H r : ℝ)
def polynomial (K k : ℕ) (t : ℝ) : ℂ :=
  ∑ p∈span H K r, coeff H r K k p*χ p*(p:ℂ)^(-(t:ℂ)*I)
def energy (K : ℕ) (t : ℝ) :=
  ∑ k∈range (2*K+1), ‖polynomial χ H r K k t‖^2
end
theorem coeff_bound {H r : ℝ} (hH : 0≤H) (hr : 0≤r) (K k p : ℕ) :
    ‖coeff H r K k p‖ ≤ Real.log p/p := by
  have h₁ : 0≤r*Real.log p := mul_nonneg hr (Real.log_natCast_nonneg _)
  rw [coeff,norm_real,Real.norm_of_nonneg (by positivity [w_nonneg k h₁])]
  exact mul_le_of_le_one_right (by positivity) (kernel_le_one k h₁)
theorem polynomial_lower : ∃ A H C r₀ : ℝ, 1≤A ∧ 1≤H ∧ 0<C ∧ 0<r₀ ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ r L : ℝ) (K:ℕ) (ρ:ℂ),
    (χ≠1 ∨ 2≤|τ|) → Real.log (q*(|τ|+2))≤L → 0<r → 1/L≤r → r≤r₀ → C*r*L≤K → 1≤K →
    LFunction χ ρ=0 → ‖ρ-(1+τ*I)‖≤r →
    ((1/A)^(2*K)/(2*A*r))^2 ≤ energy χ H r K τ := by
  obtain ⟨A,C,r₁,hA,hC,hr₁,det⟩ := GreenSharedDisk.detected
  obtain ⟨D,hD,mass⟩ := masses
  let H := 2*A^2*D
  have hH : 1≤H := by dsimp [H]; nlinarith [mul_le_mul (show 1≤A^2 by nlinarith [sq_nonneg (A-1)]) hD (by norm_num) (by positivity)]
  have hH0 : 0<H := by linarith
  refine ⟨A,H,C,min r₁ (1/(4*H)),hA,hH,hC,lt_min hr₁ (by positivity),?_⟩
  intro q _ χ τ r L K ρ hχ hlog hr hrL hrr hKC hK hzero hnear
  obtain ⟨k,lo,hi,hk⟩ := det q χ τ r L K ρ hχ hlog hrL (hrr.trans (min_le_left _ _)) hKC hzero hnear
  rw [GreenFamilyDetector.derSeries_twist] at hk
  let c (n:ℕ) := χ (n:ZMod q)*(n:ℂ)^(-((τ:ℂ)*I))
  have hc (n:ℕ) : ‖c n‖≤1 := by dsimp only [c]; rw [norm_mul]; exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (GreenFamilyDetector.norm_cpow_le n τ)
  have hr4 := hrr.trans (min_le_right _ _)
  have hrH : 4*r≤1/H := by field_simp at hr4 ⊢; linarith only [hr4]
  have hr1 : r≤1 := hr4.trans ((div_le_one (by positivity)).mpr (by linarith))
  have low := lower_clip hA hD hr (H:=H) rfl (by omega : 0<k) hi (by simpa [c,derSeries,logDerivativeSeries] using hk)
    (GreenPureClip.clipped mass hH hr hr1 hrH c hc lo hi)
  have eq : (∑ p∈span H K r,raw c k r p)=polynomial χ H r K k τ := by
    apply sum_congr rfl; intro p hp
    rw [raw,vonMangoldt_apply_prime (mem_filter.mp hp).2]
    simp only [coeff,c,ofReal_mul,ofReal_div,ofReal_natCast,neg_mul]; ring
  rw [eq] at low
  exact (pow_le_pow_left₀ (by positivity) low 2).trans (single_le_sum (f:=fun j=>‖polynomial χ H r K j τ‖^2) (fun _ _=>sq_nonneg _) (mem_range.mpr (by omega)))
end GreenPolynomialDetector
