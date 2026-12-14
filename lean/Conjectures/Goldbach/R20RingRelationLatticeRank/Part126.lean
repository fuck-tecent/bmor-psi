import Conjectures.Goldbach.R20RingRelationLatticeRank.Part031
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part095
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part099
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part101
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part110
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part112
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part116
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part119
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part125

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Real MeasureTheory
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def SparseTables : Prop :=
  (missingDiff 100000000 75694080).card ≤ 1421876 ∧
  (missingDiff (10^10) 1211105280).card ≤ 14331148 ∧
  (missingDiff (10^13) 4960687226880).card ≤ 57631744515

private theorem fewer_holes {start p d : ℕ} (le : start ≤ p) :
    missingDiff p d ⊆ missingDiff start d := by
  classical
  intro z hz
  simp only [missingDiff, mem_filter] at hz ⊢
  obtain ⟨interval, even, absent⟩ := hz
  refine ⟨interval,even,?_⟩
  rintro ⟨a, ha, c, hc, eqc⟩
  exact absent ⟨a,support_mono (Nat.sub_le_sub_right le 1) ha,
    c,support_mono (Nat.sub_le_sub_right le 1) hc,eqc⟩

private theorem invLog {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1/log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuousOn_const.div
    (continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1] : 0<t))
    (fun t ht => (log_pos (by linarith [ht.1])).ne')

private theorem window {p d start bound : ℕ} {K S L : ℝ}
    (est : piEstimate K) (lo : 2657+d ≤ p) (dpos : 0 < d)
    (start_ok : start ≤ p) (prime : p.Prime)
    (holes : (missingDiff start d).card ≤ bound)
    (root : sqrt (p:ℝ) ≤ S) (logp : log (p:ℝ) ≤ L)
    (margin : ((bound:ℝ)+1+S*L/12)*L < d) : witnessed (support p) p := by
  classical
  let u := p-d
  have identity : u+d=p := by dsimp [u]; omega
  have umin : 2657 ≤ u := by omega
  have up : u < p := by omega
  have ur : (2:ℝ) ≤ u := by exact_mod_cast (by omega : 2 ≤ u)
  have upr : (u:ℝ) ≤ p := by exact_mod_cast up.le
  have lp : 0 < log (p:ℝ) := log_pos (by linarith)
  have lpos : 0 < L := lp.trans_le logp
  have sr : 0 ≤ S := (sqrt_nonneg _).trans root
  have er {n : ℕ} (hn : 2657 ≤ n) (np : n ≤ p) :
      sqrt n * log n / (8*π) ≤ S*L/24 := by
    have nr : (n:ℝ) ≤ p := by exact_mod_cast np
    have nn : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have prod : sqrt n * log n ≤ S*L := mul_le_mul
      ((sqrt_le_sqrt nr).trans root) ((log_le_log (by linarith) nr).trans logp)
      (log_pos nn).le sr
    apply (div_le_div_of_nonneg_right prod (by positivity)).trans
    exact div_le_div_of_nonneg_left (mul_nonneg sr lpos.le) (by norm_num) (by linarith [pi_gt_three])
  have low := (neg_le_neg (er (umin.trans up.le) le_rfl)).trans
    (abs_le.mp (est p (umin.trans up.le))).1
  have high := (abs_le.mp (est u umin)).2.trans (er umin up.le)
  have addI := intervalIntegral.integral_add_adjacent_intervals
    (invLog (by norm_num : (1:ℝ)<2) ur) (invLog (by linarith) upr)
  have intBound : ((p:ℝ)-u)/L ≤ ∫ t in (u:ℝ)..(p:ℝ), 1/log t := by
    have mono := intervalIntegral.integral_mono_on (μ:=volume) upr
      (continuous_const.intervalIntegrable ..) (invLog (by linarith) upr)
      (fun t ht => one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
        ((log_le_log (by linarith [ht.1]) ht.2).trans logp))
    simpa [div_eq_mul_inv] using mono
  have idR : (u:ℝ)+d=p := by exact_mod_cast identity
  have gain : (bound:ℝ)+1+S*L/12 < ((p:ℝ)-u)/L := by
    apply (lt_div_iff₀ lpos).mpr
    linarith only [idR,margin]
  by_contra bad
  have cnt := missingDiff_of_exception (by omega : 2 ≤ u) up prime bad
  have eqD : p-u=d := by omega
  rw [eqD] at cnt
  have hcard := (card_le_card (fewer_holes (d:=d) start_ok)).trans holes
  have falseN : Nat.primeCounting p ≤ bound + Nat.primeCounting u + 1 := by omega
  have falseR : (Nat.primeCounting p : ℝ) ≤ bound + (Nat.primeCounting u:ℝ) + 1 := by
    exact_mod_cast falseN
  linarith only [falseR,low,high,addI,intBound,gain]

private theorem log_cut {p n : ℕ} (hp : 0 < p) (hn : p ≤ 2^n) :
    log (p:ℝ) ≤ (n:ℝ)*(694/1000) := by
  have pr : (p:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hn
  have l := log_le_log (show 0 < (p:ℝ) by exact_mod_cast hp) pr
  rw [log_pow] at l
  exact l.trans (mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9]) (by positivity))

theorem first_100_billion (grh : DirichletLNonvanishingRightOfHalf)
    (zeros : (missingDiff 100000000 20000000).card ≤ 0) {p : ℕ}
    (h7 : 7 ≤ p) (hi : p ≤ 10^11) (prime : p.Prime) : witnessed (support p) p := by
  by_cases small : p ≤ 100000000
  · exact Certificate.verified_witnesses p h7 small prime
  obtain ⟨_,est⟩ := desk_pi_estimate grh
  apply window (S:=317000) (L:=26) est (by omega) (by decide) (by omega) prime zeros
  · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 317000^2)⟩
  · exact (log_cut (by omega) (hi.trans (by decide : (10:ℕ)^11 ≤ 2^37))).trans (by norm_num)
  · norm_num

theorem middle_for_progression (grh : DirichletLNonvanishingRightOfHalf)
    (holes : (missingDiff (10^11) 14533263360).card ≤ 200000000)
    {p : ℕ} (start : 10^11 < p) (hi : p ≤ 2000000000000000) (prime : p.Prime) :
    witnessed (support p) p := by
  obtain ⟨_,est⟩ := desk_pi_estimate grh
  apply window (S:=45000000) (L:=36) est (by omega) (by decide) start.le prime holes
  · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 45000000^2)⟩
  · exact (log_cut (by omega) (hi.trans (by decide : (2000000000000000:ℕ) ≤ 2^51))).trans (by norm_num)
  · norm_num

theorem middle_from_no_holes (grh : DirichletLNonvanishingRightOfHalf)
    (holes : (missingDiff (10^11) 5033164800).card ≤ 0)
    {p : ℕ} (start : 10^11 < p) (hi : p ≤ 2000000000000000) (prime : p.Prime) :
    witnessed (support p) p := by
  obtain ⟨_,est⟩ := desk_pi_estimate grh
  apply window (S:=45000000) (L:=36) est (by omega) (by decide) start.le prime holes
  · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 45000000^2)⟩
  · exact (log_cut (by omega) (hi.trans (by decide : (2000000000000000:ℕ) ≤ 2^51))).trans (by norm_num)
  · norm_num

theorem finite_witness (grh : DirichletLNonvanishingRightOfHalf) (tables : SparseTables)
    {p : ℕ} (h7 : 7 ≤ p) (hi : p ≤ 10^20) (prime : p.Prime) : witnessed (support p) p := by
  by_cases h0 : p ≤ 100000000
  · exact Certificate.verified_witnesses p h7 h0 prime
  obtain ⟨K,est⟩ := desk_pi_estimate grh
  obtain ⟨t₁,t₂,t₃⟩ := tables
  by_cases h1 : p ≤ 10^10
  · apply window (S:=100000) (L:=24) est (by omega) (by decide) (by omega) prime t₁
    · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 100000^2)⟩
    · exact (log_cut (by omega) (h1.trans (by decide : (10:ℕ)^10 ≤ 2^34))).trans (by norm_num)
    · norm_num
  by_cases h2 : p ≤ 10^13
  · apply window (S:=3200000) (L:=31) est (by omega) (by decide) (by omega) prime t₂
    · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 3200000^2)⟩
    · exact (log_cut (by omega) (h2.trans (by decide : (10:ℕ)^13 ≤ 2^44))).trans (by norm_num)
    · norm_num
  apply window (S:=10000000000) (L:=47) est (by omega) (by decide) (by omega) prime t₃
  · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 10000000000^2)⟩
  · exact (log_cut (by omega) (hi.trans (by decide : (10:ℕ)^20 ≤ 2^67))).trans (by norm_num)
  · norm_num

def SineTables : Prop :=
  (missingDiff 100000000 75694080).card ≤ 1421876 ∧
  (missingDiff (10^10) 2422210560).card ≤ 40000000 ∧
  (missingDiff (10^14) 79370995630080).card ≤ 720000000000

theorem through_linnik_threshold (grh : DirichletLNonvanishingRightOfHalf) (tables : SineTables)
    {p : ℕ} (h7 : 7 ≤ p) (hi : p ≤ 18888854245460153466880) (prime : p.Prime) :
    witnessed (support p) p := by
  by_cases h0 : p ≤ 100000000
  · exact Certificate.verified_witnesses p h7 h0 prime
  obtain ⟨K,est⟩ := desk_pi_estimate grh
  obtain ⟨t₁,t₂,t₃⟩ := tables
  by_cases h1 : p ≤ 10^10
  · apply window (S:=100000) (L:=24) est (by omega) (by decide) (by omega) prime t₁
    · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 100000^2)⟩
    · exact (log_cut (by omega) (h1.trans (by decide : (10:ℕ)^10 ≤ 2^34))).trans (by norm_num)
    · norm_num
  by_cases h2 : p ≤ 10^14
  · apply window (S:=10000000) (L:=33) est (by omega) (by decide) (by omega) prime t₂
    · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 10000000^2)⟩
    · exact (log_cut (by omega) (h2.trans (by decide : (10:ℕ)^14 ≤ 2^47))).trans (by norm_num)
    · norm_num
  apply window (S:=138000000000) (L:=52) est (by omega) (by decide) (by omega) prime t₃
  · exact sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 138000000000^2)⟩
  · exact (log_cut (by omega) (hi.trans (by decide : (18888854245460153466880:ℕ) ≤ 2^74))).trans (by norm_num)
  · norm_num

theorem rank_from_sine_tail (grh : DirichletLNonvanishingRightOfHalf) (tables : SineTables)
    (tail : ∀ p : ℕ, 18888854245460153466880 < p → p.Prime → witnessed (support p) p) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  rw [global_rank_iff_witnesses]
  intro p h7 prime
  by_cases hi : p ≤ 18888854245460153466880
  · exact through_linnik_threshold grh tables h7 hi prime
  · exact tail p (by omega) prime

theorem rank_from_sparse_and_minor (grh : DirichletLNonvanishingRightOfHalf) (tables : SparseTables)
    (minor : ∀ p : ℕ, 10^20 < p → p.Prime → ∀ α ∉ majorSet p,
      ‖anchorFourierSum p α‖ ≤ 0.18*p/log p) : ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  rw [global_rank_iff_witnesses]
  intro p h7 prime
  by_cases hi : p ≤ 10^20
  · exact finite_witness grh tables h7 hi prime
  have hp := lt_of_not_ge hi
  apply witness_of_signed_count hp.le
  have cnt := signedFourierIntegral_eq_signedCount (p:=p) (by omega)
  have sharp : Continuous (sharpFourierSum p) :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (fourier _).continuous
  have anchor : Continuous (anchorFourierSum p) := by
    apply continuous_tsum (fun n => continuous_const.mul (fourier _).continuous)
      (summable_anchorWeight (by omega : 0 < p))
    intro n α
    change ‖(anchorWeight p n : ℂ) * fourier (n : ℤ) α‖ ≤ _
    simp [fourier_apply, Circle.norm_coe, Real.norm_of_nonneg (anchorWeight_nonneg p n)]
  have cont : Continuous (integrand p) :=
    ((sharp.pow 2).mul (Complex.continuous_conj.comp anchor)).mul (fourier _).continuous
  have split := integral_add_compl (measurable_majorSet p)
    (cont.integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle) (.of_compactSpace _))
  change _ + _ = signedFourierIntegral p at split
  rw [cnt] at split
  have eq := congrArg Complex.re split
  rw [Complex.add_re,Complex.ofReal_re] at eq
  have small := minor_contribution hp.le grh (minor p hp prime)
  have lower := (abs_le.mp ((Complex.abs_re_le_norm _).trans small)).1
  have major := exponential_major_lower_bound Conjectures.Goldbach.GmUnsmoothPsiAp grh hp.le prime
  linarith only [major,lower,eq,sq_nonneg (p:ℝ)]

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Real ArithmeticFunction
open scoped Classical

noncomputable def stepHoles (cap stride n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun j => ¬∃ a ∈ support (cap-1), ∃ c ∈ support (cap-1), a+stride*j=c

def apSet (p x : ℕ) : Finset ℕ := (Icc 1 x).filter fun b => Nat.ModEq 30 b p

def apPrimes (p u : ℕ) : Finset ℕ := (apSet p p \ apSet p u).filter Nat.Prime

theorem gm30 {p x : ℕ} (grh : DirichletLNonvanishingRightOfHalf) (cop : p.Coprime 30)
    (hx : 100 ≤ x) (logx : log (x:ℝ) ≤ 52) (sqx : sqrt (x:ℝ) ≤ 138000000000) :
    |(∑ n ∈ apSet p x, vonMangoldt n) - (x:ℝ)/8| ≤ 138000000000*185 := by
  have xr : (100:ℝ) ≤ x := by exact_mod_cast hx
  have h := Conjectures.Goldbach.GmUnsmoothPsiAp grh (x:ℝ) 30 p xr (by decide) cop
  rw [Nat.floor_natCast,show Nat.totient 30=8 by decide] at h
  have l0 : 0 ≤ log (x:ℝ) := log_nonneg (by linarith)
  have qlog : log (30:ℝ) ≤ 3.5 := by
    have z := log_le_log (by norm_num : (0:ℝ)<30) (by norm_num : (30:ℝ)≤2^5)
    rw [log_pow] at z
    norm_num1 at z
    linarith only [z,log_two_lt_d9]
  have pi3 := pi_gt_three
  have denom (a : ℝ) (a0 : 0 ≤ a) (m : ℝ) (m0 : 0 < m) :
      a/(m*π) ≤ a/(m*3) :=
    div_le_div_of_nonneg_left a0 (by positivity) (by nlinarith)
  have qx : log (30:ℝ)*log (x:ℝ) ≤ 3.5*52 := mul_le_mul qlog logx l0 (by norm_num)
  have sq := pow_le_pow_left₀ l0 logx 2
  apply h.trans
  apply mul_le_mul sqx _ _ (by norm_num)
  · linarith only [denom ((log (x:ℝ))^2) (sq_nonneg _) 8 (by norm_num),
      denom (log (30:ℝ)*log (x:ℝ)) (mul_nonneg (log_nonneg (by norm_num)) l0) 2 (by norm_num),
      qx,sq,qlog,logx]
  · positivity

theorem ap_sum_upper {p u : ℕ} (hi : 10^8 ≤ p)
    (logp : log (p:ℝ) ≤ 52) (sq : sqrt (p:ℝ) ≤ 138000000000) :
    let S := apSet p p \ apSet p u
    (∑ n ∈ S, vonMangoldt n) ≤ ((S.filter Nat.Prime).card : ℝ)*52 + 2*138000000000 := by
  classical
  let S := apSet p p \ apSet p u
  have sub : S ⊆ Ioc 0 p := by
    intro n hn
    obtain ⟨h,_⟩ := mem_sdiff.mp hn
    obtain ⟨hb,_⟩ := mem_filter.mp h
    obtain ⟨lo,hh⟩ := mem_Icc.mp hb
    exact mem_Ioc.mpr ⟨by omega,hh⟩
  have ppowers : ∑ n ∈ S.filter (fun n => ¬n.Prime), vonMangoldt n ≤
      2*138000000000 := by
    have inc : S.filter (fun n => ¬n.Prime) ⊆ (Ioc 0 p).filter (fun n => ¬n.Prime) :=
      filter_subset_filter _ sub
    have budget := ShortAnchor.proper_power_mass (x:=(p:ℝ)) (by exact_mod_cast hi)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at budget
    exact (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => vonMangoldt_nonneg)).trans (by linarith)
  have primes : ∑ n ∈ S.filter Nat.Prime, vonMangoldt n ≤ ((S.filter Nat.Prime).card:ℝ)*52 := by
    calc
      _ ≤ ∑ _n ∈ S.filter Nat.Prime, (52:ℝ) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨npos,np⟩ := mem_Ioc.mp (sub (mem_filter.mp hn).1)
        exact vonMangoldt_le_log.trans ((log_le_log (by exact_mod_cast npos) (by exact_mod_cast np)).trans logp)
      _ = _ := by simp
  have split := sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt
  dsimp only
  change (∑ n ∈ S, vonMangoldt n) ≤ _
  linarith only [split,ppowers,primes]

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Polynomial

abbrev Subcells (K J V : ℕ) := Fin K × Fin J × Fin V

noncomputable def polyCount {K J W V : ℕ} (P : Fin K → ℕ[X]) (A : Fin J → ℕ[X])
    (h : ℕ) (r : Fin W) (t : Subcells K J V) : ℤ :=
  ((P t.1 * A t.2.1).coeff (h+(W*t.2.2.val+r.val)) : ℕ)

private theorem positive_split {p a : ℕ[X]} {k h : ℕ} (pos : 0 < (p*a).coeff k)
    (deg : p.natDegree ≤ h) : ∃ s ≤ h, s ≤ k ∧ 0 < p.coeff s ∧ 0 < a.coeff (k-s) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at pos
  obtain ⟨s,mem,ne⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos)
  have product : p.coeff s * a.coeff (k-s) ≠ 0 := ne
  have hp : p.coeff s ≠ 0 := left_ne_zero_of_mul product
  have ha : a.coeff (k-s) ≠ 0 := right_ne_zero_of_mul product
  exact ⟨s,(le_natDegree_of_mem_supp s (mem_support_iff.mpr hp)).trans deg,
    mem_range_succ_iff.mp mem,Nat.pos_of_ne_zero hp,Nat.pos_of_ne_zero ha⟩

theorem missing_step_le_poly_zeros {K J W V h cap : ℕ} (jw : 0<J) (ww : 0<W) (vw : 0<V)
    (P : Fin K → ℕ[X]) (A : Fin J → ℕ[X]) (deg : ∀ i, (P i).natDegree ≤ h)
    (upper : ∀ i x, x ≤ h → 0 < (P i).coeff x →
      let c := 30*((i.val+1)*(J*(W*V))+(h-x))+1
      c.Prime ∧ c<cap)
    (lower : ∀ j y, 0 < (A j).coeff y → (30*(j.val*(W*V)+y)+1).Prime) :
    (stepHoles cap 30 (K*(J*(W*V)))).card ≤ zeroCount (polyCount (W:=W) (V:=V) P A h) := by
  classical
  let L := W*V
  let B := J*L
  have lp : 0<L := Nat.mul_pos ww vw
  have bp : 0<B := Nat.mul_pos jw lp
  let cells := univ.filter fun z : Fin W × Subcells K J V => polyCount P A h z.1 z.2=0
  let diff := fun z : Fin W × Subcells K J V =>
    (z.2.1.val+1)*B-(z.2.2.1.val*L+(W*z.2.2.2.val+z.1.val))
  have subset : stepHoles cap 30 (K*B) ⊆ cells.image diff := by
    intro n hn
    simp only [stepHoles,mem_filter,mem_Icc] at hn
    obtain ⟨⟨one,top⟩,none⟩ := hn
    let i : Fin K := ⟨(n-1)/B,(Nat.div_lt_iff_lt_mul bp).mpr (by omega)⟩
    let u := B-1-(n-1) % B
    have rem := Nat.mod_lt (n-1) bp
    have ur : u < B := by dsimp [u]; omega
    let j : Fin J := ⟨u/L,(Nat.div_lt_iff_lt_mul lp).mpr ur⟩
    let v : Fin V := ⟨u % L/W,(Nat.div_lt_iff_lt_mul ww).mpr (by
      simpa [L,Nat.mul_comm] using Nat.mod_lt u lp)⟩
    let r : Fin W := ⟨(u % L) % W,Nat.mod_lt _ ww⟩
    have lowDigit : W*v.val+r.val=u % L := by dsimp [v,r]; rw [Nat.add_comm,Nat.mod_add_div]
    have tileDigit : j.val*L+(W*v.val+r.val)=u := by
      rw [lowDigit]; dsimp [j]; rw [Nat.add_comm,Nat.mul_comm,Nat.mod_add_div]
    have block : (i.val+1)*B=u+n := by
      have split := Nat.mod_add_div (n-1) B
      dsimp [i,u]; rw [Nat.add_mul,one_mul,Nat.mul_comm ((n-1)/B) B]; omega
    refine mem_image.mpr ⟨(r,(i,j,v)), mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change (((P i*A j).coeff (h+(W*v.val+r.val)) : ℕ) : ℤ) = 0
      suffices zero : (P i*A j).coeff (h+(W*v.val+r.val))=0 by exact_mod_cast zero
      by_contra nz
      obtain ⟨x,xh,xk,px,ax⟩ := positive_split (Nat.pos_of_ne_zero nz) (deg i)
      obtain ⟨pc,bound⟩ := upper i x xh px
      have pa := lower j _ ax
      change (30*((i.val+1)*B+(h-x))+1).Prime at pc
      change 30*((i.val+1)*B+(h-x))+1 < cap at bound
      change (30*(j.val*L+(h+(W*v.val+r.val)-x))+1).Prime at pa
      have eq : 30*(j.val*L+(h+(W*v.val+r.val)-x))+1+30*n =
          30*((i.val+1)*B+(h-x))+1 := by omega
      have oddPrime {k : ℕ} (pr : (30*k+1).Prime) (lt : 30*k+1<cap) :
          30*k+1 ∈ support (cap-1) := by
        have two := pr.two_le
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr,⟨15*k,by omega⟩⟩
      exact none ⟨_,oddPrime pa (by omega),_,oddPrime pc bound,eq⟩
    · change (i.val+1)*B-(j.val*L+(W*v.val+r.val))=n
      rw [tileDigit,block]; omega
  calc
    _ ≤ (cells.image diff).card := card_le_card subset
    _ ≤ cells.card := card_image_le
    _ = _ := by
      change (univ.filter fun z : Fin W × Subcells K J V => _).card = ∑ r, _
      simp only [card_filter,Fintype.sum_prod_type]

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Polynomial

private theorem rotate_sums {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℤ) :
    (∑ i,∑ j,∑ k,f i j k) = ∑ k,∑ i,∑ j,f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j,f i j k := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

theorem bucket_slice {w v h r : ℕ} (ww : 0<w) (hr : r<w) (f : ℕ → ℕ)
    (early : ∀ k<h, f k=0) :
    ∑ j ∈ range v, f (h+(w*j+r)) = bucket (h+w*v) w ((h+r) % w) f := by
  classical
  let S := (range (h+w*v)).filter fun k => k % w=(h+r) % w
  let T := S.filter (fun k => h≤k)
  have cut : (∑ k ∈ T,f k) = ∑ k ∈ S, f k := by
    rw [show T=S.filter (fun k => h≤k) from rfl,sum_filter]
    apply sum_congr rfl; intro k hk
    split_ifs with le
    · rfl
    · exact (early _ (lt_of_not_ge le)).symm
  change _ = ∑ k ∈ S, f k
  rw [← cut]
  apply sum_bij (fun j _ => h+(w*j+r))
  · intro j hj
    have lev := Nat.mul_le_mul_left w (Nat.succ_le_of_lt (mem_range.mp hj))
    rw [Nat.mul_succ] at lev
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rw [show h+(w*j+r)=(h+r)+w*j by omega,Nat.add_mul_mod_self_left]
  · intro i hi j hj eq
    have prod : w*i=w*j := by omega
    exact Nat.eq_of_mul_eq_mul_left ww prod
  · intro k hk
    obtain ⟨sk,dh⟩ := mem_filter.mp hk
    obtain ⟨bk,m⟩ := mem_filter.mp sk
    have kr := mem_range.mp bk
    have eq : h+(k-h)=k := by omega
    have congrue : Nat.ModEq w (h+(k-h)) (h+r) := by rw [eq]; exact m
    have residue := Nat.ModEq.add_left_cancel' h congrue
    change (k-h) % w=r % w at residue
    rw [Nat.mod_eq_of_lt hr] at residue
    have split := Nat.mod_add_div (k-h) w
    refine ⟨(k-h)/w,mem_range.mpr ((Nat.div_lt_iff_lt_mul ww).mpr ?_),?_⟩
    · rw [Nat.mul_comm v w]; omega
    · omega
  · intro j hj; rfl

noncomputable def totalPoly {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ[X]) (a : J → ℕ[X]) : ℕ[X] := (∑ i,p i)*(∑ j,a j)

theorem total_coeff {I J : Type*} [Fintype I] [Fintype J] (p : I → ℕ[X]) (a : J → ℕ[X]) (k : ℕ) :
    (totalPoly p a).coeff k=∑ i,∑ j,(p i*a j).coeff k := by
  unfold totalPoly
  rw [sum_mul,finsetSum_coeff]
  apply sum_congr rfl; intro i _
  rw [mul_sum,finsetSum_coeff]

theorem grid_mass {K J W V : ℕ} (p : Fin K → ℕ[X]) (a : Fin J → ℕ[X]) (h : ℕ) (r : Fin W)
    (early : ∀ k<h, (totalPoly p a).coeff k=0) :
    mass (polyCount (V:=V) p a h) r =
      (bucket (h+W*V) W ((h+r) % W) (totalPoly p a).coeff : ℤ) := by
  have wpos : 0<W := Nat.zero_lt_of_lt r.isLt
  rw [← bucket_slice wpos r.isLt _ early,← Fin.sum_univ_eq_sum_range]
  simp only [mass,Fintype.sum_prod_type,polyCount, Nat.cast_sum, total_coeff]
  exact rotate_sums _

private theorem sample_le (w v h : ℕ) (f : ℕ → ℕ) :
    (∑ r : Fin w, ∑ j : Fin v, f (h+(w*j+r))) ≤ ∑ k ∈ range (h+w*v), f k := by
  rw [residue_places w v (fun u => f (h+u)),sum_range_add]
  omega

theorem grid_energy {K J W V h : ℕ} (pos : 0 < W*V)
    (p : Fin K → ℕ[X]) (a : Fin J → ℕ[X]) (hp : ∀ i, (p i).natDegree≤h)
    (ha : ∀ j, (a j).natDegree≤W*V-1) :
    (∑ r,∑ j,(polyCount (W:=W) (V:=V) p a h r j)^2) ≤
      (((normPoly p h * normPoly a (W*V-1)).coeff (h+(W*V-1)) : ℕ) : ℤ) := by
  rw [rectangular_energy p a hp ha]
  simp only [Fintype.sum_prod_type, polyCount, ← Nat.cast_pow,← Nat.cast_sum, Nat.cast_le]
  rw [sum_comm]
  apply sum_le_sum; intro i _
  rw [sum_comm]
  apply sum_le_sum; intro j _
  rw [show h+(W*V-1)+1=h+W*V by omega]
  exact sample_le W V h (fun k => ((p i*a j).coeff k)^2)

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Polynomial

theorem norm_coeff_bound {I : Type*} [Fintype I] (p : I → ℕ[X]) (n k : ℕ)
    (binary : ∀ i j,(p i).coeff j≤1) :
    (normPoly p n).coeff k ≤ ∑ i,(p i).eval 1 := by
  rw [normPoly,finsetSum_coeff]
  apply sum_le_sum
  intro i _
  have use := coeff_mul_le_mass (p i) (reflect n (p i)) (m:=1)
    (fun j => by rw [coeff_reflect]; exact binary i _) k
  simpa only [mul_one] using use

theorem norm_degree {I : Type*} [Fintype I] (p : I → ℕ[X]) {n : ℕ}
    (degrees : ∀ i,(p i).natDegree ≤ n) : (normPoly p n).natDegree ≤ n+n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k high
  rw [normPoly,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  have mirror := natDegree_reflect_le (N:=n) (p:=p i)
  rw [max_eq_left (degrees i)] at mirror
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le ..).trans_lt
    ((Nat.add_le_add (degrees i) mirror).trans_lt high))

theorem total_degree {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ[X]) (a : J → ℕ[X]) {h l : ℕ} (dp : ∀i,(p i).natDegree≤h)
    (da : ∀j,(a j).natDegree≤l) : (totalPoly p a).natDegree ≤ h+l := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k large
  rw [total_coeff]
  apply sum_eq_zero; intro i _
  apply sum_eq_zero; intro j _
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le ..).trans_lt
    ((Nat.add_le_add (dp i) (da j)).trans_lt large))

theorem aggregate_early {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ[X]) (a : J → ℕ[X]) {h : ℕ} (clear : ∀ j k, k<h → (a j).coeff k=0) :
    ∀ k<h, (totalPoly p a).coeff k=0 := by
  intro k small
  rw [total_coeff]
  apply sum_eq_zero; intro i _
  apply sum_eq_zero; intro j _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_eq_zero; intro s _
  rw [clear j _ (lt_of_le_of_lt (Nat.sub_le ..) small),mul_zero]

theorem aggregate_bucket {b w n : ℕ} (hb : 1<b) (hw : 0<w) (p : ℕ[X])
    (degree : p.natDegree < n) (small : p.eval 1 < b-1) {r : ℕ} (hr : r<w) :
    digit b (p.eval b % (b^w-1)) r = bucket n w r p.coeff := by
  have mass := p.eval_eq_sum_range' degree 1
  simp only [one_pow,mul_one] at mass
  have eval := p.eval_eq_sum_range' degree b
  rw [← radix_eq_sum] at eval
  rw [digit,eval]
  exact bucket_digit hb hw hr _ (mass ▸ small)

theorem aggregate_norm_eval {I : Type*} [Fintype I] (p : I → ℕ[X]) (n b : ℕ) :
    (normPoly p n).eval b = ∑ i, (p i).eval b * (reflect n (p i)).eval b := by
  simp [normPoly,eval_finsetSum]

theorem aggregate_crop_eval {I : Type*} [Fintype I] (p : I → ℕ[X]) (n s len : ℕ) {b : ℕ} (hb : 0<b)
    (binary : ∀ i j,(p i).coeff j ≤ 1) (small : ∀ i,(p i).eval 1 < b) :
    (crop (normPoly p n) s len).eval b =
      ∑ i,sliceNumber b s len ((p i).eval b * (reflect n (p i)).eval b) := by
  rw [normPoly,crop_sum,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [crop_eval hb,eval_mul]
  intro j
  have bound := coeff_mul_le_mass (p i) (reflect n (p i)) (m:=1)
    (fun k => by rw [coeff_reflect];exact binary i _) j
  rw [mul_one] at bound
  exact bound.trans_lt (small i)

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

open Finset Polynomial

private theorem radix_power (k : ℕ) : radix64^k=1 <<< (64*k) := by
  simp only [radix64,Nat.one_shiftLeft,pow_mul]

theorem bucket_from_reports {I J : Type*} [Fintype I] [Fintype J] (p : I → ℕ[X]) (a : J → ℕ[X])
    {u l n r : ℕ} (degree : (totalPoly p a).natDegree < n) (hr : r<1001)
    (small : (totalPoly p a).eval 1 < radix64-1)
    (up : residueField u = (∑ i,(p i).eval radix64) % residueMod)
    (lo : residueField l = (∑ j,(a j).eval radix64) % residueMod) :
    bucket n 1001 r (totalPoly p a).coeff = digit radix64 (residueProduct u l) r := by
  have dep := aggregate_bucket (b:=radix64) (by decide) (by decide : 0<1001) (totalPoly p a) degree small hr
  rw [←dep]
  congr 1
  change (totalPoly p a).eval radix64 % (radix64^1001-1)=_
  rw [show radix64^1001-1=residueMod from congrArg (fun n : ℕ => n-1) (radix_power 1001), totalPoly,eval_mul,eval_finsetSum,eval_finsetSum,
    Nat.mul_mod,residueProduct,up,lo]

private theorem crop_small (q : ℕ[X]) {s n b : ℕ} (bound : ∀ j,q.coeff j≤b) (i : ℕ) :
    (crop q s n).coeff i ≤ b := by rw [crop_coeff]; split <;> simp [*]

set_option maxRecDepth 16384 in

theorem energy_from_reports {I J : Type*} [Fintype I] [Fintype J] (p : I → ℕ[X]) (a : J → ℕ[X])
    {u l : ℕ} (dp : ∀ i,(p i).natDegree≤2047)
    (binaryP : ∀ i k,(p i).coeff k≤1) (binaryA : ∀ j k,(a j).coeff k≤1)
    (upMass : (∑ i,(p i).eval 1) ≤ 10424366) (loMass : (∑ j,(a j).eval 1) ≤ 87559847)
    (upNorm : normField u = (normPoly p 2047).eval radix64)
    (loNorm : normField l = (crop (normPoly a 1025023) 1022976 4095).eval radix64) :
    (normPoly p 2047 * normPoly a 1025023).coeff 1027070 = centerEnergy u l := by
  let U := normPoly p 2047
  let L := crop (normPoly a 1025023) 1022976 4095
  have deg : U.natDegree≤4094 := norm_degree p dp
  have upper (i : ℕ) : U.coeff i≤10424366 := (norm_coeff_bound p 2047 i binaryP).trans upMass
  have lower (i : ℕ) : L.coeff i≤87559847 :=
    crop_small (normPoly a 1025023) (s:=1022976) (n:=4095) (b:=87559847)
      (fun j => (norm_coeff_bound a 1025023 j binaryA).trans loMass) i
  have all : U.eval 1 ≤ 4095*10424366 := by
    rw [mass_coeffs U deg]
    have sum := sum_le_sum (s:=range 4095) (fun i _ => upper i)
    simpa using sum
  have narrow (i : ℕ) : (U*L).coeff i < radix64 :=
    (coeff_mul_le_mass U L lower i).trans_lt
      ((Nat.mul_le_mul_right _ all).trans_lt (by decide))
  have kernel := poly_slot (U*L) (b:=radix64) (by decide) narrow 4094
  rw [eval_mul,←upNorm,←loNorm] at kernel
  have band := crop_product_coefficient (p:=U) (q:=normPoly a 1025023) 1022976 4094 deg
  change (normPoly p 2047 * normPoly a 1025023).coeff 1027070 = (U*L).coeff 4094 at band
  rw [band,←kernel,centerEnergy,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Real ArithmeticFunction
open scoped Classical

theorem inject_step30 {p u N cap : ℕ} (id : u+30*N=p) (start : 100 ≤ u)
    (cap_ok : cap ≤ p) (bad : ¬ witnessed (support p) p) :
    (((apSet p p \ apSet p u).filter Nat.Prime).erase p).card ≤
      (stepHoles cap 30 N).card := by
  classical
  let S := apSet p p \ apSet p u
  let P := S.filter Nat.Prime
  apply card_le_card_of_injOn (s:=P.erase p) (t:=stepHoles cap 30 N)
    (fun b => (p-b)/30) (by
      intro b hb
      obtain ⟨ne,has⟩ := mem_erase.mp hb
      obtain ⟨hs,pb⟩ := mem_filter.mp has
      obtain ⟨high,low⟩ := mem_sdiff.mp hs
      obtain ⟨br,modEq⟩ := mem_filter.mp high
      obtain ⟨bl,bp⟩ := mem_Icc.mp br
      have bu : u < b := by
        by_contra! le
        exact low (mem_filter.mpr ⟨mem_Icc.mpr ⟨bl,le⟩,modEq⟩)
      have div := (Nat.modEq_iff_dvd' bp).mp modEq
      have diff := Nat.div_mul_cancel div
      change (p-b)/30 ∈ stepHoles cap 30 N
      simp only [stepHoles,mem_filter,mem_Icc]
      refine ⟨⟨by omega,by omega⟩,?_⟩
      rintro ⟨a,ha,c,hc,rel⟩
      have sub : support (cap-1) ⊆ support p := support_mono (by omega)
      have inb : b ∈ support p := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,bp⟩,pb,pb.odd_of_ne_two (by omega)⟩
      have al := (mem_Icc.mp (mem_filter.mp ha).1).2
      have cl := (mem_Icc.mp (mem_filter.mp hc).1).2
      exact bad ⟨a,sub ha,b,inb,c,sub hc,by omega,by omega,by omega,by omega⟩)
    (by
      intro b hb c hc eq
      have facts {n : ℕ} (hn : n ∈ P.erase p) : n ≤ p ∧ 30 ∣ p-n := by
        have high := (mem_sdiff.mp (mem_filter.mp (mem_erase.mp hn).2).1).1
        obtain ⟨hr,hm⟩ := mem_filter.mp high
        have le := (mem_Icc.mp hr).2
        exact ⟨le,(Nat.modEq_iff_dvd' le).mp hm⟩
      obtain ⟨bp,bmod⟩ := facts hb
      obtain ⟨cp,cmod⟩ := facts hc
      have := Nat.div_mul_cancel bmod
      have := Nat.div_mul_cancel cmod
      change (p-b)/30=(p-c)/30 at eq
      omega)

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Real ArithmeticFunction
open scoped Classical

private theorem count_arithmetic {n : ℕ} {x y s t z : ℝ}
    (low : -(138000000000*185) ≤ s-x/8)
    (high : t-y/8 ≤ 138000000000*185) (additive : z+t=s)
    (upper : z ≤ (n:ℝ)*52+2*138000000000)
    (difference : y+1031822943191040=x) : 1100000000001 < n := by
  have strict : (1100000000001:ℝ) < n := by linarith only [low,high,additive,upper,difference]
  exact_mod_cast strict

theorem many_step30 (grh : DirichletLNonvanishingRightOfHalf) {p u : ℕ}
    (large : 10^15 < p) (top : p ≤ 18888854245460153466880) (prime : p.Prime)
    (id : u+1031822943191040=p) (start : 100 ≤ u) :
    1100000000001 < (apPrimes p u).card := by
  classical
  have up : u < p := by omega
  have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
  have lp : log (p:ℝ) ≤ 52 := by
    have c : (p:ℝ) ≤ (2:ℝ)^74 := by exact_mod_cast (by omega : p ≤ 2^74)
    have z := log_le_log pp c
    rw [log_pow] at z; norm_num1 at z
    linarith only [z,log_two_lt_d9]
  have sp : sqrt (p:ℝ) ≤ 138000000000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 138000000000^2)⟩
  have cop := prime.coprime_iff_not_dvd.mpr (fun hd : p ∣ 30 => by
    have := Nat.le_of_dvd (by decide : 0<30) hd; omega)
  have upper := (abs_le.mp (gm30 grh cop start
    ((log_le_log (by exact_mod_cast (by omega : 0<u)) (by exact_mod_cast up.le)).trans lp)
    ((sqrt_le_sqrt (by exact_mod_cast up.le)).trans sp))).2
  have lower := (abs_le.mp (gm30 grh cop (by omega : 100 ≤ p) lp sp)).1
  let S := apSet p p \ apSet p u
  have inc : apSet p u ⊆ apSet p p := filter_subset_filter _ (Icc_subset_Icc le_rfl up.le)
  have subSum := sum_sdiff inc (f:=fun n => vonMangoldt n)
  have topSum := ap_sum_upper (p:=p) (u:=u) (by omega) lp sp
  have idr : (u:ℝ)+1031822943191040=p := by exact_mod_cast id
  exact count_arithmetic lower upper subSum topSum idr

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment.ShortTable

open Finset

theorem no_missing : (missingDiff 100000000 20000000).card ≤ 0 := by
  classical
  suffices h : missingDiff 100000000 20000000 = ∅ by simp [h]
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  simp only [missingDiff, mem_filter, mem_Icc] at hd
  obtain ⟨⟨pos,high⟩,even,missing⟩ := hd
  have good {x : ℕ} (prime : x.Prime) (three : 3 ≤ x) (upper : x < 100000000) :
      x ∈ support (100000000-1) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨three,by omega⟩,prime,prime.odd_of_ne_two (by omega)⟩
  by_cases old : d ≤ 20000
  · obtain ⟨a,c,pa,pc,a3,cmax,eq⟩ := Certificate.verified_differences pos even old
    exact missing ⟨a,good pa a3 (by omega),c,good pc (by omega) (by omega),eq.symm⟩
  obtain ⟨t,ht⟩ := even
  obtain ⟨a,pa,a3,bound,pc⟩ := complete (t-1) (by omega) (by omega)
  have dval : 2*(t-1+1)=d := by omega
  rw [dval] at pc
  exact missing ⟨a,good pa a3 (by omega),a+d,good pc (by omega) (by omega),rfl⟩

theorem rank_through_100_billion (grh : DirichletLNonvanishingRightOfHalf)
    {m : ℕ} (small : 5 ≤ m) (upper : m ≤ 10^11) : rankGoal m := by
  by_contra bad
  obtain ⟨p,pm,lo,pp,miss,_⟩ := obstruction_below_failure small bad
  exact miss (first_100_billion grh no_missing (by omega) (pm.trans upper) pp)

end PrimeRelations.SignedBridge.Moment.ShortTable
end

section
namespace PrimeRelations.SignedBridge.Moment.Middle

open Finset

theorem no_missing : (missingDiff (10^11) 5033164800).card ≤ 0 := by
  classical
  suffices zero : missingDiff (10^11) 5033164800 = ∅ by rw [zero,card_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  simp only [missingDiff,mem_filter,mem_Icc] at hd
  obtain ⟨⟨pos,high⟩,⟨j,eq⟩,missing⟩ := hd
  obtain ⟨a,c,pa,pc,a3,cp,relation⟩ := complete j (by omega) (by omega)
  have good {x : ℕ} (pr : x.Prime) (three : 3 ≤ x) (upper : x < 100000000000) :
      x ∈ support ((10:ℕ)^11-1) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨three,by omega⟩,pr,pr.odd_of_ne_two (by omega)⟩
  exact missing ⟨a,good pa a3 (by omega),c,good pc (by omega) cp,by omega⟩

theorem through_two_quadrillion (grh : DirichletLNonvanishingRightOfHalf) {p : ℕ}
    (h7 : 7 ≤ p) (endp : p ≤ 2000000000000000) (prime : p.Prime) : witnessed (support p) p := by
  by_cases low : p ≤ 10^11
  · exact first_100_billion grh ShortTable.no_missing h7 low prime
  exact middle_from_no_holes grh no_missing (by omega) endp prime

theorem rank_through_two_quadrillion (grh : DirichletLNonvanishingRightOfHalf) {m : ℕ}
    (lo : 5 ≤ m) (hi : m ≤ 2000000000000000) : rankGoal m := by
  by_contra bad
  obtain ⟨p,pm,above,prime,miss,_⟩ := obstruction_below_failure lo bad
  exact miss (through_two_quadrillion grh (by omega) (pm.trans hi) prime)

end PrimeRelations.SignedBridge.Moment.Middle
end

section
namespace PrimeRelations.SignedBridge.Moment

open Finset Real ArithmeticFunction
open scoped Classical

private theorem witness_if_many {p u N cap T : ℕ} (id : u+30*N=p) (us : 100 ≤ u)
    (cap_ok : cap ≤ p) (many : T+1 < (apPrimes p u).card) (table : (stepHoles cap 30 N).card ≤ T) :
    witnessed (support p) p := by
  classical
  by_contra bad
  have bound : ((apPrimes p u).erase p).card ≤ T := (inject_step30 id us cap_ok bad).trans table
  clear table
  by_cases mem : p ∈ apPrimes p u
  · rw [card_erase_of_mem mem] at bound; omega
  · rw [erase_eq_of_notMem mem] at bound; omega

theorem witness_from_step30 (grh : DirichletLNonvanishingRightOfHalf) {p : ℕ}
    (large : 2000000000000000 < p) (top : p ≤ 18888854245460153466880) (prime : p.Prime)
    (table : (stepHoles 2000000000000000 30 34394098106368).card ≤ 1100000000000) :
    witnessed (support p) p := by
  classical
  have enough := (by decide : 1031822943191040 ≤ 2000000000000000).trans large.le
  obtain ⟨u,pu⟩ := Nat.exists_eq_add_of_le enough
  have id : u+1031822943191040=p := by omega
  have start : 100 ≤ u := by clear table; omega
  exact witness_if_many (N:=34394098106368) id start large.le
    (many_step30 grh ((by decide : 10^15 < 2000000000000000).trans large) top prime id start) table

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

theorem rank_from_one_progression (grh : DirichletLNonvanishingRightOfHalf)
    (holes : (stepHoles 2000000000000000 30 34394098106368).card ≤ 1100000000000) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  apply Shortcut.rank_from_finite grh
  intro p h7 hi prime
  by_cases small : p ≤ 2000000000000000
  · exact Middle.through_two_quadrillion grh h7 small prime
  exact witness_from_step30 grh (lt_of_not_ge small) hi prime holes

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Shortcut

open Finset Real Moment
open ArithmeticFunction (vonMangoldt)
open scoped Classical

theorem log30_bound : log 30 ≤ 3.5 := by
  have h := log_le_log (by norm_num : (0:ℝ)<30) (by norm_num : (30:ℝ)≤2^5)
  rw [log_pow] at h
  norm_num1 at h
  linarith [log_two_lt_d9]

theorem log_bound {n k : ℕ} (hn : 0 < n) (top : n ≤ 2^k) :
    log (n:ℝ) ≤ k * 0.694 := by
  have h := log_le_log (by exact_mod_cast hn) (show (n:ℝ) ≤ (2:ℝ)^k by exact_mod_cast top)
  rw [log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))

private theorem bounded_gm (grh : DirichletLNonvanishingRightOfHalf)
    {a x : ℕ} {R : ℝ} (cop : a.Coprime 30) (hx : 100 ≤ x) (lx : log (x:ℝ) ≤ 51.4)
    (sx : sqrt (x:ℝ) ≤ R) :
    |(∑ n ∈ apSet a x, vonMangoldt n) - (x:ℝ)/8| ≤ R*175 := by
  have h := Conjectures.Goldbach.GmUnsmoothPsiAp grh (x:ℝ) 30 a (by exact_mod_cast hx) (by decide) cop
  rw [Nat.floor_natCast,show Nat.totient 30=8 by decide] at h
  have l0 : 0 ≤ log (x:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have denom (y m : ℝ) (hy : 0 ≤ y) (hm : 0 < m) : y/(m*π) ≤ y/(m*3.14) :=
    div_le_div_of_nonneg_left hy (by positivity) (by nlinarith [pi_gt_d2])
  have cross := mul_le_mul log30_bound lx l0 (by norm_num : (0:ℝ) ≤ 3.5)
  have sq := pow_le_pow_left₀ l0 lx 2
  have first := (denom ((log (x:ℝ))^2) 8 (sq_nonneg _) (by norm_num)).trans
    (div_le_div_of_nonneg_right sq (by norm_num))
  have second := (denom (log 30*log (x:ℝ)) 2 (mul_nonneg (log_nonneg (by norm_num)) l0)
    (by norm_num)).trans (div_le_div_of_nonneg_right cross (by norm_num))
  norm_num1 at h
  apply h.trans (mul_le_mul sx ?_ (by positivity) ((sqrt_nonneg _).trans sx))
  linarith only [first,second,log30_bound,lx]

theorem gm_window_count (grh : DirichletLNonvanishingRightOfHalf)
    {p u t : ℕ} {R : ℝ} (cop : p.Coprime 30) (start : 100 ≤ u) (up : u ≤ p)
    (large : 10^8 ≤ p) (top : p ≤ 18888854245460153466880)
    (sp : sqrt (p:ℝ) ≤ R) (rmax : R ≤ 138000000000)
    (margin : (t:ℝ)*52+2*138000000000+2*(R*175) < ((p:ℝ)-u)/8) :
    t < (apPrimes p u).card := by
  have lp : log (p:ℝ) ≤ 51.4 :=
    (log_bound (k:=74) (by omega) (by omega)).trans (by norm_num)
  have su := (abs_le.mp (bounded_gm grh cop start
    ((log_le_log (by exact_mod_cast (by omega : 0<u)) (by exact_mod_cast up)).trans lp)
    ((sqrt_le_sqrt (by exact_mod_cast up)).trans sp))).2
  have sl := (abs_le.mp (bounded_gm grh cop (by omega : 100 ≤ p) lp sp)).1
  have inc : apSet p u ⊆ apSet p p := filter_subset_filter _ (Icc_subset_Icc le_rfl up)
  have add := sum_sdiff inc (f:=fun n => vonMangoldt n)
  have mass := ap_sum_upper (p:=p) (u:=u) large (by linarith) (sp.trans rmax)
  change t < ((apSet p p \ apSet p u).filter Nat.Prime).card
  exact_mod_cast (show (t:ℝ) < (((apSet p p \ apSet p u).filter Nat.Prime).card : ℝ) by
    dsimp only at mass
    linarith only [su,sl,add,mass,margin])

theorem rank_from_progression_prefix (grh : DirichletLNonvanishingRightOfHalf)
    (table : (stepHoles 2000000000000000 30 23645942448128).card ≤ 770000000000) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  classical
  apply rank_from_finite grh
  intro p seven top prime
  by_cases small : p ≤ 2000000000000000
  · exact Middle.through_two_quadrillion grh seven small prime
  let u := p-709378273443840
  have id : u+709378273443840=p := by dsimp [u]; omega
  have delta : (u:ℝ)+709378273443840=p := by exact_mod_cast id
  have cop := prime.coprime_iff_not_dvd.mpr (fun hd : p ∣ 30 => by
    have := Nat.le_of_dvd (by decide : 0<30) hd
    omega)
  have many := gm_window_count (p:=p) (u:=u) (t:=770000000001) (R:=137500000000)
    grh cop (by omega) (by omega) (by omega) top
    (sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 137500000000^2)⟩)
    (by norm_num) (by linarith only [delta])
  by_contra bad
  have cap := (inject_step30 (N:=23645942448128) (by omega : u+30*23645942448128=p)
    (by omega) (show 2000000000000000 ≤ p by omega) bad).trans table
  change ((apPrimes p u).erase p).card ≤ 770000000000 at cap
  by_cases hp : p ∈ apPrimes p u
  · rw [card_erase_of_mem hp] at cap
    omega
  · rw [erase_eq_of_notMem hp] at cap
    omega

end PrimeRelations.SignedBridge.Shortcut
end

section
namespace PrimeRelations.SignedBridge.Shortcut

open Finset Real Moment
open Conjectures.Goldbach.GmUnsmoothPsiApAux (psiAP qmaxNat part2_norm_error_bound)
open ArithmeticFunction (vonMangoldt)
open scoped Classical

theorem gm30_at_terminal_scale (grh : DirichletLNonvanishingRightOfHalf) {x : ℝ} {a : ℕ}
    (cop : a.Coprime 30) (large : 10^14 ≤ x) (lx : log x ≤ 51.4) :
    |psiAP x 30 a - x/8| ≤ sqrt x * 120.6 := by
  let s := sqrt x
  let δ := 8/s
  let t := log (2/δ)
  have smin : (10000000:ℝ) ≤ s := le_sqrt_of_sq_le (by linarith only [large])
  have sp : 0 < s := by linarith only [smin]
  have dpos : 0 < δ := div_pos (by norm_num) sp
  have dsmall : δ ≤ 0.000001 := (div_le_iff₀ sp).mpr (by linarith only [smin])
  have l0 : 0 ≤ log x := log_nonneg (by linarith only [large])
  have l15 : log 15 ≤ 2.72 := by
    have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<15/16)
    rw [log_div (by norm_num) (by norm_num),show (16:ℝ)=2^4 by norm_num, log_pow] at z
    linarith [log_two_lt_d9]
  have t_eq : t = log x / 2 - 2*log 2 := by
    have id : (2:ℝ)/δ=s/4 := by dsimp [δ]; field_simp; ring
    rw [show t = log (2/δ) from rfl,id,log_div sp.ne' (by norm_num),
      show (4:ℝ)=2^2 by norm_num,log_pow,show log s = log x/2 from log_sqrt (by linarith only [large])]
    norm_num
  have t0 : 0 ≤ t := log_nonneg ((one_le_div dpos).mpr (by linarith only [dsmall]))
  have tmax : t ≤ 24.32 := by linarith only [t_eq,lx,log_two_gt_d9]
  let P := (1/π)*(t^2/2 + log 15*t) - 0.416*t + 1.922*log 15 + 11.232
  have pmax : P ≤ 121.6 := by
    have term : t^2/2 + log 15*t ≤ (24.32/2+2.72)*t := by
      nlinarith only [mul_le_mul_of_nonneg_right tmax t0,mul_le_mul_of_nonneg_right l15 t0]
    have nonneg : 0 ≤ t^2/2 + log 15*t := by positivity
    have πinv : 1/π ≤ (1/3.14:ℝ) := one_div_le_one_div_of_le (by norm_num) pi_gt_d2.le
    have frac := (mul_le_mul_of_nonneg_right πinv nonneg).trans
      (mul_le_mul_of_nonneg_left term (by norm_num))
    dsimp only [P]
    linarith only [frac,tmax,l15]
  have expδ : exp δ ≤ 1.00001 := by
    have z := add_one_le_exp (-δ)
    rw [exp_neg] at z
    have zz := (le_div_iff₀ (exp_pos δ)).mp (show -δ+1 ≤ 1 / exp δ by simpa using z)
    nlinarith only [zz,mul_le_mul_of_nonneg_right dsmall (exp_pos δ).le]
  have expHalf := (exp_le_exp.mpr (by linarith only [dpos] : δ/2 ≤ δ)).trans expδ
  have d2 := pow_le_pow_left₀ dpos.le dsmall 2
  have fac : 1+δ^2/8 ≤ 1.00001 := by linarith only [d2]
  have prod := mul_le_mul_of_nonneg_left pmax (show 0 ≤ 1+δ^2/8 by positivity)
  have p1 : (1+δ^2/8)*P ≤ 121.61 := by linarith only [prod,fac]
  have p2 : exp (δ/2)*(1+δ^2/8)*P ≤ 121.62 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left p1 (exp_pos _).le).trans (by linarith only [expHalf])
  have logRatio : log 30/log 2 ≤ 6 := (div_le_iff₀ (log_pos (by norm_num))).mpr
    (by linarith only [log30_bound,log_two_gt_d9])
  have extra : ((3/2:ℝ)*(2.62*log 15+11.78)+0.012+5*(log x+2*δ)+
      (log 30/log 2)*(log x+2*δ))/s ≤ 0.001 := by
    apply (div_le_iff₀ sp).mpr
    have z := mul_le_mul_of_nonneg_right logRatio (show 0 ≤ log x+2*δ by positivity)
    linarith only [z,smin,lx,dsmall,l15]
  have tiny : (1/8:ℝ)*(log 30/log 2)*log x/s ≤ 0.001 := by
    apply (div_le_iff₀ sp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right logRatio l0,lx,smin]
  have l1 : log x + 2*δ ≤ 51.401 := by linarith only [lx,dsmall]
  have sq1 := pow_le_pow_left₀ (show 0 ≤ log x+2*δ by positivity) l1 2
  have sq0 := pow_le_pow_left₀ l0 lx 2
  have b0 : (1/8:ℝ)*(log x)^2/(8*π) ≤ 13.16 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [sq0,pi_gt_d2])
  have b1 : (1/8:ℝ)*exp δ*(log x+2*δ)^2/(8*π) ≤ 13.16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have z := mul_le_mul expδ sq1 (sq_nonneg _) (by norm_num)
    linarith only [z,pi_gt_d2]
  have gm := part2_norm_error_bound grh (d:=30) (by decide) cop
    (by linarith only [large] : 340000 ≤ x) (by linarith only [smin] : (30:ℝ) < sqrt x)
  simp only [show Nat.totient 30 = 8 by decide,show qmaxNat 30 = 15 by decide,
    Nat.cast_ofNat,show min (8:ℝ) 32=8 by norm_num] at gm
  let nuisance := ((3/2:ℝ)*(2.62*log 15+11.78)+0.012+5*(log x+2*δ)+
    (log 30/log 2)*(log x+2*δ))/s
  let lowerError := (8-1)/8*((1+δ^2/8)*P+nuisance) + (1/8)*(log x)^2/(8*π)
    + (1/8)*(log 30/log 2)*log x/s + 8/8
  let upperError := (8-1)/8*(exp (δ/2)*(1+δ^2/8)*P+nuisance)
    + (1/8)*exp δ*(log x+2*δ)^2/(8*π) + 8/8*(1+1.2*δ)
  change x/8 - s*lowerError ≤ _ ∧ _ ≤ x/8+s*upperError at gm
  have low : lowerError ≤ 120.6 := by
    dsimp only [lowerError,nuisance]
    linarith only [p1,extra,b0,tiny]
  have high : upperError ≤ 120.6 := by
    dsimp only [upperError,nuisance]
    linarith only [p2,extra,b1,dsmall]
  apply abs_le.mpr
  constructor
  · linarith only [gm.1,mul_le_mul_of_nonneg_left low sp.le]
  · linarith only [gm.2,mul_le_mul_of_nonneg_left high sp.le]

theorem rank_from_conductor_prefix (grh : DirichletLNonvanishingRightOfHalf)
    (table : (stepHoles 2000000000000000 30 15744368640000).card ≤ 492310000000) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  classical
  apply rank_from_finite grh
  intro p seven top prime
  by_cases small : p ≤ 2000000000000000
  · exact Middle.through_two_quadrillion grh seven small prime
  let u := p-472331059200000
  have id : u+472331059200000=p := by dsimp [u]; omega
  have cop := prime.coprime_iff_not_dvd.mpr (fun hd : p ∣ 30 => by
    have := Nat.le_of_dvd (by decide : 0<30) hd
    omega)
  have lp : log (p:ℝ) ≤ 51.4 :=
    (log_bound (k:=74) (by omega) (by omega)).trans (by norm_num)
  have sp : sqrt (p:ℝ) ≤ 137500000000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (by omega : p ≤ 137500000000^2)⟩
  have endpoint {z : ℕ} (lo : 10^14 ≤ z) (hi : z ≤ p) :
      |(∑ n ∈ apSet p z, vonMangoldt n)-(z:ℝ)/8| ≤ 137500000000*120.6 := by
    have zz := gm30_at_terminal_scale grh cop (by exact_mod_cast lo : (10:ℝ)^14 ≤ z)
      ((log_le_log (by exact_mod_cast (by omega : 0<z)) (by exact_mod_cast hi)).trans lp)
    unfold psiAP at zz
    rw [Nat.floor_natCast] at zz
    exact zz.trans (mul_le_mul_of_nonneg_right
      ((sqrt_le_sqrt (by exact_mod_cast hi)).trans sp) (by norm_num))
  have ep := (abs_le.mp (endpoint (z:=p) (by omega) le_rfl)).1
  have eu := (abs_le.mp (endpoint (z:=u) (by omega) (by omega))).2
  have inc : apSet p u ⊆ apSet p p := filter_subset_filter _ (Icc_subset_Icc le_rfl (by omega))
  have add := sum_sdiff inc (f:=fun n => vonMangoldt n)
  have mass := ap_sum_upper (p:=p) (u:=u) (by omega) (by linarith only [lp]) (by linarith only [sp])
  have delta : (u:ℝ)+472331059200000=p := by exact_mod_cast id
  have many : 492310000001 < (apPrimes p u).card := by
    change 492310000001 < ((apSet p p \ apSet p u).filter Nat.Prime).card
    exact_mod_cast (show (492310000001:ℝ) < (((apSet p p \ apSet p u).filter Nat.Prime).card : ℝ) by
      dsimp only at mass
      linarith only [eu,ep,add,mass,delta])
  by_contra bad
  have cap := (inject_step30 (N:=15744368640000) (by omega : u+30*15744368640000=p)
    (by omega) (show 2000000000000000 ≤ p by omega) bad).trans table
  change ((apPrimes p u).erase p).card ≤ 492310000000 at cap
  by_cases hp : p ∈ apPrimes p u
  · rw [card_erase_of_mem hp] at cap
    omega
  · rw [erase_eq_of_notMem hp] at cap
    omega

end PrimeRelations.SignedBridge.Shortcut
end

section
namespace PrimeRelations.SignedBridge.Shortcut

open Finset Polynomial Moment

theorem rank_from_conductor_polynomials (grh : DirichletLNonvanishingRightOfHalf)
    (p : Fin 30000 → ℕ[X]) (a : Fin 512 → ℕ[X])
    (dp : ∀ i, (p i).natDegree ≤ 2047) (da : ∀ j, (a j).natDegree ≤ 1025023)
    (early : ∀ k < 2047, (totalPoly p a).coeff k = 0)
    (upper : ∀ i x, x ≤ 2047 → 0 < (p i).coeff x →
      let c := 30*((i.val+1)*524812288+(2047-x))+1
      c.Prime ∧ c < 2000000000000000)
    (lower : ∀ j y, 0 < (a j).coeff y → (30*(j.val*1025024+y)+1).Prime)
    (floor_mass : ∀ r : Fin 1001, 585055589964 ≤
      bucket 1027071 1001 ((2047+r) % 1001) (totalPoly p a).coeff)
    (squares : 380590749892047198668508583 ≤
      ∑ r : Fin 1001, (bucket 1027071 1001 ((2047+r) % 1001) (totalPoly p a).coeff)^2)
    (energy : (normPoly p 2047 * normPoly a 1025023).coeff 1027070 ≤ 24878451485024871) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  classical
  apply rank_from_conductor_prefix grh
  let X := polyCount (W:=1001) (V:=1024) p a 2047
  let T := fun r : Fin 1001 => bucket 1027071 1001 ((2047+r) % 1001) (totalPoly p a).coeff
  have masses (r : Fin 1001) : mass X r = (T r : ℤ) := grid_mass p a 2047 r early
  have minimum (r : Fin 1001) : (585055589964:ℤ) ≤ mass X r := by
    rw [masses]
    exact_mod_cast floor_mass r
  have variance := stratified_variance X (by norm_num : (0:ℤ) ≤ 585055589964) minimum
  have size : (Fintype.card (Subcells 30000 512 1024) : ℤ) = 15728640000 := by simp [Subcells]
  rw [size] at variance
  have sum_sq : (380590749892047198668508583:ℤ) ≤ ∑ r,mass X r ^ 2 := by
    simp_rw [masses,← Nat.cast_pow,← Nat.cast_sum]
    exact_mod_cast squares
  have measured := grid_energy (K:=30000) (J:=512) (W:=1001) (V:=1024) (h:=2047)
    (by decide) p a dp da
  simp only [show 1001*1024-1=1025023 by decide,
    show 2047+1025023=1027070 by decide] at measured
  have energy_bound : (∑ r,∑ j,X r j ^ 2) ≤ (24878451485024871:ℤ) :=
    measured.trans (Int.ofNat_le.mpr energy)
  have zeros : zeroCount X ≤ 492310000000 := by
    by_contra! bad
    have excess : (492310000001:ℤ) ≤ zeroCount X := by exact_mod_cast bad
    linarith only [variance,sum_sq,energy_bound,excess]
  exact (missing_step_le_poly_zeros (K:=30000) (J:=512) (W:=1001) (V:=1024)
    (h:=2047) (by decide) (by decide) (by decide) p a dp upper lower).trans zeros

end PrimeRelations.SignedBridge.Shortcut
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

open Finset Polynomial

theorem rank_of_checked_families (grh : DirichletLNonvanishingRightOfHalf)
    (hi : ReportFamily HighOK highMeasure 0 30000 conductorUpperExpected)
    (lo : ReportFamily LowOK lowMeasure 0 512 lowerExpected) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  classical
  obtain ⟨_,p,pgood,pm,pr,pn⟩ := hi
  obtain ⟨_,a,agood,am,ar,an⟩ := lo
  simp only [Nat.zero_add] at pgood agood
  obtain ⟨_,_,mu,ml,en,mn,ss⟩ := conductor_scalar_checks
  have dp (i) := (pgood i).1
  have da (j) := (agood j).1
  have pb (i) := (pgood i).2.1
  have ab (j) := (agood j).2.1
  have um : (∑ i,(p i).eval 1)=7027409 := pm.symm.trans mu
  have lm : (∑ j,(a j).eval 1)=87559847 := am.symm.trans ml
  have deg := total_degree p a dp da
  have small : (totalPoly p a).eval 1 < radix64-1 := by
    rw [totalPoly,eval_mul,eval_finsetSum,eval_finsetSum,um,lm]
    decide
  change residueField conductorUpperExpected % residueMod = _ at pr
  change residueField lowerExpected % residueMod = _ at ar
  rw [Nat.mod_eq_of_lt (by decide +kernel : residueField conductorUpperExpected < residueMod)] at pr
  rw [Nat.mod_eq_of_lt (by decide +kernel : residueField lowerExpected < residueMod)] at ar
  have buckets (r : Fin 1001) :
      bucket 1027071 1001 ((2047+r.val) % 1001) (totalPoly p a).coeff =
        digit radix64 (residueProduct conductorUpperExpected lowerExpected) ((2047+r.val) % 1001) := by
    apply bucket_from_reports (n:=1027071) p a _ (Nat.mod_lt _ (by decide)) small pr ar
    exact deg.trans_lt (by decide)
  have upperNorm : normField conductorUpperExpected=(normPoly p 2047).eval radix64 := by
    rw [normPoly,eval_finsetSum]
    exact pn
  have lowerNorm : normField lowerExpected=(crop (normPoly a 1025023) 1022976 4095).eval radix64 := by
    rw [normPoly,crop_sum,eval_finsetSum]
    exact an
  apply Shortcut.rank_from_conductor_polynomials grh p a dp da
    (aggregate_early p a (fun j => (agood j).2.2.1))
    (fun i => (pgood i).2.2) (fun j => (agood j).2.2.2)
  · intro r
    rw [buckets r]
    exact each_at_least mn (Nat.mod_lt _ (by decide))
  · simp_rw [buckets]
    rw [residue_permutation (by decide : 0<1001) 2047
      (fun j => (digit radix64 (residueProduct conductorUpperExpected lowerExpected) j)^2),←mass_squares,ss]
  · have bound := energy_from_reports p a dp pb ab (um.trans_le (by decide)) lm.le upperNorm lowerNorm
    exact (bound.trans en).le

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

set_option maxHeartbeats 0 in
theorem upper_conductor_values : UpperRows.upperTotals.val=conductorUpperExpected := by decide +kernel

set_option maxHeartbeats 0 in
theorem lower_conductor_values : LowRows.lowTotals.val=lowerExpected := by decide +kernel

theorem rank_everywhere (grh : DirichletLNonvanishingRightOfHalf) :
    ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  apply rank_of_checked_families grh
  · rw [←upper_conductor_values]
    exact UpperRows.family
  · rw [←lower_conductor_values]
    exact LowRows.family

end PrimeRelations.SignedBridge.Moment.Terminal
end
