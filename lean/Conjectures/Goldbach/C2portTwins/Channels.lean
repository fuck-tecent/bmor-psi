import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series64
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series66

-- SuperPolyChar2.Part63S94SpliceChannels from Changlong Du, adapted as indicated at the entry.
section Part63S94SpliceChannels
namespace SuperPolyChar2.Part63.S94Splice
open Polynomial Finset Filter Part46f Part46h1 GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance twinPort0x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def Ch1ActualLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      dist (movingGatedBracket n h
          (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
          (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) /
        s86MovingScale n h) 1 < ε


set_option maxHeartbeats 4000000 in
def Ch3ActualRemainder (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h
          (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
          (movingSmoothDivisor n (hWeight x n))| / s86MovingScale n h < ε

set_option maxHeartbeats 4000000 in
def SignedBoxActualLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h
          (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
          (movingSmoothCofactor n (s86SmoothDegreeWeight x n))| /
        s86MovingScale n h < ε

set_option maxHeartbeats 4000000 in
private theorem actual_divisor_ch3 {x : ℝ} {n : ℕ} (hn : 0<n) {h : K[X]} (hh : h.degree<n) :
    movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n)) =
    movingGatedBracket n h (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
      (movingSmoothDivisor n (hWeight x n)) := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  have hf : F.val+h∈monics K n := MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
  rw [actual_divisor_collar x hn hf]

set_option maxHeartbeats 4000000 in
private theorem four_abs (a b c d : ℝ) :
    |2*a - b - 2*c + d| ≤ 2*|a|+|b|+2*|c|+|d| := by
  have h₁ := abs_add_le (2*a - b - 2*c) d
  have h₂ : |2*a-b-2*c|≤|2*a-b|+|2*c| := by simpa using abs_sub_le (2*a-b) 0 (2*c)
  have h₃ : |2*a-b|≤|2*a|+|b| := by simpa using abs_sub_le (2*a) 0 b
  have h₄ (x : ℝ) : |2*x|=2*|x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [h₄] at h₂ h₃
  linarith only [h₁,h₂,h₃]

set_option maxHeartbeats 4000000 in
theorem actual_compact_from_channels (H1 : Ch1ActualLimit K) (H3 : Ch3ActualRemainder K)
    (Hbox : SignedBoxActualLimit K) :
    ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (s86MovingCompact x n h / s86MovingScale n h) 1 < ε := by
  intro x hx ε e0
  have f0 : 0<ε/8 := by positivity
  have x12 : 12≤x := (by norm_num : (12:ℝ)≤20000).trans hx.le
  filter_upwards [H1 x hx _ f0, ch2_actual_singular_relative_uniform (K:=K) x12 _ f0,
    H3 x hx _ f0, Hbox x hx _ f0, eventually_ge_atTop (1:ℕ)] with n h1 h2 h3 h4 hn
  intro h ha
  let S := s86MovingScale n h
  let w := s86SmoothDegreeWeight x n
  let Md := movingSmoothDivisor (K:=K) n w
  let Mg := movingSmoothCofactor (K:=K) n w
  let B := movingGatedBracket n h
  let a := B Md movingLambda/S-1
  let b := B Md Md/S-1
  let c := B Md (movingSmoothDivisor n (hWeight x n))/S
  let d := B Mg Mg/S
  have sp : 0<S := scale_pos ha
  have C : s86MovingCompact x n h / S - 1 = 2*a-b-2*c+d := by
    rw [s94_smooth_compact_channels x hn ha.2.1]
    change (2*B Md movingLambda-B Md Md-2*B Md (movingSmoothCollar n w)+B Mg Mg)/S-1 = _
    rw [show B Md (movingSmoothCollar n w)=B Md (movingSmoothDivisor n (hWeight x n)) from
      actual_divisor_ch3 hn ha.2.1]
    unfold a b c d
    ring
  have ea : |a|<ε/8 := by simpa only [Real.dist_eq,a,B,Md,w,S,s86MovingScale] using h2 h ha
  have eb : |b|<ε/8 := by simpa only [Real.dist_eq] using h1 h ha
  have ec : |c|<ε/8 := by unfold c; rw [abs_div,abs_of_pos sp]; exact h3 h ha
  have ed : |d|<ε/8 := by unfold d; rw [abs_div,abs_of_pos sp]; exact h4 h ha
  rw [Real.dist_eq,C]
  exact (four_abs a b c d).trans_lt (by linarith only [ea,eb,ec,ed,e0])


set_option maxHeartbeats 4000000 in
theorem eventual_moving_twins_of_actual_channels
    (H1 : Ch1ActualLimit K) (H3 : Ch3ActualRemainder K) (Hbox : SignedBoxActualLimit K)
    (HT : TupleFamilyEstimate K) (HS : DivisorShellEstimate K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ P ≠ Q ∧ Q = P+h ∧ P+Q = h :=
  moving_eventually_pairs_of_s86
    (moving_estimates_of_splice (actual_compact_from_channels H1 H3 Hbox) (caseOne_of_tupleFamily HT) HS)

end
end SuperPolyChar2.Part63.S94Splice
end Part63S94SpliceChannels

-- SuperPolyChar2.Part63S94Ch3Limits from Changlong Du, adapted as indicated at the entry.
section Part63S94Ch3Limits
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter Part46f Part46h1 Part36b1b S94Splice
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4000000 in
private theorem natPolynomialExp {b : ℝ} (b0 : 0<b) (r : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^r*Real.exp (-b*n)) atTop (𝓝 0) := by
  have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ) b b0).comp tendsto_natCast_atTop_atTop
  have M := L.const_mul C
  rw [mul_zero] at M
  simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc] using M

set_option maxHeartbeats 4000000 in
private theorem ideal_majorant_tendsto {R : ℝ} (hR : 1<R) (C : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp (C*(n:ℝ)^((1:ℝ)/4))/R^(n/3)) atTop (𝓝 0) := by
  let L := Real.log R/8
  let D := max C 0
  have l0 : 0<L := div_pos (Real.log_pos hR) (by norm_num)
  have d0 : 0≤D := le_max_right _ _
  have r0 : 0<R := zero_lt_one.trans hR
  have z := natPolynomialExp l0 2 1
  simp only [one_mul] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max (12:ℕ) ⌈(D/L)^2⌉₊)] with n hn
    have n12 : 12≤n := (le_max_left ..).trans hn
    have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have n0 : (0:ℝ)≤n := Nat.cast_nonneg _
    have Dn : (D/L)^2≤n := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right (12:ℕ) ⌈(D/L)^2⌉₊).trans hn)
    have dB : D≤Real.sqrt n * L :=
      (div_le_iff₀ l0).mp ((Real.le_sqrt (div_nonneg d0 l0.le) n0).mpr Dn)
    have expo : C*(n:ℝ)^((1:ℝ)/4) ≤ L*(n:ℝ) := calc
      _ ≤ D*(n:ℝ)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)) d0
      _ ≤ (Real.sqrt n*L)*Real.sqrt n := mul_le_mul_of_nonneg_right dB (Real.sqrt_nonneg _)
      _ = _ := by rw [show (Real.sqrt n*L)*Real.sqrt n=L*(Real.sqrt n)^2 by ring,Real.sq_sqrt n0]
    have adm : (n:ℝ)≤4*((n/3:ℕ):ℝ) := by exact_mod_cast (show n≤4*(n/3) by omega)
    have den : Real.exp (2*L*(n:ℝ))≤R^(n/3) := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos r0]
      apply Real.exp_le_exp.mpr
      have rr := mul_le_mul_of_nonneg_left adm (Real.log_pos hR).le
      dsimp only [L]
      linarith only [rr]
    calc
      _ ≤ (n:ℝ)^2*Real.exp (L*n)/R^(n/3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expo) (by positivity)) (by positivity)
      _ ≤ (n:ℝ)^2*Real.exp (L*n)/Real.exp (2*L*n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) den
      _ = _ := by
        rw [mul_div_assoc,←Real.exp_sub]
        congr 2
        ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem pure_majorant_tendsto (C : ℝ) (c0 : 0≤C) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*((n:ℝ)/2)*((n:ℝ)/2) * C *
      (qK K:ℝ)^(-(77/200000:ℝ)*n)) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have qp : 1<q := by dsimp [q]; exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) (two_le_qK (K:=K)))
  let b := (77/200000:ℝ)*Real.log q
  have b0 : 0<b := mul_pos (by norm_num) (Real.log_pos qp)
  have e (n : ℕ) : q^(-(77/200000:ℝ)*n) = Real.exp (-b*n) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans qp)]
    unfold b
    congr 1
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (natPolynomialExp b0 4 C)
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have n1 : 1≤(n:ℝ) := by exact_mod_cast hn
    have bnd : ((n:ℝ)+1)^2*((n:ℝ)/2)*((n:ℝ)/2)≤(n:ℝ)^4 := by
      have xb : (n:ℝ)+1≤2*n := by linarith only [n1]
      have pb := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) xb 2
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pb (by positivity : (0:ℝ)≤n/2))
        (by positivity : (0:ℝ)≤n/2))).trans_eq (by ring)
    change ((n:ℝ)+1)^2*((n:ℝ)/2)*((n:ℝ)/2)*C*q^(-(77/200000:ℝ)*n) ≤ _
    rw [e n]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bnd c0) (Real.exp_pos _).le)).trans_eq (by ring)


set_option maxHeartbeats 4000000 in
def CornerEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (u : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |weightedBoxError (cornerBox n (n/2500)) n h (hWeight x n) (u x n)| < ε

set_option maxHeartbeats 4000000 in
def PairedEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (u : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (movingSmoothDivisor n (hWeight x n))
          (movingSmoothDivisor n (u x n))|/s86MovingScale n h < ε

set_option maxHeartbeats 4000000 in
theorem paired_of_corner (u : ℝ → ℕ → ℕ → ℝ)
    (cu : ∀ x : ℝ, 20000<x → ∀ n : ℕ, 0<n → Companion n (u x n))
    (HC : CornerEstimate K u) : PairedEstimate K u := by
  obtain ⟨C,c0,H⟩ := s94_pure_box_exp (K:=K)
  intro x hx ε ε0
  have e0 : 0<ε/30 := by positivity
  have E := (ideal_majorant_tendsto (ch2_eulerR_pos (K:=K)) (ch1EulerConst K)).eventually (gt_mem_nhds e0)
  have N := (pure_majorant_tendsto (K:=K) C c0.le).eventually (gt_mem_nhds e0)
  filter_upwards [HC x hx (ε/30) e0,E,N,eventually_ge_atTop (1:ℕ)] with n cor ni np hn
  intro h ha
  let R := (qK K:ℝ)^n
  let σ := movingSingular h
  let w := hWeight x n
  let v := u x n
  let Z := movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n v)
  let I := idealWeighted n h w v
  let P := weightedBoxError (pureBox n (n/2500)) n h w v
  let D := weightedBoxError (cornerBox n (n/2500)) n h w v
  have r0 : 0<R := pow_pos (by exact_mod_cast (Fintype.card_pos (α:=K))) _
  have sm : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have s0 : 0<σ := (by norm_num : (0:ℝ)<1/9).trans_le sm
  have hd := ha.2.1
  have nh : h.natDegree≤n := ((natDegree_lt_iff_degree_lt ha.1).mpr hd).le
  have ib : |I|<ε/30 := (ideal_H_companion_bound hx hn ha.1 nh v (cu x hx n hn)).trans_lt ni
  have pb : |P|<ε/30 := (H ha.1 hd w v (by positivity) (by positivity)
    (fun i _=>(companion_H hx hn).2 i) (fun j _=>(cu x hx n hn).2 j)).trans_lt np
  have cb : |D|<ε/30 := cor h ha
  have splitE : Z/R-I=P+D := actual_divisor_error_split hd (n/2500) w v
  have ZE : Z/R=I+P+D := by linarith only [splitE]
  have absZ : |Z/R|<ε/9 := by
    rw [ZE]
    have A := abs_add_le I P
    have B := abs_add_le (I+P) D
    linarith only [A,B,ib,pb,cb,ε0]
  change |Z|/(R*σ)<ε
  rw [←div_div,←show |Z/R|=|Z|/R by rw [abs_div,abs_of_pos r0]]
  apply (div_lt_iff₀ s0).mpr
  exact absZ.trans_le (by
    simpa only [div_eq_mul_inv,one_div,one_mul] using mul_le_mul_of_nonneg_left sm ε0.le)

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem corner_g_zero {x : ℝ} (hx : 20000<x) {n : ℕ} (hn : 0<n) (h : K[X]) :
    weightedBoxError (cornerBox n (n/2500)) n h (hWeight x n) (gWeight n)=0 := by
  unfold weightedBoxError
  apply sum_eq_zero
  intro p hp
  have hij := (mem_filter.mp hp).1
  have ht := (mem_filter.mp hp).2
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have iN := Nat.lt_succ_iff.mp (mem_range.mp hi)
  by_cases e : hWeight x n p.1=0 <;> by_cases f : gWeight n p.2=0 <;> try simp only [e,f,mul_zero,zero_mul]
  exfalso
  have hm := pure_crt_margin hx hn iN e f
  have H : (n:ℝ)<(p.1:ℝ)+p.2+(n/2500:ℕ) := by exact_mod_cast ht
  linarith only [hm,H,Nat.cast_nonneg (α:=ℝ) n]

set_option maxHeartbeats 4000000 in
theorem pure_splice_g : PairedEstimate K (fun _ n => gWeight n) := by
  apply paired_of_corner _ (fun _ _ _ hn=>companion_g hn)
  intro x hx ε e0
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro h _
  rw [corner_g_zero hx hn,abs_zero]
  exact e0

set_option maxHeartbeats 4000000 in
theorem ch3_of_signed_corner
    (HC : CornerEstimate K s86SmoothDegreeWeight) : Ch3ActualRemainder K := by
  have H := paired_of_corner s86SmoothDegreeWeight (fun x _ n _ => companion_w x n) HC
  intro x hx ε e0
  filter_upwards [H x hx ε e0] with n kn
  intro h ha
  rw [movingGatedBracket_comm ha.2.1]
  exact kn h ha

end
end SuperPolyChar2.Part63.S94Ch3
end Part63S94Ch3Limits

-- SuperPolyChar2.Part63S94Ch3CornerGlue from Changlong Du, adapted as indicated at the entry.
section Part63S94Ch3CornerGlue
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter S94Splice
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4000000 in
theorem ch3_corner_window {x : ℝ} (hx : 20000<x) {n i j : ℕ} (hn : 0<n) (hi : i≤n)
    (hH : hWeight x n i≠0) (hw : s86SmoothDegreeWeight x n j≠0)
    (hc : n < i + j + n/2500) :
    ((4999:ℝ)/10000 < (i:ℝ)/n ∧ (i:ℝ)/n < 5001/10000) ∧
    ((4995:ℝ)/10000 < (j:ℝ)/n ∧ (j:ℝ)/n < 1/2) := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have H := hWeight_support hx hn hi hH
  have ti := (div_lt_iff₀ n0).mp H.2
  have t : (2500:ℝ)*(n/2500:ℕ)≤n := by exact_mod_cast (show 2500*(n/2500)≤n by omega)
  have c : (n:ℝ)<(i:ℝ)+j+(n/2500:ℕ) := by exact_mod_cast hc
  refine ⟨H,?_⟩
  constructor
  · apply (lt_div_iff₀ n0).mpr
    linarith only [ti,t,c]
  · by_contra! jn
    have a := (le_div_iff₀ n0).mp jn
    apply hw
    unfold s86SmoothDegreeWeight halfWeight
    rw [max_eq_left (by linarith only [a] : (n:ℝ)/2-j≤0),zero_mul]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem shell_abs (a b c d : ℝ) :
    |2*a+2*b-2*c+d|≤2*|a|+2*|b|+2*|c|+|d| := by
  have h1 := abs_add_le (2*a+2*b-2*c) d
  have h2 : |2*a+2*b-2*c|≤|2*a+2*b|+|2*c| := by simpa using abs_sub_le (2*a+2*b) 0 (2*c)
  have h3 := abs_add_le (2*a) (2*b)
  have A (v : ℝ) : |2*v|=2*|v| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [A] at h2
  rw [A,A] at h3
  linarith only [h1,h2,h3]


set_option maxHeartbeats 4000000 in
theorem divisor_shell_of_signed_corners
    (Hu : CornerEstimate K uWeight)
    (Hr : CornerEstimate K (fun x n => reverseWeight n (uWeight x n)))
    (HH : CornerEstimate K hWeight) : DivisorShellEstimate K := by
  have H1 := pure_splice_g (K:=K)
  have H2 := paired_of_corner uWeight (fun x _ _ hn => companion_u x hn) Hu
  have H3 := paired_of_corner (fun x n => reverseWeight n (uWeight x n))
    (fun _ hx _ hn => companion_reverse_u hx hn) Hr
  have H4 := paired_of_corner hWeight (fun _ hx _ hn => companion_H hx hn) HH
  intro x hx ε ε0
  have e : 0<ε/8 := by positivity
  filter_upwards [H1 x hx (ε/8) e,H2 x hx (ε/8) e,H3 x hx (ε/8) e,H4 x hx (ε/8) e]
    with n Z1 Z2 Z3 Z4
  intro h ha
  let S := s86MovingScale n h
  let A := movingSmoothDivisor (K:=K) n (hWeight x n)
  let B := movingGatedBracket n h A
  let a := B (movingSmoothDivisor n (gWeight n))/S
  let b := B (movingSmoothDivisor n (uWeight x n))/S
  let c := B (movingSmoothDivisor n (reverseWeight n (uWeight x n)))/S
  let d := B A/S
  have s0 : 0<S := scale_pos ha
  have b1 : |a|<ε/8 := by unfold a; rw [abs_div,abs_of_pos s0]; exact Z1 h ha
  have b2 : |b|<ε/8 := by unfold b; rw [abs_div,abs_of_pos s0]; exact Z2 h ha
  have b3 : |c|<ε/8 := by unfold c; rw [abs_div,abs_of_pos s0]; exact Z3 h ha
  have b4 : |d|<ε/8 := by unfold d; rw [abs_div,abs_of_pos s0]; exact Z4 h ha
  have E : divisorShell x n h / S = 2*a+2*b-2*c+d := by
    unfold divisorShell a b c d B A
    ring
  calc
    _ = |divisorShell x n h/S| := by rw [abs_div,abs_of_pos s0]
    _ ≤ _ := by
      rw [E]
      exact (shell_abs a b c d).trans (by linarith only [b1,b2,b3,b4,ε0])

end
end SuperPolyChar2.Part63.S94Ch3
end Part63S94Ch3CornerGlue

-- SuperPolyChar2.Part63S94Ch3NativeGlue from Changlong Du, adapted as indicated at the entry.
section Part63S94Ch3NativeGlue
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem direct_caseOne_tuple : TupleFamilyEstimate K :=
  S86.CaseOne.s86_caseOne_uniform

set_option maxHeartbeats 4000000 in
theorem direct_collar_of_three_corners
    (Hu : CornerEstimate K uWeight)
    (Hr : CornerEstimate K (fun x n => reverseWeight n (uWeight x n)))
    (HH : CornerEstimate K hWeight) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (MovingPrimePower.gated n h / s86MovingScale n h)
          (s86MovingCompact x n h / s86MovingScale n h) ≤ C*smoothCollarRate x :=
  uniform_actual_collar (caseOne_of_tupleFamily direct_caseOne_tuple)
    (divisor_shell_of_signed_corners Hu Hr HH)


set_option maxHeartbeats 4000000 in
theorem eventual_pairs_from_remaining_corners
    (H1 : Ch1ActualLimit K) (HK : SignedBoxActualLimit K)
    (H3 : CornerEstimate K s86SmoothDegreeWeight)
    (Hu : CornerEstimate K uWeight)
    (Hr : CornerEstimate K (fun x n => reverseWeight n (uWeight x n)))
    (HH : CornerEstimate K hWeight) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree=n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree=n ∧ Irreducible Q ∧ P≠Q ∧ Q=P+h ∧ P+Q=h :=
  eventual_moving_twins_of_actual_channels H1 (ch3_of_signed_corner H3) HK
    direct_caseOne_tuple (divisor_shell_of_signed_corners Hu Hr HH)

end
end SuperPolyChar2.Part63.S94Ch3
end Part63S94Ch3NativeGlue

-- SuperPolyChar2.Part63S94EndpointScope from Changlong Du, adapted as indicated at the entry.
section Part63S94EndpointScope
namespace SuperPolyChar2.Part63.S94Endpoint
open Polynomial Filter GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical Topology
noncomputable section


set_option maxHeartbeats 4000000 in
def TwinWitness {K : Type*} [Field K] (n : ℕ) (h : K[X]) : Prop :=
  ∃ P Q : K[X], P.Monic ∧ P.natDegree=n ∧ Irreducible P ∧
    Q.Monic ∧ Q.natDegree=n ∧ Irreducible Q ∧ P≠Q ∧ Q=P+h ∧ P+Q=h


set_option maxHeartbeats 4000000 in
def EvenMovingPairs (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h → TwinWitness n h

set_option maxHeartbeats 4000000 in
def EvenMovingTwinLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
    dist ((n:ℝ)^2 * (MovingPrimePower.twins n h).card / s86MovingScale n h) 1 < ε

section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem admissible_when_card_two (hq : qK K=2) {n : ℕ} {h : K[X]} :
    MovingPrimePower.Admissible n h ↔ h≠0 ∧ h.degree<n ∧ (X*(X+1):K[X])∣h := by
  unfold MovingPrimePower.Admissible
  constructor
  · exact fun a => ⟨a.1,a.2.1,a.2.2 hq⟩
  · exact fun a => ⟨a.1,a.2.1,fun _ => a.2.2⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem admissible_when_card_ne_two (hq : qK K≠2) {n : ℕ} {h : K[X]} :
    MovingPrimePower.Admissible n h ↔ h≠0 ∧ h.degree<n := by
  unfold MovingPrimePower.Admissible
  constructor
  · exact fun a => ⟨a.1,a.2.1⟩
  · exact fun a => ⟨a.1,a.2,fun b => (hq b).elim⟩


set_option maxHeartbeats 4000000 in
theorem current_endpoint_scope
    (H1 : S94Splice.Ch1ActualLimit K) (HK : S94Splice.SignedBoxActualLimit K)
    (H3 : S94Ch3.CornerEstimate K s86SmoothDegreeWeight)
    (Hu : S94Ch3.CornerEstimate K S94Splice.uWeight)
    (Hr : S94Ch3.CornerEstimate K (fun x n => S94Splice.reverseWeight n (S94Splice.uWeight x n)))
    (HH : S94Ch3.CornerEstimate K S94Splice.hWeight) : EvenMovingPairs K :=
  S94Ch3.eventual_pairs_from_remaining_corners H1 HK H3 Hu Hr HH

set_option maxHeartbeats 4000000 in
theorem uniform_density_scope (H : S86MovingEstimates K) : EvenMovingTwinLimit K := by
  exact MovingPrimePower.uniform_twins_of_gated (c:=(1:ℝ)/9) (by norm_num)
    (Eventually.of_forall fun _ _ hh => movingSingular_ge_ninth hh.2.2)
    H.gated_limit

set_option maxHeartbeats 4000000 in
theorem existence_scope (H : S86MovingEstimates K) : EvenMovingPairs K :=
  moving_eventually_pairs_of_s86 H


set_option maxHeartbeats 4000000 in
theorem q_two_endpoint_scope (hq : qK K=2) (E : EvenMovingPairs K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], h≠0 → h.degree<n → (X*(X+1):K[X])∣h → TwinWitness n h := by
  obtain ⟨N,H⟩ := E
  exact ⟨N,fun n hn h h0 hd ha=> H n hn h ((admissible_when_card_two hq).mpr ⟨h0,hd,ha⟩)⟩


set_option maxHeartbeats 4000000 in
theorem larger_field_endpoint_scope (hq : qK K≠2) (E : EvenMovingPairs K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], h≠0 → h.degree<n → TwinWitness n h := by
  obtain ⟨N,H⟩ := E
  exact ⟨N,fun n hn h h0 hd=> H n hn h ((admissible_when_card_ne_two hq).mpr ⟨h0,hd⟩)⟩

end
end
end SuperPolyChar2.Part63.S94Endpoint
end Part63S94EndpointScope

-- SuperPolyChar2.Part63S94CornerShell from Changlong Du, adapted as indicated at the entry.
section Part63S94CornerShell
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Filter S94Splice
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def CornerCells (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ i j : ℕ,
    499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
    n < i+j+n/2500 → |errorCell n h i j| ≤ C*(qK K:ℝ)^(-c*n)

set_option maxHeartbeats 4000000 in
private theorem corner_nat {n i : ℕ} (hn : 0<n) (hi : InCorner n i) :
    499*n ≤ 1000*i ∧ 1000*i ≤ 501*n := by
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have a := (le_div_iff₀ n₀).mp hi.1
  have b := (div_le_iff₀ n₀).mp hi.2
  constructor
  · exact_mod_cast (show (499:ℝ)*n ≤ 1000*i by linarith)
  · exact_mod_cast (show (1000:ℝ)*i ≤ 501*n by linarith)


set_option maxHeartbeats 4000000 in
def CornerSupport (n : ℕ) (w v : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ n → j ≤ n → n < i+j+n/2500 → w i ≠ 0 → v j ≠ 0 →
    InCorner n i ∧ InCorner n j

set_option maxHeartbeats 4000000 in
theorem weighted_corner_exp (H : CornerCells K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ w v : ℕ → ℝ,
      Companion n w → Companion n v → CornerSupport n w v →
      |weightedBoxError (cornerBox n (n/2500)) n h w v| ≤
        C*(n:ℝ)^4*(qK K:ℝ)^(-c*n) := by
  obtain ⟨C,c,C₀,c₀,cell⟩ := H
  refine ⟨C,c,C₀,c₀,?_⟩
  filter_upwards [cell, eventually_ge_atTop 1] with n hn n₁
  intro h ha w v hw hv hs
  let L := cornerBox n (n/2500)
  let A := (n:ℝ)/2
  let R := C*(qK K:ℝ)^(-c*n)
  have r₀ : 0 ≤ R := by unfold R; positivity
  have a₀ : 0 ≤ A := by unfold A; positivity
  have hl : (L.card:ℝ) ≤ (2*(n:ℝ))^2 := by
    have hn' : L.card ≤ (2*n)^2 := calc
      _ ≤ (fullBox n).card := card_le_card (filter_subset ..)
      _ = (n+1)^2 := by simp [fullBox,pow_two]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hn'
  change |∑ p ∈ L, w p.1 * v p.2 * errorCell n h p.1 p.2| ≤ _
  calc
    _ ≤ ∑ p ∈ L, |w p.1 * v p.2 * errorCell n h p.1 p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ L, A*A*R := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hf,hc⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hf
      by_cases wi : w p.1 = 0
      · rw [wi,zero_mul,zero_mul,abs_zero]; positivity
      by_cases vj : v p.2 = 0
      · rw [vj,mul_zero,zero_mul,abs_zero]; positivity
      obtain ⟨I,J⟩ := hs _ _ (Nat.lt_succ_iff.mp (mem_range.mp hi))
        (Nat.lt_succ_iff.mp (mem_range.mp hj)) hc wi vj
      obtain ⟨i₁,i₂⟩ := corner_nat n₁ I
      obtain ⟨j₁,j₂⟩ := corner_nat n₁ J
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (hw.2 _) (hv.2 _) (abs_nonneg _) a₀)
        (hn h ha _ _ i₁ i₂ j₁ j₂ hc) (abs_nonneg _) (by positivity)
    _ ≤ (2*(n:ℝ))^2 * (A*A*R) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by unfold A R; ring

set_option maxHeartbeats 4000000 in
private theorem scaled_exp_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) {c : ℝ} (c₀ : 0 < c) (ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^4*(qK K:ℝ)^(-c*n) < ε := by
  have hq : 1 < (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  let b := c * Real.log (qK K)
  have b₀ : 0 < b := mul_pos c₀ (Real.log_pos hq)
  have hlim : Tendsto (fun n : ℕ => C*(n:ℝ)^4*Real.exp (-b*n)) atTop (𝓝 0) := by
    have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) b b₀).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using L.const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds e₀)] with n he
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq),
    show Real.log (qK K) * (-(c:ℝ)*n) = -b*n by unfold b; ring]
  exact he

set_option maxHeartbeats 4000000 in
theorem weighted_corner_limit (H : CornerCells K) (ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ w v : ℕ → ℝ,
      Companion n w → Companion n v → CornerSupport n w v →
      |weightedBoxError (cornerBox n (n/2500)) n h w v| < ε := by
  obtain ⟨C,c,_,c₀,Hc⟩ := weighted_corner_exp H
  filter_upwards [Hc, scaled_exp_small K C c₀ ε e₀] with n hn he
  exact fun h ha w v hw hv hs => (hn h ha w v hw hv hs).trans_lt he

set_option maxHeartbeats 4000000 in
theorem hh_corner_of_cells (H : CornerCells K) : CornerEstimate K hWeight := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  exact hn h ha _ _ (companion_H hx n₁) (companion_H hx n₁) fun _ _ hi hj _ wi wj =>
    ⟨corner_hWeight hx n₁ hi wi,corner_hWeight hx n₁ hj wj⟩

set_option maxHeartbeats 4000000 in
theorem hu_corner_of_cells (H : CornerCells K) : CornerEstimate K uWeight := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  exact hn h ha _ _ (companion_H hx n₁) (companion_u x n₁) fun _ _ hi _ _ wi wj =>
    ⟨corner_hWeight hx n₁ hi wi,corner_uWeight hx n₁ wj⟩

set_option maxHeartbeats 4000000 in
theorem hr_corner_of_cells (H : CornerCells K) :
    CornerEstimate K (fun x n => reverseWeight n (uWeight x n)) := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  exact hn h ha _ _ (companion_H hx n₁) (companion_reverse_u hx n₁) fun _ _ hi hj _ wi wj =>
    ⟨corner_hWeight hx n₁ hi wi,corner_reverse_uWeight hx n₁ hj wj⟩

set_option maxHeartbeats 4000000 in
theorem hw_corner_of_cells (H : CornerCells K) : CornerEstimate K s86SmoothDegreeWeight := by
  intro x hx ε e₀
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  intro h ha
  refine hn h ha _ _ (companion_H hx n₁) (companion_w x n) ?_
  intro i j hi _ hc wi wj
  refine ⟨corner_hWeight hx n₁ hi wi,?_⟩
  obtain ⟨_,L,U⟩ := ch3_corner_window hx n₁ hi wi wj hc
  exact ⟨by linarith only [L],by linarith only [U]⟩

set_option maxHeartbeats 4000000 in
private theorem smooth_low {n d : ℕ} {x : ℝ} (h : s86SmoothDegreeWeight x n d ≠ 0) :
    2*d < n := by
  by_contra! hi
  have a : (n:ℝ) ≤ 2*d := by exact_mod_cast hi
  apply h
  unfold s86SmoothDegreeWeight halfWeight
  rw [max_eq_left (by linarith only [a] : (n:ℝ)/2-d≤0),zero_mul]

set_option maxHeartbeats 4000000 in
theorem low_low_support (x : ℝ) {n : ℕ} (hn : 0 < n) :
    CornerSupport n (s86SmoothDegreeWeight x n) (s86SmoothDegreeWeight x n) := by
  intro i j _ _ hc wi wj
  have I := smooth_low wi
  have J := smooth_low wj
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have pair (d : ℕ) (a : 499*n ≤ 1000*d) (b : 1000*d ≤ 501*n) : InCorner n d := by
    have A : (499:ℝ)*n ≤ 1000*d := by exact_mod_cast a
    have B : (1000:ℝ)*d ≤ 501*n := by exact_mod_cast b
    exact ⟨(le_div_iff₀ n₀).mpr (by linarith only [A]),
      (div_le_iff₀ n₀).mpr (by linarith only [B])⟩
  exact ⟨pair i (by omega) (by omega),pair j (by omega) (by omega)⟩


set_option maxHeartbeats 4000000 in
theorem low_low_corner_of_cells (H : CornerCells K) (x : ℝ) (ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |weightedBoxError (cornerBox n (n/2500)) n h
        (s86SmoothDegreeWeight x n) (s86SmoothDegreeWeight x n)| < ε := by
  filter_upwards [weighted_corner_limit H ε e₀, eventually_ge_atTop 1] with n hn n₁
  exact fun h ha => hn h ha _ _ (companion_w x n) (companion_w x n) (low_low_support x n₁)

set_option maxHeartbeats 4000000 in
theorem divisor_shell_of_cells (H : CornerCells K) : DivisorShellEstimate K :=
  divisor_shell_of_signed_corners (hu_corner_of_cells H) (hr_corner_of_cells H)
    (hh_corner_of_cells H)

set_option maxHeartbeats 4000000 in
theorem ch3_of_cells (H : CornerCells K) : Ch3ActualRemainder K :=
  ch3_of_signed_corner (hw_corner_of_cells H)


set_option maxHeartbeats 4000000 in
def ShortTagSaving (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C κ : ℝ, 0 ≤ C ∧ (71:ℝ)/200000 ≤ κ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], MovingPrimePower.Admissible n h → ∀ i j : ℕ,
    499*n ≤ 1000*i → 1000*i ≤ 501*n → 499*n ≤ 1000*j → 1000*j ≤ 501*n →
    ∀ R ∈ compactLowShortTags h (n/2500), n < i+j+R.natDegree →
      |tagDeviation n h i j R| ≤ C*(qK K:ℝ)^(-κ*n)

set_option maxHeartbeats 4000000 in
theorem cells_of_short_tags (H : ShortTagSaving K) : CornerCells K := by
  obtain ⟨C,κ,c₀,k₀,hh⟩ := H
  obtain ⟨D,d₀,s⟩ := s94_cell_of_tag_exp (K:=K)
  refine ⟨D*(1+C),7/20000,by positivity,by norm_num,?_⟩
  filter_upwards [hh] with n T
  intro h ha i j a b c d _
  exact s ha.1 ha.2.1 k₀ c₀ (T h ha i j a b c d)

set_option maxHeartbeats 4000000 in
private theorem pure_low_limit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (x ε : ℝ) (e₀ : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |weightedBoxError (pureBox n (n/2500)) n h
        (s86SmoothDegreeWeight x n) (s86SmoothDegreeWeight x n)| < ε := by
  obtain ⟨C,c₀,P⟩ := s94_pure_box_exp (K:=K)
  filter_upwards [scaled_exp_small K C (c:=77/200000) (by norm_num) ε e₀,
    eventually_ge_atTop 1] with n kn hn
  intro h ha
  have pn := P ha.1 ha.2.1 _ _ (by positivity) (by positivity)
    (fun i _ => (companion_w x n).2 i) (fun i _ => (companion_w x n).2 i)
  have hx : (n:ℝ)+1 ≤ 2*n := by linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]
  apply lt_of_le_of_lt (pn.trans ?_) kn
  calc
    _ ≤ (2*(n:ℝ))^2*(n/2)*(n/2)*C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by gcongr
    _ = _ := by ring


set_option maxHeartbeats 4000000 in
theorem ch1_of_cells (H : CornerCells K) : Ch1ActualLimit K := by
  intro x hx ε e₀
  have e : 0 < ε/30 := by positivity
  have A := ch1_smooth_euler_relative_uniform (K:=K) (x:=x) (by linarith) (ε/3) (by positivity)
  filter_upwards [A,pure_low_limit K x (ε/30) e,low_low_corner_of_cells H x (ε/30) e]
    with n in₀ pn dn
  intro h ha
  let R := (qK K:ℝ)^n
  let σ := movingSingular h
  let w := s86SmoothDegreeWeight x n
  let Z := movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w)
  let I := idealWeighted n h w w
  let P := weightedBoxError (pureBox n (n/2500)) n h w w
  let D := weightedBoxError (cornerBox n (n/2500)) n h w w
  have i₀ : dist (I/σ) 1 < ε/3 := by
    unfold I
    rw [ideal_eq_raw ha.1]
    exact in₀ h ha
  have p₀ : |P| < ε/30 := pn h ha
  have d₀ : |D| < ε/30 := dn h ha
  have sm : (1:ℝ)/9 ≤ σ := movingSingular_ge_ninth ha.2.2
  have s₀ : 0 < σ := by linarith
  have diff : Z/R-I=P+D := actual_divisor_error_split ha.2.1 (n/2500) w w
  have q₀ : dist (Z/(R*σ)) (I/σ) < 2*ε/3 := by
    rw [Real.dist_eq, ←div_div, ←sub_div,diff,abs_div,abs_of_pos s₀]
    apply (div_lt_iff₀ s₀).mpr
    have ep := mul_le_mul_of_nonneg_left sm e₀.le
    linarith only [ep,abs_add_le P D,p₀,d₀,e₀]
  exact (dist_triangle (Z/(R*σ)) (I/σ) 1).trans_lt (by linarith only [i₀,q₀])


set_option maxHeartbeats 4000000 in
theorem divisor_channels_of_short_tags (H : ShortTagSaving K) :
    Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K := by
  have T := cells_of_short_tags H
  exact ⟨ch1_of_cells T, ch3_of_cells T, divisor_shell_of_cells T⟩
end
end SuperPolyChar2.Part63.S94Ch3
end Part63S94CornerShell

-- SuperPolyChar2.Part63S94SharedEndpoint from Changlong Du, adapted as indicated at the entry.
section Part63S94SharedEndpoint
namespace SuperPolyChar2.Part63.S94Endpoint
open Polynomial S94Ch3 S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]


structure SharedInputs (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop where
  corner : CornerCells K
  compactSigned : SignedBoxActualLimit K

set_option maxHeartbeats 4000000 in
theorem divisor_channels_of_common_corner (HC : CornerCells K) :
    Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K :=
  ⟨ch1_of_cells HC,ch3_of_cells HC,divisor_shell_of_cells HC⟩

set_option maxHeartbeats 4000000 in
private theorem s86_estimates_from_divisor_channels
    (D : Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K)
    (HK : SignedBoxActualLimit K) : S86MovingEstimates K :=
  moving_estimates_of_splice (actual_compact_from_channels D.1 D.2.1 HK)
    (caseOne_of_tupleFamily direct_caseOne_tuple) D.2.2


set_option maxHeartbeats 4000000 in
theorem s86_estimates_of_shared_inputs (H : SharedInputs K) : S86MovingEstimates K :=
  s86_estimates_from_divisor_channels (divisor_channels_of_common_corner H.corner) H.compactSigned

set_option maxHeartbeats 4000000 in
theorem pairs_and_density_of_shared_inputs (H : SharedInputs K) :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  let E := s86_estimates_of_shared_inputs H
  ⟨existence_scope E,uniform_density_scope E⟩


set_option maxHeartbeats 4000000 in
theorem pairs_and_density_of_short_tags
    (HT : ShortTagSaving K) (HK : SignedBoxActualLimit K) :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  pairs_and_density_of_shared_inputs ⟨cells_of_short_tags HT,HK⟩

end
end SuperPolyChar2.Part63.S94Endpoint
end Part63S94SharedEndpoint

-- SuperPolyChar2.Part63S94NativeCornerEndpoint from Changlong Du, adapted as indicated at the entry.
section Part63S94NativeCornerEndpoint
namespace SuperPolyChar2.Part63.S94Endpoint
open Polynomial Filter S94Ch3 S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem direct_corner_channels :
    Ch1ActualLimit K ∧ Ch3ActualRemainder K ∧ DivisorShellEstimate K :=
  divisor_channels_of_short_tags (s94_corner_tag_input K)

set_option maxHeartbeats 4000000 in
theorem direct_actual_s86_collar :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
        dist (MovingPrimePower.gated n h / s86MovingScale n h)
          (s86MovingCompact x n h / s86MovingScale n h) ≤ C*smoothCollarRate x :=
  uniform_actual_collar (caseOne_of_tupleFamily direct_caseOne_tuple) direct_corner_channels.2.2

set_option maxHeartbeats 4000000 in
theorem pairs_and_density_of_signed_box (H : SignedBoxActualLimit K) :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  pairs_and_density_of_short_tags (s94_corner_tag_input K) H

end
end SuperPolyChar2.Part63.S94Endpoint
end Part63S94NativeCornerEndpoint
