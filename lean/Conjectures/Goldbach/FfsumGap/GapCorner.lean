import Conjectures.Goldbach.FfsumGap.GapHayes

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap

class Lag where
  d : ℕ
  pos : 0 < d

set_option maxHeartbeats 4000000 in
abbrev gapN [Lag] : ℕ := Lag.d

set_option maxHeartbeats 4000000 in
lemma gap_pos [Lag] : 0 < gapN := Lag.pos

export SuperPolyChar2.Part64 (monic_add_full equal_coprime_reflection affine_class_card high_tag_empty)

end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Splice
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance CornerGeometryfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance CornerGeometryfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
theorem corner_scale_transfer {n k d : ℕ} (hn : 50000*gapN ≤ n)
    (hk : n-gapN ≤ k ∧ k ≤ n)
    (lo : (4991:ℝ)/10000 < (d:ℝ)/k) (hi : (d:ℝ)/k < 5009/10000) :
    InCorner n d := by
  have gp := gap_pos
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have nr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have kl : (n:ℝ) - gapN ≤ k := by
    have p : n ≤ k+gapN := by omega
    have pp : (n:ℝ) ≤ (k:ℝ)+gapN := by exact_mod_cast p
    linarith
  have ku : (k:ℝ) ≤ n := by exact_mod_cast hk.2
  have nl : (50000:ℝ)*gapN ≤ n := by exact_mod_cast hn
  have L := (lt_div_iff₀ kr).mp lo
  have U := (div_lt_iff₀ kr).mp hi
  exact ⟨(le_div_iff₀ nr).mpr (by linarith), (div_le_iff₀ nr).mpr (by linarith)⟩

set_option maxHeartbeats 4000000 in
theorem collar_in_corner {n k d : ℕ} {x : ℝ} (hx : 20000 < x) (hn : 50000*gapN ≤ n)
    (hk : n-gapN ≤ k ∧ k ≤ n) (hd : d ≤ k) (h : hWeight x k d ≠ 0) :
    InCorner n d := by
  have gp := gap_pos
  have z := hWeight_support hx (show 0<k by omega) hd h
  exact corner_scale_transfer hn hk (by linarith only [z.1]) (by linarith only [z.2])

set_option maxHeartbeats 4000000 in
theorem remainder_in_corner {n k d : ℕ} {x : ℝ} (hx : 20000 < x) (hn : 50000*gapN ≤ n)
    (hk : n-gapN ≤ k ∧ k ≤ n) (h : uWeight x k d ≠ 0) :
    InCorner n d := by
  have gp := gap_pos
  have z := uWeight_support hx (show 0<k by omega) h
  exact corner_scale_transfer hn hk z.1 (by linarith only [z.2])

set_option maxHeartbeats 4000000 in
theorem reversed_remainder_in_corner {n k d : ℕ} {x : ℝ}
    (hx : 20000 < x) (hn : 50000*gapN ≤ n)
    (hk : n-gapN ≤ k ∧ k ≤ n) (hd : d ≤ k) (h : reverseWeight k (uWeight x k) d ≠ 0) :
    InCorner n d := by
  have gp := gap_pos
  have z := reverse_uWeight_support hx (show 0<k by omega) hd h
  exact corner_scale_transfer hn hk (by linarith only [z.1]) z.2

set_option maxHeartbeats 4000000 in
theorem collar_splice_pure {n k l i j : ℕ} {x : ℝ}
    (hx : 20000 < x) (hn : 50000*gapN ≤ n)
    (hk : n-gapN ≤ k ∧ k ≤ n) (hl : n-gapN ≤ l ∧ l ≤ n)
    (hi : i ≤ k) (hI : hWeight x k i ≠ 0) (hJ : gWeight l j ≠ 0) :
    i+j+n/2500 ≤ n-gapN := by
  have gp := gap_pos
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lr : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have ku : (k:ℝ) ≤ n := by exact_mod_cast hk.2
  have lu : (l:ℝ) ≤ n := by exact_mod_cast hl.2
  have I := (div_lt_iff₀ kr).mp (hWeight_support hx (show 0<k by omega) hi hI).2
  have J := (div_lt_iff₀ lr).mp (gWeight_support hJ)
  have T : (2500:ℝ)*(n/2500:ℕ)≤n := by exact_mod_cast (show 2500*(n/2500)≤n by omega)
  have N : (50000:ℝ)*gapN ≤ n := by exact_mod_cast hn
  have z : (i:ℝ)+j+(n/2500:ℕ)+gapN ≤ n := by linarith
  have zn : i+j+n/2500+gapN ≤ n := by exact_mod_cast z
  omega

set_option maxHeartbeats 4000000 in
theorem unequal_corner_chamber {n i j r : ℕ} (hn : 50000*gapN ≤ n)
    (_li : 499*n ≤ 1000*i) (ui : 1000*i ≤ 501*n)
    (lj : 499*n ≤ 1000*j) (uj : 1000*j ≤ 501*n)
    (sr : r ≤ n/2500) (cross : n-gapN < i+j+r) :
    let s := n-gapN-i-r
    let b := j-s
    i+r ≤ n-gapN ∧ 0 < s ∧ s < j ∧ 0 < b ∧ n-gapN+b = i+j+r ∧
      1250*b ≤ 3*n+1250*gapN ∧ 400*b ≤ n+800 ∧ b ≤ n := by
  have gp := gap_pos
  dsimp only
  omega

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Asymptotics
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance CornerActualfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance CornerActualfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
private theorem hb_budget {q : ℝ} (hq : 1<q) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^2*q^(-(1/100:ℝ)*n) ≤ q^(-(1/200:ℝ)*n) := by
  have q₀ : 0<q := by linarith
  have b₀ : 0<(1/200:ℝ)*Real.log q := mul_pos (by norm_num) (Real.log_pos hq)
  have H := (isLittleO_pow_exp_pos_mul_atTop 2 b₀).bound (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H] with n hn
  change ‖(n:ℝ)^2‖ ≤ (1/4:ℝ)*‖Real.exp ((1/200:ℝ)*Real.log q*n)‖ at hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  rw [Real.rpow_def_of_pos q₀,Real.rpow_def_of_pos q₀]
  refine (mul_le_mul_of_nonneg_right
    (show 4*(n:ℝ)^2 ≤ Real.exp ((1/200:ℝ)*Real.log q*n) by linarith) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
theorem unequal_corner_tag_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ i j : ℕ, 499*n ≤ 1000*i → 1000*i ≤ 501*n →
        499*n ≤ 1000*j → 1000*j ≤ 501*n →
        ∀ C ∈ compactLowShortTags H (n/2500), n-gapN < i+j+C.natDegree →
          |tagDeviation (n-gapN) H i j C| ≤ (qK K:ℝ)^(-(1/200:ℝ)*n) := by
  let q : ℝ := qK K
  have q1 : 1<q := by linarith [qK_cast_ge_two (K:=K)]
  have q0 : 0<q := by linarith
  filter_upwards [corner_signed_rows_uniform K, hb_budget q1,
    eventually_ge_atTop (50000*gapN)] with n Rows Abs hn
  have gp := gap_pos
  intro H hH dh i j li ui lj uj C hc cross
  obtain ⟨hm,t⟩ := mem_filter.mp hc
  obtain ⟨cm,cd⟩ := (mem_monicDivisorsK hH.ne_zero).mp (mem_filter.mp hm).1
  have P := unequal_corner_chamber (show 50000*gapN ≤ n by omega) li ui lj uj t cross
  dsimp only at P
  let Q := ((i:ℝ)+1)^2 * q^(i+j-305*(n/10000))
  have R (η : K[X]) (ne : η≠0) (ed : η.natDegree < j-(n-gapN-i-C.natDegree)) :
      (∑ E∈cornerModuli H j,
        |if em : E.Monic then cornerMobiusRow H em (AdjoinRoot.mk E (η*(H/ₘ C))) i else 0|)≤Q :=
    Rows hH.ne_zero dh.le cm cd ne (by omega) (by omega) li ui lj uj
  have cr : n-gapN < i+C.natDegree+j := by omega
  rw [corner_tag_of_count P.1 cr, abs_div, abs_of_pos (pow_pos q0 _)]
  apply (div_le_div_of_nonneg_right (corner_countDiff_abs_le cm cd P.1 cr (by positivity) R)
    (pow_nonneg q0.le (n-gapN))).trans
  have powB : q^(i+j-305*(n/10000))/q^(n-gapN) ≤ q^(-(1/100:ℝ)*n) := by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub q0]
    apply Real.rpow_le_rpow_of_exponent_le q1.le
    have N : 100*(i+j-305*(n/10000))+n ≤ 100*(n-gapN) := by omega
    have Nr : (100:ℝ)*((i+j-305*(n/10000):ℕ):ℝ)+n ≤ 100*((n-gapN:ℕ):ℝ) := by exact_mod_cast N
    linarith only [Nr]
  have ip : ((i:ℝ)+1)^2≤4*(n:ℝ)^2 := by
    have I : (i:ℝ)≤n := by exact_mod_cast (show i≤n by omega)
    have N : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    calc
      _ ≤ (2*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [I,N]) 2
      _ = _ := by ring
  dsimp only [Q]
  rw [mul_div_assoc]
  exact (mul_le_mul ip powB (by positivity) (by positivity)).trans Abs

set_option maxHeartbeats 4000000 in
theorem unequal_gate_tail (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ {n i j : ℕ} {H : K[X]}, 2*gapN ≤ n → H.Monic → H.natDegree=n →
      |errorCell (n-gapN) H i j-shortTagError (n-gapN) H i j (n/2500)| ≤
        C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  let η : ℝ := 1/200000
  have hη : 0<η := by unfold η; norm_num
  obtain ⟨C,c0,HC⟩ := tauK_le_const_mul_rpow (K:=K) hη
  let q : ℝ := qK K
  have q0 : 0<q := qK_cast_pos (K:=K)
  have q1 : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨(C^2+1)*C*q,by positivity,?_⟩
  intro n i j h hn hm hd
  have gp := gap_pos
  let p := q^(η*(n:ℝ))
  have p0 : 0<p := Real.rpow_pos_of_pos q0 _
  have p1 : 1≤p := Real.one_le_rpow q1 (by positivity)
  have W (F : MonicDegK K (n-gapN)) : |legalRows h i j F.val|≤(C*p)^2 := by
    obtain ⟨gm,gd⟩ := monic_add_full hm hd (show F.val.natDegree<n by rw [F.prop.2]; omega)
    have f1 := HC F.val F.prop.1
    have f2 := HC (F.val+h) gm
    rw [gd] at f2
    have e : η*(F.val.natDegree:ℝ) ≤ η*n := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      exact_mod_cast (show F.val.natDegree≤n by rw [F.prop.2]; omega)
    have h1 : ((monicDivisorsK F.val).card:ℝ) ≤ C*p :=
      f1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 e) c0.le)
    apply (legalRows_tau h i j F.prop.1.ne_zero gm.ne_zero).trans
    rw [pow_two]
    exact mul_le_mul h1 f2 (Nat.cast_nonneg _) (by positivity)
  have Hh : ((monicDivisorsK h).card:ℝ)≤C*p := by simpa only [hd] using HC h hm
  have bound : (C*p)^2+1≤(C^2+1)*p^2 := by
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add (le_refl _) (one_le_pow₀ p1)
  have pc : p^3=q^(3*η*n:ℝ) := by
    unfold p
    rw [←Real.rpow_mul_natCast q0.le]
    norm_num
    congr 1
    ring
  have nr : (n:ℝ)<2500*((n/2500:ℕ)+1:ℝ) := by exact_mod_cast
    (show n<2500*(n/2500+1) by omega)
  have el : 3*η*n-(n/2500:ℕ)≤1-(77/200000:ℝ)*n := by
    dsimp [η]
    linarith only [nr]
  change _ ≤ (C^2+1)*C*q*q^(-(77/200000:ℝ)*n)
  calc
    _ ≤ ((C*p)^2+1)*((monicDivisorsK h).card:ℝ)/q^(n/2500) :=
      actual_error_minus_short_tags (by omega) hm.ne_zero (by positivity) W
    _ ≤ ((C^2+1)*p^2)*(C*p)/q^(n/2500) :=
      div_le_div_of_nonneg_right (mul_le_mul bound Hh (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (C^2+1)*C*(p^3/q^(n/2500)) := by ring
    _ = (C^2+1)*C*q^(3*η*n-(n/2500:ℕ):ℝ) := by
      rw [pc,Real.rpow_sub q0,Real.rpow_natCast]
    _ ≤ (C^2+1)*C*q^(1-(77/200000:ℝ)*n) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 el) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q0,Real.rpow_one,←neg_mul,←mul_assoc]

set_option maxHeartbeats 4000000 in
theorem unequal_cell_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ i j : ℕ, (i+j+n/2500 ≤ n-gapN ∨
        (499*n ≤ 1000*i ∧ 1000*i ≤ 501*n ∧ 499*n ≤ 1000*j ∧ 1000*j ≤ 501*n)) →
      |errorCell (n-gapN) H i j| ≤ C*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨A,a₀,T⟩ := unequal_gate_tail K
  obtain ⟨B,b₀,D⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=1/200000) (by norm_num)
  let q : ℝ := qK K
  have q₀ : 0<q := qK_cast_pos (K:=K)
  have q₁ : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [unequal_corner_tag_uniform K, eventually_ge_atTop (2*gapN)] with n N HN
  intro H hm hd i j how
  let P := errorCell (n-gapN) H i j
  let U := shortTagError (n-gapN) H i j (n/2500)
  let Z := q^(-(7/20000:ℝ)*n)
  have Z0 : 0≤Z := by unfold Z; positivity
  have t : |P-U| ≤ A*Z :=
    (T HN hm hd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q₁ (by nlinarith only [Nat.cast_nonneg (α:=ℝ) n])) a₀.le)
  have part : |U| ≤ ((monicDivisorsK H).card:ℝ)*q^(-(1/200:ℝ)*n) := by
    apply shortTagError_le hm.ne_zero (by positivity)
    intro C hc hc'
    rcases how with pure | ⟨i1,i2,j1,j2⟩
    · have d := (mem_filter.mp hc).2
      omega
    · exact N H hm hd i j i1 i2 j1 j2 C hc hc'
  have part' : |U| ≤ B*Z := calc
    _ ≤ (B*q^((1/200000:ℝ)*n))*q^(-(1/200:ℝ)*n) :=
      part.trans (mul_le_mul_of_nonneg_right (by simpa only [hd] using D H hm) (by positivity))
    _ = B * q^((1/200000:ℝ)*n+(-(1/200:ℝ)*n)) := by rw [Real.rpow_add q₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q₁
      (by nlinarith only [Nat.cast_nonneg (α:=ℝ) n])) b₀.le
  change |P|≤(A+B)*Z
  rw [show P=(P-U)+U by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add t part')

end
end SuperPolyChar2.Gap
