import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.RootGrid

/-!
Sub1. Exact compression by k = n (4p+j), and removal of small arithmetic kernels.
A fixed n|k determines j,p, and its stationary point participates in at most one block.
The normalized coefficient is at most tau(k), with the full original signs retained.
For every l|N and l*j^2|k discard k <= 4 N^(27/104)(l*j)^4, all at once.
The sum of discarded k^(-3/4) is at most 8 tau(N) N^(27/416)(1+log(4N)).
On the remaining set, l*j < N^(23/832); in particular gcd(N,k) is small, N*k
is not square, and the squarefree kernel of k outside N is > 4 N^(27/104).
The final equivalence does NOT establish SiftedGridControl.
-/

/- FresnelTail5 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


open MeasureTheory

set_option maxHeartbeats 500000 in
theorem fresnel_tail {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, e (x^2)‖ ≤ 1/a := by
  let w := (4:ℂ)*Real.pi*Complex.I
  let f := fun x:ℝ => e (x^2)
  have hc : Continuous f := by unfold f e;fun_prop
  have hx (x : ℝ) (h : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at h
    exact ha.trans_le h.1
  have hb := ha.trans_le hab
  have hdf (x : ℝ) : HasDerivAt f (w*(x:ℂ)*f x) x := by
    have hp : HasDerivAt (fun t:ℝ => t^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    have h := ((hp.ofReal_comp.const_mul
      ((2:ℂ)*Real.pi)).mul_const Complex.I).cexp
    convert h using 1
    · rfl
    unfold w f e
    push_cast
    ring
  have hd (x : ℝ) (h : x ∈ Set.uIcc a b) :
      HasDerivAt (fun y : ℝ => f y / (y:ℂ))
        (w*f x-f x/(x:ℂ)^2) x := by
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (hx x h).ne'
    convert (hdf x).div (hasDerivAt_id' x).ofReal_comp hx0 using 1
    push_cast
    field_simp
  have hg : IntervalIntegrable (fun x:ℝ => f x/(x:ℂ)^2) volume a b :=
    (hc.continuousOn.div (g := fun x:ℝ => (x:ℂ)^2) (by fun_prop)
      (fun x h => pow_ne_zero _ ((Complex.ofReal_ne_zero.mpr (hx x h).ne')))).intervalIntegrable
  have h1 : IntervalIntegrable (fun x => w*f x) volume a b :=
    (continuous_const.mul hc).intervalIntegrable a b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.sub hg)
  rw [intervalIntegral.integral_sub h1 hg,intervalIntegral.integral_const_mul] at h
  have hi : IntervalIntegrable (fun x:ℝ => 1/x^2) volume a b :=
    (continuousOn_const.div (g := fun x:ℝ => x^2) (by fun_prop)
      (fun x u => pow_ne_zero _ (hx x u).ne')).intervalIntegrable
  have hu : ‖∫ x in a..b, f x/(x:ℂ)^2‖ ≤ 1/a-1/b := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun x _ => ?_) hi).trans_eq ?_
    · rw [norm_div,show ‖f x‖ = 1 from norm_e _,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,sq_abs]
    · have hv (x : ℝ) (u : x ∈ Set.uIcc a b) :
          HasDerivAt (fun t:ℝ => -(t⁻¹)) (1/x^2) x := by
        convert ((hasDerivAt_id' x).inv (hx x u).ne').neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hv hi]
      ring
  have h2 : ‖w * (∫ x in a..b, f x)‖ ≤ 2/a := by
    rw [sub_eq_iff_eq_add.mp h]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hu).trans ?_)
    rw [norm_div,norm_div,show ‖f a‖ = 1 from norm_e _,show ‖f b‖ = 1 from norm_e _,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ha,abs_of_pos hb]
    ring_nf
    exact le_rfl
  have hw : 2 ≤ ‖w‖ := by
    unfold w
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    linarith [Real.pi_gt_three]
  rw [norm_mul] at h2
  have hh := (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans h2
  change ‖∫ x in a..b, f x‖ ≤ _
  exact le_of_mul_le_mul_left (hh.trans_eq (show 2/a = 2*(1/a) by ring)) (by norm_num)

theorem fresnel_norm {G : ℝ} (hg : 0 ≤ G) : ‖fresnel G‖ ≤ 4 := by
  let z := G/256
  let f := fun x:ℝ => e (x^2)
  have hz : 0 ≤ z := by unfold z;positivity
  have hc : Continuous f := by unfold f e;fun_prop
  have he : (∫ x in -z..0, f x) = ∫ x in 0..z, f x := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=z) f
    simpa [f] using h.symm
  have hw : ‖∫ x in 0..z, f x‖ ≤ 2 := by
    have hn (x : ℝ) (hx : 0 ≤ x) : ‖∫ t in 0..x, f t‖ ≤ x := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1)
        (fun t _ => (norm_e _).le)).trans_eq ?_
      rw [sub_zero,abs_of_nonneg hx,one_mul]
    by_cases h : z ≤ 1
    · exact (hn _ hz).trans (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 z)]
    exact (norm_add_le _ _).trans ((add_le_add (hn 1 zero_le_one)
      (fresnel_tail zero_lt_one (le_of_not_ge h))).trans (by norm_num))
  change ‖∫ x in -z..z, f x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable 0 _),he]
  exact (norm_add_le _ _).trans ((add_le_add hw hw).trans (by norm_num))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Radical2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def radScale (s : Sector) (N k : ℕ) : ℝ :=
  (64 / den s)^((1:ℝ)/4) * (N:ℝ)^((1:ℝ)/4) / (k:ℝ)^((3:ℝ)/4)

def radBase (s : Sector) (N k : ℕ) : ℂ :=
  e (Real.sqrt ((N:ℝ)*k/den s))*((radScale s N k:ℂ)*fresnel (stretch N))

theorem rad_scale_id (s : Sector) {N k : ℕ} (hk : 0 < k) :
    (radScale s N k)^4 = 64*N/(den s*(k:ℝ)^3) := by
  have hd : 0 < den s := lt_of_lt_of_le zero_lt_one (den_bounds s).1
  unfold radScale
  rw [div_pow,mul_pow,← Real.rpow_natCast _ 4,← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast _ 4,← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast _ 4,← Real.rpow_mul (by positivity)]
  norm_num
  field_simp

theorem radial_width (s : Sector) {N n p j : ℕ} (hn : 0 < n) (hp : 0 < p) :
    localWidth (amper s N n) (grid 4 j) p =
      n * radScale s N (n*(4*p+j)) := by
  have hd : 0 < den s := lt_of_lt_of_le zero_lt_one (den_bounds s).1
  have hr : 0 < (p:ℝ)+grid 4 j := by unfold grid;positivity
  have ha : 0 ≤ amper s N n := by unfold amper;positivity
  have hw : 0 ≤ localWidth (amper s N n) (grid 4 j) p := Real.sqrt_nonneg _
  have hv : 0 ≤ radScale s N (n*(4*p+j)) := by unfold radScale;positivity
  apply (pow_left_inj₀ hw (by positivity) (by norm_num : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,rad_scale_id s (by positivity)]
  unfold localWidth
  have ht : 0 ≤ turn (amper s N n) (grid 4 j) p := Real.sqrt_nonneg _
  rw [show ∀x:ℝ, x^4=(x^2)^2 by intro;ring,Real.sq_sqrt (div_nonneg ht hr.le),div_pow]
  unfold turn
  rw [Real.sq_sqrt (div_nonneg ha hr.le)]
  have he : ((n*(4*p+j):ℕ):ℝ) = 4*(n:ℝ)*((p:ℝ)+grid 4 j) := by
    unfold grid;push_cast;ring
  rw [he]
  unfold amper
  field_simp
  ring

theorem radial_wave (s : Sector) {N n p j : ℕ} (hn : 0 < n) (hp : 0 < p) :
    stationaryWave (amper s N n) ((p:ℝ)+grid 4 j) (stretch N)
      (localWidth (amper s N n) (grid 4 j) p) =
      (n:ℂ)*radBase s N (n*(4*p+j)) := by
  have hph : 2 * Real.sqrt (amper s N n * (p+grid 4 j)) =
      Real.sqrt ((N:ℝ)*((n*(4*p+j):ℕ):ℝ)/den s) := by
    rw [show (2:ℝ) = Real.sqrt 4 by norm_num,←Real.sqrt_mul (by norm_num)]
    congr 1
    unfold amper grid
    push_cast;ring
  unfold stationaryWave radBase
  rw [radial_width s hn hp,hph]
  push_cast;ring

theorem radBase_le (s : Sector) (N k : ℕ) :
    ‖radBase s N k‖ ≤ 12*(N:ℝ)^((1:ℝ)/4)/(k:ℝ)^((3:ℝ)/4) := by
  have hd := (den_bounds s).1
  have hd0 : 0 < den s := by linarith
  have h4 : (64/den s)^((1:ℝ)/4) ≤ 3 := by
    have hm : 64/den s ≤ (3:ℝ)^4 := (div_le_self (by norm_num) hd).trans (by norm_num)
    refine (Real.rpow_le_rpow (by positivity) hm (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul (by norm_num)]
    norm_num
  have hv : 0 ≤ radScale s N k := by unfold radScale;positivity
  unfold radBase
  rw [norm_mul,norm_e,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_left (fresnel_norm (G:=stretch N) (Real.sqrt_nonneg _)) hv).trans ?_
  unfold radScale
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (N:ℝ)^((1:ℝ)/4))]


def rootTwist (s : Sector) (n j : ℕ) : ℂ :=
  e (n*shift s) * (if s=1 then star (ph 4 1 j)/4 else
    if s=3 then star (ph 4 3 j)/4 else if j=0 then 1 else 0)

theorem rootTwist_le (s : Sector) (n j : ℕ) : ‖rootTwist s n j‖ ≤ 1 := by
  unfold rootTwist ph
  rw [norm_mul,norm_e,one_mul]
  split_ifs <;> norm_num [norm_div,norm_star,norm_e]

theorem rootFreq_eq (s : Sector) (N a b n : ℕ) :
    rootFreq s N a b n =
      ∑ j ∈ range 4, rootTwist s n j * rootAction s N a b n (grid 4 j) := by
  unfold rootFreq rootTwist residueRoot
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  by_cases h1 : s=1
  · simp only [ite_eq_left h1,sum_div]
    exact sum_congr rfl fun _ _ => by ring
  simp only [ite_eq_right h1]
  by_cases h3 : s=3
  · simp only [ite_eq_left h3,sum_div]
    exact sum_congr rfl fun _ _ => by ring
  simp [h3,ite_mul,grid]

def rootRange (N : ℕ) :=
  (Icc 1 ⌊4*(N:ℝ)^((77:ℝ)/208)⌋₊).filter (fun k:ℕ => (N:ℝ)^((27:ℝ)/104) < k)

def cellSet (s : Sector) (N a n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range 4).sigma fun j => harmonics (rate s N n a) (grid 4 j)

def fullCell (s : Sector) (N a b n : ℕ) (u : Σ _ : ℕ, ℕ) : ℂ :=
  rootTwist s n u.1 * rootTerm a b (amper s N n) (grid 4 u.1) (stretch N) u.2

def cellCode (n : ℕ) (u : Σ _ : ℕ, ℕ) := n*(4*u.2+u.1)
def cellDecode (n k : ℕ) : Σ _ : ℕ, ℕ := ⟨k/n % 4,k/n/4⟩

theorem decode_code (s : Sector) {N a n : ℕ} (hn : 0 < n) {u : Σ _ : ℕ, ℕ}
    (hu : u ∈ cellSet s N a n) : cellDecode n (cellCode n u) = u := by
  obtain ⟨j,p⟩ := u
  have hj := mem_range.mp (mem_sigma.mp hu).1
  simp only [cellDecode,cellCode,Nat.mul_div_cancel_left _ hn]
  simp only at hj
  rw [show (4*p+j) % 4 = j by omega,show (4*p+j)/4=p by omega]

theorem code_decode {n k : ℕ} (hd : n ∣ k) : cellCode n (cellDecode n k) = k := by
  unfold cellCode cellDecode
  exact (congrArg (n*·) (Nat.div_add_mod (k/n) 4)).trans (Nat.mul_div_cancel' hd)

theorem cell_in_range (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a))
    {u : Σ _ : ℕ, ℕ} (hu : u ∈ cellSet s N a n) (hz : fullCell s N a b n u ≠ 0) :
    cellCode n u ∈ rootRange N := by
  have h0 : rootTerm a b (amper s N n) (grid 4 u.1) (stretch N) u.2 ≠ 0 :=
    fun z => hz (by unfold fullCell;rw [z,mul_zero])
  have h := root_product_range s hN ha hab hb hcap hn (mem_sigma.mp hu).2 h0
  have hlo := (le_mul_of_one_le_left (by positivity : 0 ≤ (N:ℝ)^((27:ℝ)/104))
    (den_bounds s).1).trans_lt h.1
  have hhi := (le_mul_of_one_le_left (by positivity : 0 ≤ ((cellCode n u:ℕ):ℝ))
    (den_bounds s).1).trans h.2
  have hk : 0 < cellCode n u := by
    exact_mod_cast (lt_trans (by positivity) hlo : (0:ℝ) < (cellCode n u:ℝ))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,Nat.le_floor hhi⟩,hlo⟩

def binWeight (s : Sector) (N a b n k : ℕ) : ℂ :=
  let u := cellDecode n k
  let t := turn (amper s N n) (grid 4 u.1) u.2
  if n ∈ live s N a (cut N a) ∧ 16 ≤ rate s N n a ∧
      u ∈ cellSet s N a n ∧ (a:ℝ) ≤ t ∧ t ≤ b
  then ((sineCoeff (cut N a) n:ℂ)*n)*rootTwist s n u.1 else 0

theorem binWeight_off (s : Sector) {N a b n k : ℕ}
    (h : n ∉ live s N a (cut N a)) : binWeight s N a b n k = 0 := by
  simp [binWeight,h]

theorem cell_reindex (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) :
    (sineCoeff (cut N a) n:ℂ) * rootFreq s N a b n =
      ∑ k ∈ rootRange N, if n ∣ k then
        radBase s N k * binWeight s N a b n k else 0 := by
  by_cases hr : 16 ≤ rate s N n a
  swap
  · simp [rootFreq_eq,rootAction,binWeight,hr]
  rw [rootFreq_eq]
  simp only [rootAction,ite_eq_left hr,dualAction,mul_sum]
  rw [sum_sigma']
  let f := fun u : Σ _ : ℕ, ℕ => (sineCoeff (cut N a) n:ℂ) * fullCell s N a b n u
  let S := cellSet s N a n
  let T := rootRange N
  let g := fun k : ℕ => if n ∣ k then radBase s N k * binWeight s N a b n k else 0
  change (∑ u ∈ S, f u) = ∑ k ∈ T, g k
  have hn1 := (mem_live.mp hn).1.1
  have h1 : (∑ u ∈ S, f u) = ∑ u ∈ S with cellCode n u ∈ T, f u := by
    rw [sum_filter]
    refine sum_congr rfl fun u hu => ?_
    by_cases h : cellCode n u ∈ T
    · rw [ite_eq_left h]
    have hz : fullCell s N a b n u = 0 :=
      Classical.byContradiction fun hz => h (cell_in_range s hN ha hab hb hcap hn hu hz)
    rw [ite_eq_right h,show f u = 0 by unfold f;rw [hz,mul_zero]]
  have h2 : (∑ k ∈ T, g k) = ∑ k ∈ T with n ∣ k ∧ cellDecode n k ∈ S, g k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : n ∣ k
    · by_cases h' : cellDecode n k ∈ S
      · rw [ite_eq_left (And.intro h h')]
      simp [g,h,binWeight,show cellDecode n k ∉ cellSet s N a n from h',h']
    simp [g,h]
  rw [h1,h2]
  refine sum_nbij' (cellCode n) (cellDecode n) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu,hk⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hk,dvd_mul_right _ _,by rw [decode_code s hn1 hu];exact hu⟩
  · intro k hk
    obtain ⟨hk,hd,hu⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hu,by rw [code_decode hd];exact hk⟩
  · exact fun u hu => decode_code s hn1 (mem_filter.mp hu).1
  · exact fun k hk => code_decode (mem_filter.mp hk).2.1
  intro u hu
  have hu' : u ∈ cellSet s N a n := (mem_filter.mp hu).1
  have hp : 0 < u.2 := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hu').2).1).1
  have hd : n ∣ cellCode n u := dvd_mul_right _ _
  simp only [f,fullCell,g,ite_eq_left hd,binWeight,decode_code s hn1 hu',hn,hr,hu',
    true_and,rootTerm]
  split_ifs
  · rw [radial_wave s hn1 hp]
    unfold cellCode;ring
  ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Regroup3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem root_block_coeff (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt) :
    rootSine s N a b =
      (∑ k ∈ rootRange N, radBase s N k * ∑ n ∈ k.divisors, binWeight s N a b n k).im := by
  let S := live s N a (cut N a)
  have eq : (∑ n ∈ S, (sineCoeff (cut N a) n:ℂ) * rootFreq s N a b n) =
      (∑ k ∈ rootRange N, radBase s N k * ∑ n ∈ k.divisors, binWeight s N a b n k) := by
    rw [sum_congr rfl (fun n hn => cell_reindex s hN ha hab hb hcap hn),sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hk).1).1
    rw [←sum_filter,mul_sum]
    refine sum_subset ?_ ?_
    · exact fun n hn => Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2,hk0⟩
    intro n hn hn'
    have h : n ∉ S := fun h => hn' (mem_filter.mpr ⟨h,(Nat.mem_divisors.mp hn).1⟩)
    rw [binWeight_off s h,mul_zero]
  rw [←eq,Complex.im_sum]
  simp [S,rootSine,Complex.mul_im]

def radPacket (s : Sector) (N M n k : ℕ) : ℂ :=
  if M=0 then 0 else radPacket s N (M/2) n k + binWeight s N (M/2+1) M n k
termination_by M
decreasing_by omega

def radCoeff (s : Sector) (N M k : ℕ) : ℂ :=
  ∑ n ∈ k.divisors, radPacket s N M n k

theorem partial_radical (s : Sector) {N : ℕ} (hN : 2 ≤ N) :
    ∀ M : ℕ, M ≤ N.sqrt → rootPartial s N M =
      (∑ k ∈ rootRange N, radBase s N k * radCoeff s N M k).im := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM
    rw [rootPartial]
    by_cases h0 : M=0
    · subst M
      have h (n k : ℕ) : radPacket s N 0 n k = 0 := by rw [radPacket,ite_eq_left rfl]
      simp [radCoeff,h]
    have he (k : ℕ) : radCoeff s N M k = radCoeff s N (M/2) k +
        ∑ n ∈ k.divisors, binWeight s N (M/2+1) M n k := by
      unfold radCoeff
      rw [←sum_add_distrib]
      exact sum_congr rfl fun n _ => by rw [radPacket,ite_eq_right h0]
    rw [ite_eq_right h0,ih _ (by omega : M/2 < M) (by omega),
      root_block_coeff s hN (by omega) (by omega) (by omega) hM]
    simp only [he,mul_add,sum_add_distrib,Complex.add_im]

theorem rootTotal_radical (s : Sector) {N : ℕ} (hN : 2 ≤ N) :
    rootTotal s N =
      (∑ k ∈ rootRange N, radBase s N k * radCoeff s N N.sqrt k).im :=
  partial_radical s hN N.sqrt le_rfl


theorem radPacket_norm (s : Sector) (N n k : ℕ) :
    ∀ M : ℕ, ‖radPacket s N M n k‖ ≤ 1 ∧
      (M < turn (amper s N n) (grid 4 (cellDecode n k).1) (cellDecode n k).2 →
        radPacket s N M n k = 0) := by
  let u := cellDecode n k
  let t := turn (amper s N n) (grid 4 u.1) u.2
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rw [radPacket]
    by_cases h0 : M=0
    · simp [h0]
    rw [ite_eq_right h0]
    have hm : (↑(M/2:ℕ):ℝ) ≤ M := by exact_mod_cast (show M/2≤M by omega)
    have hr := ih (M/2) (by omega)
    let a := M/2+1
    change ‖radPacket s N (M/2) n k + binWeight s N a M n k‖ ≤ 1 ∧
      ((M:ℝ) < t → radPacket s N (M/2) n k + binWeight s N a M n k = 0)
    unfold binWeight
    dsimp only
    split
    next h =>
      obtain ⟨hn,_,_,ht,ht'⟩ := h
      have htop : (↑(M/2:ℕ):ℝ) < t :=
        lt_of_lt_of_le (by exact_mod_cast (show M/2 < a by unfold a;omega)) ht
      rw [hr.2 htop,zero_add]
      refine ⟨?_,fun h => False.elim ((not_lt_of_ge ht') h)⟩
      obtain ⟨⟨hn1,hn2⟩,_⟩ := mem_live.mp hn
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
      have hc := mul_le_mul_of_nonneg_right (sineCoeff_le hn1 hn2)
        (by positivity : 0 ≤ (n:ℝ))
      rw [one_div,inv_mul_cancel₀ (by positivity)] at hc
      exact (mul_le_mul hc (rootTwist_le s _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    next h =>
      rw [add_zero]
      exact ⟨hr.1,fun h => hr.2 (hm.trans_lt h)⟩

theorem radCoeff_norm (s : Sector) (N M k : ℕ) :
    ‖radCoeff s N M k‖ ≤ k.divisors.card := by
  unfold radCoeff
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => (radPacket_norm s N n k M).1)).trans_eq
    (by simp))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SiftedArithmetic -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def neg34 (k : ℕ) : ℝ := 1 / (k:ℝ)^((3:ℝ)/4)

theorem neg34_nn (k : ℕ) : 0 ≤ neg34 k := by unfold neg34;positivity

theorem quartDiff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^4 - y^4 ≤ 4*(x-y)*x^3 := by
  have h : 0 ≤ (x-y)^2*(3*x^2+2*x*y+y^2) := by positivity
  linarith only [h]

theorem neg34_sum (M : ℕ) :
    ∑ k ∈ Icc 1 M, neg34 k ≤ 4*(M:ℝ)^((1:ℝ)/4) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
    have h4 (n : ℕ) : ((n:ℝ)^((1:ℝ)/4))^4 = n := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have h3 (n : ℕ) : ((n:ℝ)^((1:ℝ)/4))^3 = (n:ℝ)^((3:ℝ)/4) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have h := quartDiff (by positivity : 0 ≤ ((m+1:ℕ):ℝ)^((1:ℝ)/4))
        (by positivity : 0 ≤ (m:ℝ)^((1:ℝ)/4))
    rw [h4,h4,h3,Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at h
    refine (add_le_add ih (show neg34 (m+1) ≤
      4*(((m+1:ℕ):ℝ)^((1:ℝ)/4)-(m:ℝ)^((1:ℝ)/4)) from ?_)).trans_eq (by ring)
    unfold neg34
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    exact h


theorem dilation_row {q : ℕ} (hq : 0 < q) (Z : ℕ) :
    (∑ k ∈ Icc 1 Z with q ∣ k, neg34 k) ≤
      4*(Z:ℝ)^((1:ℝ)/4)/(q:ℝ) := by
  have h1 : (∑ k ∈ Icc 1 Z with q ∣ k, neg34 k) =
      ∑ m ∈ Icc 1 (Z/q), neg34 (m*q) := by
    symm
    refine sum_nbij' (fun m => m*q) (fun k => k/q) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      obtain ⟨hm,hz⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hq,(Nat.le_div_iff_mul_le hq).mp hz⟩,
        dvd_mul_left _ _⟩
    · intro k hk
      obtain ⟨hk,hd⟩ := mem_filter.mp hk
      obtain ⟨hk,hz⟩ := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk hd) hq,Nat.div_le_div_right hz⟩
    · exact fun m _ => Nat.mul_div_cancel _ hq
    · exact fun k hk => Nat.div_mul_cancel (mem_filter.mp hk).2
  have h2 (m : ℕ) : neg34 (m*q) = neg34 m/(q:ℝ)^((3:ℝ)/4) := by
    unfold neg34
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),div_mul_eq_div_div]
  rw [h1]
  simp_rw [h2]
  rw [← sum_div]
  have h3 : ((Z/q:ℕ):ℝ) ≤ (Z:ℝ)/(q:ℝ) := by
    exact Nat.cast_div_le
  refine (div_le_div_of_nonneg_right ((neg34_sum _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h3 (by norm_num)) (by norm_num))) (by positivity)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),←mul_div_assoc]
  have h4 : (q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((3:ℝ)/4) = (q:ℝ) := by
    rw [←Real.rpow_add (by positivity)]
    norm_num
  calc
    _ = 4*(Z:ℝ)^((1:ℝ)/4)/((q:ℝ)^((1:ℝ)/4)*(q:ℝ)^((3:ℝ)/4)) := (div_mul_eq_div_div _ _ _).symm
    _ = _ := by rw [h4]


def badBound (N l j : ℕ) := 4*(N:ℝ)^((27:ℝ)/104)*((l:ℝ)*j)^4

def resonantSet (N l j : ℕ) :=
  (Icc 1 ⌊badBound N l j⌋₊).filter fun k : ℕ => l*j^2 ∣ k

theorem resonant_row (N : ℕ) {l j : ℕ} (hl : 0 < l) (hj : 0 < j) :
    (∑ k ∈ resonantSet N l j, neg34 k) ≤
      8*(N:ℝ)^((27:ℝ)/416)*(1/(j:ℝ)) := by
  have hb : 0 ≤ badBound N l j := by unfold badBound;positivity
  refine (dilation_row (q:=l*j^2) (by positivity) ⌊badBound N l j⌋₊).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hb) (by norm_num))
    (by norm_num)) (by positivity)).trans ?_
  have h4 : (4:ℝ)^((1:ℝ)/4) ≤ 2 := by
    refine (Real.rpow_le_rpow (by norm_num) (by norm_num : (4:ℝ) ≤ 2^4)
      (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul (by norm_num)]
    norm_num
  have hm : badBound N l j ^ ((1:ℝ)/4) =
      (4:ℝ)^((1:ℝ)/4) * (N:ℝ)^((27:ℝ)/416)*((l:ℝ)*j) := by
    unfold badBound
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num)
      (by positivity),← Real.rpow_mul (by positivity),← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [hm,Nat.cast_mul,Nat.cast_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity))
      (by positivity)) (by norm_num)) (by positivity)).trans_eq ?_
  field_simp
  ring

open scoped Classical in
def siftedRange (N : ℕ) :=
  (rootRange N).filter fun k : ℕ =>
    ∀ l ∈ N.divisors, ∀ j ∈ (Icc 1 (4*N) : Finset ℕ), k ∉ resonantSet N l j

theorem mem_sifted_iff {N k : ℕ} : k ∈ siftedRange N ↔
    k ∈ rootRange N ∧ ∀ l ∈ N.divisors, ∀ j ∈ Icc 1 (4*N), k ∉ resonantSet N l j := by
  simp only [siftedRange,mem_filter]

theorem resonant_sum {N : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ rootRange N \ siftedRange N, neg34 k) ≤
      (N.divisors.card:ℝ)*(8*(N:ℝ)^((27:ℝ)/416)*(1+Real.log (4*N))) := by
  let S := rootRange N \ siftedRange N
  let F := fun l j k : ℕ => if k ∈ resonantSet N l j then neg34 k else 0
  have hf (l j k : ℕ) : 0 ≤ F l j k := by
    unfold F;split <;> first | exact neg34_nn _ | exact le_rfl
  have hd (k : ℕ) (hk : k ∈ S) :
      ∃ l ∈ N.divisors, ∃ j ∈ Icc 1 (4*N), k ∈ resonantSet N l j := by
    obtain ⟨hr,hp⟩ := mem_sdiff.mp hk
    by_contra! h
    exact hp (mem_sifted_iff.mpr ⟨hr,h⟩)
  calc
    _ ≤ ∑ k ∈ S, ∑ l ∈ N.divisors, ∑ j ∈ Icc 1 (4*N), F l j k := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨l,hl,j,hj,h⟩ := hd k hk
      calc
        _ = F l j k := (ite_eq_left h).symm
        _ ≤ ∑ i ∈ Icc 1 (4*N), F l i k :=
          single_le_sum (f:=fun i => F l i k) (fun i _ => hf _ _ _) hj
        _ ≤ _ := single_le_sum (f:=fun r => ∑ i ∈ Icc 1 (4*N), F r i k)
          (fun r _ => sum_nonneg fun i _ => hf _ _ _) hl
    _ ≤ ∑ _l ∈ N.divisors, 8*(N:ℝ)^((27:ℝ)/416)*(1+Real.log (4*N)) := by
      rw [sum_comm]
      refine sum_le_sum fun l hl => ?_
      rw [sum_comm]
      have h : ∑ j ∈ Icc 1 (4*N), 1/(j:ℝ) ≤ 1+Real.log (4*N) := by
        simpa using sum_Icc_inv_le (4*N) (by omega)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      unfold F
      rw [← sum_filter]
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => neg34_nn k)).trans
        (resonant_row N (Nat.pos_of_mem_divisors hl) (mem_Icc.mp hj).1)
      exact fun k hk => (mem_filter.mp hk).2
    _ = _ := by simp [nsmul_eq_mul]


def siftedRoot (s : Sector) (N : ℕ) : ℝ :=
  (∑ k ∈ siftedRange N, radBase s N k * radCoeff s N N.sqrt k).im

def siftedCircle (N : ℕ) : ℝ :=
  -4*(siftedRoot 1 N - siftedRoot 3 N + siftedRoot 4 N - siftedRoot 2 N)
def siftedDivisor (N : ℕ) : ℝ := -2*siftedRoot 0 N
def siftedBoth (N : ℕ) : ℝ := max |siftedCircle N| |siftedDivisor N|

theorem sifted_total_error {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → ∀ s : Sector,
      |rootTotal s N-siftedRoot s N| ≤ B*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨C,hC,hc⟩ := divisor_subpower hd
  have hC0 : 0 < C := by linarith
  let D := C*4^δ
  have hD : 0 < D := by unfold D;positivity
  refine ⟨96*D*C*(4+1/δ),by positivity,fun N hN s => ?_⟩
  have hx : (0:ℝ)<N := by positivity
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : siftedRange N ⊆ rootRange N := fun _ h => (mem_sifted_iff.mp h).1
  let f := fun k : ℕ => radBase s N k * radCoeff s N N.sqrt k
  let T := rootRange N \ siftedRange N
  have heq : rootTotal s N-siftedRoot s N = (∑ k ∈ T, f k).im := by
    rw [rootTotal_radical s hN,siftedRoot,← Complex.sub_im]
    exact congrArg Complex.im (sum_sdiff_eq_sub hs).symm
  rw [heq]
  refine (Complex.abs_im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ k ∈ T, (12*(N:ℝ)^((1:ℝ)/4)*(D*(N:ℝ)^δ))*neg34 k := by
      refine sum_le_sum fun k hk => ?_
      have hz : (k:ℝ) ≤ 4*(N:ℝ)^((77:ℝ)/208) :=
        (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hk).1).1).2).trans
          (Nat.floor_le (by positivity))
      have h4 := hz.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le
        hn (by norm_num : (77:ℝ)/208 ≤ 1)) (by norm_num))
      have h5 : ‖radCoeff s N N.sqrt k‖ ≤ D*(N:ℝ)^δ := by
        refine (radCoeff_norm s N _ _).trans ((hc k).trans ?_)
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h4 hd.le) hC0.le).trans_eq ?_
        rw [Real.mul_rpow (by norm_num) hx.le]
        unfold D;ring
      unfold f
      rw [norm_mul]
      refine (mul_le_mul (radBase_le s N k) h5 (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold neg34;ring
    _ ≤ _ := by
      rw [←mul_sum]
      have hlog : 1+Real.log (4*(N:ℝ)) ≤ (4+1/δ)*(N:ℝ)^δ := by
        rw [Real.log_mul (by norm_num) hx.ne',add_mul,one_div,inv_mul_eq_div]
        have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
        linarith only [h4, Real.one_le_rpow hn hd.le,Real.log_le_rpow_div hx.le hd]
      have hmass := (resonant_sum hN).trans
        (mul_le_mul (hc N) (mul_le_mul_of_nonneg_left hlog (by positivity))
          (by have h := Real.log_nonneg (by linarith : 1 ≤ 4*(N:ℝ));positivity) (by positivity))
      refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_
      have heq : (N:ℝ)^(((131:ℝ)/416)+ε) = (N:ℝ)^((1:ℝ)/4)*(N:ℝ)^((27:ℝ)/416)*
          (N:ℝ)^δ*(N:ℝ)^δ*(N:ℝ)^δ := by
        simp only [← Real.rpow_add hx]
        congr 1;unfold δ;ring
      rw [heq]
      ring

theorem sifted_error_eps {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      |bothErrors N-siftedBoth N| ≤ B*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  obtain ⟨C,hC,hc⟩ := root_error_eps he
  obtain ⟨D,hD,hd⟩ := sifted_total_error he
  refine ⟨C+16*D,by positivity,fun N hN => ?_⟩
  rw [add_mul]
  refine (abs_sub_le _ (bothRoots N) _).trans (add_le_add (hc N hN) ?_)
  let V := (N:ℝ)^(((131:ℝ)/416)+ε)
  have h0 := abs_le.mp (hd N hN 0)
  have h1 := abs_le.mp (hd N hN 1)
  have h2 := abs_le.mp (hd N hN 2)
  have h3 := abs_le.mp (hd N hN 3)
  have h4 := abs_le.mp (hd N hN 4)
  have hR : |circleRoot N-siftedCircle N| ≤ 16*D*V := by
    unfold circleRoot siftedCircle V
    rw [abs_le];constructor <;> linarith
  have hS : |divisorRoot N-siftedDivisor N| ≤ 16*D*V := by
    unfold divisorRoot siftedDivisor V
    rw [abs_le];constructor <;> linarith
  have hr := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hR)
  have hs := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hS)
  change |bothRoots N-siftedBoth N| ≤ 16*D*V
  unfold bothRoots siftedBoth
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,add_max]
    exact max_le (le_trans (by linarith only [hr.1]) (le_max_left _ _))
      (le_trans (by linarith only [hs.1]) (le_max_right _ _))
  · rw [sub_le_iff_le_add,add_max]
    exact max_le (le_trans (by linarith only [hr.2]) (le_max_left _ _))
      (le_trans (by linarith only [hs.2]) (le_max_right _ _))

def SiftedGridControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 23/1248 → ∃ C : ℝ, 0 < C ∧
    ∀ k X : ℕ, X = 2^k → 16 ≤ X → ∀ j ∈ hotGrid X,
      siftedBoth (j*mesh X) ≤ C*((j*mesh X:ℕ):ℝ)^(((131:ℝ)/416)+ε)

theorem frozen_iff_sifted_grid : Frozen ↔ SiftedGridControl := by
  rw [frozen_iff_hotGridControl]
  constructor
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := sifted_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hN : 2 ≤ j*mesh X := by omega
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ hN)).1]
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    obtain ⟨B,hB,hb⟩ := sifted_error_eps he
    refine ⟨C+B,by positivity,fun k X hx hX j hj => ?_⟩
    have hlo := (mem_filter.mp hj).2.1
    have hN : 2 ≤ j*mesh X := by omega
    linarith only [hc k X hx hX j hj,(abs_le.mp (hb _ hN)).2]



theorem sifted_bounds {N k : ℕ} (hN : 2 ≤ N) (hk : k ∈ siftedRange N) :
    0 < k ∧ k ≤ 4*N ∧ (k:ℝ) ≤ 4*(N:ℝ)^((77:ℝ)/208) := by
  have ht := mem_Icc.mp (mem_filter.mp (mem_sifted_iff.mp hk).1).1
  have hhi : (k:ℝ) ≤ 4*(N:ℝ)^((77:ℝ)/208) :=
    (Nat.cast_le.mpr ht.2).trans (Nat.floor_le (by positivity))
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨ht.1,?_,hhi⟩
  exact_mod_cast hhi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le
    hx (by norm_num : (77:ℝ)/208 ≤ 1)) (by norm_num))

theorem sifted_constraint {N k l j : ℕ} (hN : 2 ≤ N) (hk : k ∈ siftedRange N)
    (hl : l ∣ N) (hd : l*j^2 ∣ k) :
    4*(N:ℝ)^((27:ℝ)/104)*((l:ℝ)*j)^4 < k ∧
      (l:ℝ)*j < (N:ℝ)^((23:ℝ)/832) := by
  obtain ⟨hk0,hk4,hhi⟩ := sifted_bounds hN hk
  have hj : 0 < j := by
    by_contra! h
    have h0 : j=0 := by omega
    rw [h0] at hd
    simp at hd
    omega
  have hjk : j ≤ k := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) j).trans
    (Nat.le_of_dvd hk0 (dvd_trans (dvd_mul_left _ _) hd))
  have hh := (mem_sifted_iff.mp hk).2 l (Nat.mem_divisors.mpr ⟨hl,by omega⟩) j
    (mem_Icc.mpr ⟨hj,hjk.trans hk4⟩)
  have hlo : badBound N l j < k := by
    by_contra! h
    exact hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0,Nat.le_floor h⟩,hd⟩)
  refine ⟨hlo,?_⟩
  have hx : (0:ℝ) < N := by positivity
  have he : 4*(N:ℝ)^((27:ℝ)/104)*((N:ℝ)^((23:ℝ)/832))^4 =
      4*(N:ℝ)^((77:ℝ)/208) := by
    rw [←Real.rpow_mul_natCast hx.le,mul_assoc,←Real.rpow_add hx]
    norm_num
  by_contra! h
  rw [← he] at hhi
  exact (not_lt_of_ge (hhi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 4) (by positivity)))) hlo

theorem sifted_gcd {N k : ℕ} (hN : 2 ≤ N) (hk : k ∈ siftedRange N) :
    (Nat.gcd N k:ℝ) < (N:ℝ)^((23:ℝ)/832) := by
  simpa using (sifted_constraint (j:=1) hN hk (Nat.gcd_dvd_left N k)
    (by simpa using Nat.gcd_dvd_right N k)).2

theorem sifted_squarefree_kernel {N k j d : ℕ} (hN : 2 ≤ N)
    (hk : k ∈ siftedRange N) (he : j^2*d=k) :
    4*(N:ℝ)^((27:ℝ)/104)*(Nat.gcd N d:ℝ)^3*(j:ℝ)^2 < (d/Nat.gcd N d:ℕ) := by
  let g := Nat.gcd N d
  have hg : g ∣ d := Nat.gcd_dvd_right N d
  have hd : g*j^2 ∣ k := by
    rw [←he,mul_comm g]
    exact mul_dvd_mul_left _ hg
  have hh := (sifted_constraint hN hk (Nat.gcd_dvd_left N d) hd).1
  have hk0 : (0:ℝ)<k := by exact_mod_cast (sifted_bounds hN hk).1
  have heq : (k:ℝ) = (g:ℝ)*(j:ℝ)^2*((d/g:ℕ):ℝ) := by
    exact_mod_cast (show k = g*j^2*(d/g) from
      he.symm.trans (by rw [mul_comm g,mul_assoc,Nat.mul_div_cancel' hg]))
  have hg0 : 0 < g := Nat.pos_of_mem_divisors
    (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left N d,by omega⟩)
  have hj : 0 < j := by
    by_contra! h
    rw [show j=0 by omega] at heq
    simp at heq
    simp [heq] at hk0
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (g:ℝ)*(j:ℝ)^2)
  rw [←heq]
  refine lt_of_eq_of_lt ?_ hh
  unfold g;ring

theorem sifted_not_square {N k : ℕ} (hN : 2 ≤ N) (hk : k ∈ siftedRange N) :
    ¬ IsSquare (N*k) := by
  intro hs
  obtain ⟨j,d,he,hd⟩ := exists_sq_mul_squarefree k
  have hk0 := (sifted_bounds hN hk).1
  have hj : j ≠ 0 := by intro h;rw [h] at he;simp at he;omega
  have hf : IsSquare (d*N) := IsSquare.of_mul_right (pow_ne_zero 2 hj)
    (by rw [← he] at hs;simpa only [mul_comm,mul_left_comm,mul_assoc] using hs)
    ⟨j,pow_two j⟩
  have hl : d ∣ N := hd.dvd_of_isSquare_mul hf
  have hc := (sifted_constraint (l:=d) (j:=j) hN hk hl (by rw [mul_comm,he])).1
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (Nat.pos_of_mem_divisors
    (Nat.mem_divisors.mpr ⟨hl,by omega⟩))
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  rw [← he,Nat.cast_mul,Nat.cast_pow] at hc
  apply not_le.mpr hc
  calc
    _ ≤ (j:ℝ)^4*(d:ℝ)^4 :=
      mul_le_mul (pow_le_pow_right₀ hj1 (by decide)) (le_self_pow₀ hd1 (by decide))
        (by positivity) (by positivity)
    _ = ((d:ℝ)*j)^4 := by ring
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (Real.one_le_rpow hx (by norm_num)))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
