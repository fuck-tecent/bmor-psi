import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.RadialBound
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.FirstHit

open scoped BigOperators Topology
open MeasureTheory Filter Set Finset Polynomial DualSmale GoldbachFirsthit

namespace GoldbachGrunsky

/-- Explicit two-sided half-disc parameter estimate of Goel, expanded paper, Lemma 8.2. -/
theorem halfDisc_parameter {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    let q := (1 - Real.sqrt (ratPosSigma x)) / (1 + Real.sqrt (ratPosSigma x))
    x/6 ≤ q ∧ q ≤ 7*x/25 := by
  let a := x^2 * (4 - 3*x^2)
  let b := x * (8 - 3*x^2 - 4*x)
  let c := 8 - 7*x^2
  let D := 8*x^2
  have hx2 : x^2 < 1 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have hbase : 0 < 8-3*x^2 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : 0 < a := mul_pos (sq_pos_of_pos hx) (by linarith)
  have hab : a < b := by
    have he : b - a = x*(8-3*x^2)*(1-x) := by dsimp [a,b]; ring
    linarith [mul_pos (mul_pos hx hbase) (sub_pos.mpr hx1)]
  have hbc : b < c := by
    have he : c-b = (8-3*x^2)*(1-x) := by dsimp [b,c]; ring
    linarith [mul_pos hbase (sub_pos.mpr hx1)]
  have hb := lt_trans ha hab
  have hc := lt_trans hb hbc
  have hmul : 0 < c^2-a*b := by
    nlinarith [mul_lt_mul_of_pos_right (hab.trans hbc) hb,
    mul_lt_mul_of_pos_left hbc hc]
  have hadd : 0 < b+a := add_pos hb ha
  have ht : ratPosLowerT x = a/D := by
    unfold ratPosLowerT ratPosS ratPosA a D
    field_simp
    ring
  have hw : ratPosW x = b/D := by
    unfold ratPosW ratPosS ratPosA b D
    field_simp
    ring
  have hT : ratPosUpperT x = c/D := by
    unfold ratPosUpperT ratPosS ratPosA c D
    field_simp
    ring
  let N := (b-a)*(c^2+a*b)
  let S := (b+a)*(c^2-a*b)
  have hS : 0 < S := mul_pos hadd hmul
  have hs : ratPosSigma x = N/S := by
    rw [ratPosSigma, hw, ht, hT, ← sub_div, ← add_div, div_div_div_cancel_right₀ hD.ne']
    have hmulD : a/D*(b/D) = (a*b)/D^2 := by rw [div_mul_div_comm, sq]
    rw [div_pow, hmulD, ← add_div, ← sub_div, div_div_div_cancel_right₀ (sq_pos_of_pos hD).ne']
    exact div_mul_div_comm _ _ _ _
  have hm : 0 ≤ 1-x := by linarith
  let L := 2400*(1-x)^7 + 8000*x*(1-x)^6 + 10532*x^2*(1-x)^5 + 24992*x^3*(1-x)^4 +
    52305*x^4*(1-x)^3 + 37772*x^5*(1-x)^2 + 2870*x^6*(1-x) + 52*x^7
  let H := 384*(1-x)^7 + 3456*x*(1-x)^6 + 11216*x^2*(1-x)^5 + 16848*x^3*(1-x)^4 +
    12068*x^4*(1-x)^3 + 3824*x^5*(1-x)^2 + 585*x^6*(1-x) + 26*x^7
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hi : N*(6+x)^2 ≤ (6-x)^2*S := by
    have he : (6-x)^2*S - N*(6+x)^2 = 2*x^2*(1-x)*(8-3*x^2)*H := by
      dsimp [N,S,a,b,c,H]; ring
    linarith [show 0 ≤ 2*x^2*(1-x)*(8-3*x^2)*H by positivity]
  have lo : (25-7*x)^2*S ≤ N*(25+7*x)^2 := by
    have he : N*(25+7*x)^2 - (25-7*x)^2*S = 2*x^2*(1-x)*(8-3*x^2)*L := by
      dsimp [N,S,a,b,c,L]; ring
    linarith [show 0 ≤ 2*x^2*(1-x)*(8-3*x^2)*L by positivity]
  have hσ := (DualSmale.Proofs.lemma_2_5_rat_pos x hx hx1).1
  let z := Real.sqrt (ratPosSigma x)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 * S = N := by
    dsimp [z]; rw [Real.sq_sqrt hσ.le,hs,div_mul_cancel₀ _ hS.ne']
  rw [← hz2] at hi lo
  have hi' : (z*(6+x))^2 ≤ (6-x)^2 := by
    apply (mul_le_mul_iff_of_pos_right hS).mp
    convert hi using 1; ring
  have lo' : (25-7*x)^2 ≤ (z*(25+7*x))^2 := by
    apply (mul_le_mul_iff_of_pos_right hS).mp
    convert lo using 1; ring
  have h1 : z*(6+x) ≤ 6-x := (sq_le_sq₀ (by positivity) (by linarith)).mp hi'
  have h2 : 25-7*x ≤ z*(25+7*x) := (sq_le_sq₀ (by linarith) (by positivity)).mp lo'
  change x/6 ≤ (1-z)/(1+z) ∧ (1-z)/(1+z) ≤ 7*x/25
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith

/-- The exponent 4/5 in the sharp multiplicity-four product bound gives precisely
the height gain needed for the ramified energy estimate. Here v is the tenth root of sigma. -/
theorem ramified_height_gain {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    let q := (1-v^5)/(1+v^5)
    8*q/(5+3*q^2) ≤ (1-v^8)/(1+v^8) := by
  dsimp only
  have hm : 0 ≤ 1-v := by linarith
  have h5 : 0 < 1+v^5 := by positivity
  have h8 : 0 < 1+v^8 := by positivity
  apply (div_le_div_iff₀ (by positivity) h8).mpr
  rw [div_pow]
  field_simp
  have hp : 0 ≤ 4*v^5*(1-v)^3*(v+1)*(v^4+2*v^3+4*v^2+2*v+1) := by positivity
  nlinarith only [hp]

theorem ramified_layer_constant {r v : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hv : 0 < v) (hv1 : v < 1) (he : v^10 = ratPosSigma r) :
    (96/125)*(1-r^2)/(1+(147/3125)*r^2) <
      ratPosH r * (1-r^2) * ((1-v^8)/(1+v^8)) := by
  let q := (1-v^5)/(1+v^5)
  have hroot : Real.sqrt (ratPosSigma r) = v^5 := by
    rw [← he, show v^10=(v^5)^2 by ring,Real.sqrt_sq (by positivity)]
  obtain ⟨_,_,hH, hrat⟩ := DualSmale.Proofs.lemma_2_5_rat_pos r hr hr1
  rw [hroot] at hrat
  change 12/25 < ratPosH r*q at hrat
  obtain ⟨hqlo,hqup⟩ := halfDisc_parameter hr hr1
  rw [hroot] at hqlo hqup
  change r/6 ≤ q at hqlo
  change q ≤ 7*r/25 at hqup
  have hq : 0 ≤ q := by linarith
  have hq2 := (sq_le_sq₀ hq (by positivity)).mpr hqup
  have h1 : 0 < 1-r^2 := by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  let D := 5+(147/625)*r^2
  have hD : 0 < D := by unfold D; positivity
  have hden : 5+3*q^2 ≤ D := by dsimp [D]; nlinarith
  calc
    _ = ((12/25)*(1-r^2))*(8/D) := by dsimp [D]; field_simp; ring
    _ < ((ratPosH r*q)*(1-r^2))*(8/D) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hrat h1) (by positivity)
    _ ≤ ((ratPosH r*q)*(1-r^2))*(8/(5+3*q^2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (mul_nonneg (mul_nonneg (by linarith) hq) h1.le)
    _ = (ratPosH r*(1-r^2))*(8*q/(5+3*q^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ramified_height_gain hv hv1)
      (mul_nonneg (by linarith) h1.le)

/-- The part of the layer argument that uses the improved product exponent. -/
theorem ramified_height_sum {ι : Type*} (S : Finset ι) (u x : ι → ℝ) {X v : ℝ}
    (hX : 0 < X) (hv : 0 < v) (hv1 : v < 1)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, 0 ≤ u i)
    (hsp : ∀ i ∈ S, |X-x i|/(X+x i) ≤ u i) (hp : (∏ i ∈ S, u i) ≤ v^8) :
    X*((1-v^8)/(1+v^8)) ≤ ∑ i ∈ S, x i := by
  have he : Real.sqrt ((v^8)^2) = v^8 := Real.sqrt_sq (by positivity)
  have h8 : v^8 < 1 := pow_lt_one₀ hv.le hv1 (by norm_num)
  have h16 : (v^8)^2 < 1 := pow_lt_one₀ (by positivity) h8 (by norm_num)
  have H := DualSmale.Proofs.height_sum_of_blaschke_product S u x X ((v^8)^2) hX
    (by positivity) h16 hx hu hsp (by simpa only [he] using hp)
  rwa [he] at H

open scoped Classical in
/-- The geometric data are those of the accepted first-hit decomposition.
Only the product estimate is upgraded, from a square root to a 4/5 power. -/
theorem local_ramified_mass {P : ℂ[X]} {A c : ℂ} {d : ℕ} (hd : 0 < d) (hdeg : P.natDegree = d)
    {r v : ℝ} (hr : 0 < r) (hr1 : r < 1) (hv : 0 < v) (hv1 : v < 1)
    (he : v^10 = ratPosSigma r) {m : ℕ} (pts : Fin m → ℂ) (u x : Fin m → ℝ) (X : ℝ)
    (hpts : ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
      (criticalCopies P).filter (fun z => z ∈ layerDomain P A c (r^2)))
    (hX : 0 < X) (hJ : comparisonJReal (ratPosLowerT r) (ratPosW r) ≤ X)
    (hx : ∀ j, 0 < x j) (hu : ∀ j, 0 ≤ u j)
    (hsp : ∀ j, |X-x j|/(X+x j) ≤ u j) (hp : (∏ j, u j) ≤ v^8)
    (hk : ∀ j, 2*x j/((d:ℝ)*(ratPosS r)^2) ≤ ‖A‖^2/‖pts j‖^2) :
    (96/125)*(1-r^2)/(1+(147/3125)*r^2) < layerMassM P A c (r^2) := by
  classical
  have H := ramified_layer_constant hr hr1 hv hv1 he
  have hden : 0 < ratPosS r := by dsimp [ratPosS,ratPosA]; nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hnj : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hz : 0 < 1-r^2 := by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hfrac : 0 ≤ (1-v^8)/(1+v^8) :=
    div_nonneg (sub_nonneg.mpr (pow_lt_one₀ hv.le hv1 (by norm_num : (8:ℕ) ≠ 0)).le) (by positivity)
  have hsum := ramified_height_sum univ u x hX hv hv1 (fun j _ => hx j) (fun j _ => hu j)
    (fun j _ => hsp j) hp
  have hJid := (DualSmale.Proofs.thm_1_3_comparisonJ_identities r hr hr1).2.2
  have hcoef : ratPosH r * (1-r^2) = (2/(ratPosS r)^2)*comparisonJReal (ratPosLowerT r) (ratPosW r) := by
    rw [← hJid]; field_simp
  rw [hcoef,mul_assoc] at H
  refine H.trans_le ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hJ hfrac).trans hsum) (by positivity)).trans ?_)
  let w := fun z : ℂ => ‖A‖^2/‖z‖^2
  have hkernel : (2/(ratPosS r)^2)*∑ j, x j ≤ (d:ℝ)*∑ j, w (pts j) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j _
    have hj := mul_le_mul_of_nonneg_left (hk j) hnj.le
    convert hj using 1
    field_simp
  refine hkernel.trans ?_
  unfold layerMassM
  rw [hdeg]
  apply mul_le_mul_of_nonneg_left _ hnj.le
  obtain ⟨K,hK⟩ := Multiset.le_iff_exists_add.mp hpts
  rw [hK,Multiset.map_add,Multiset.sum_add,Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn]
  apply le_add_of_nonneg_right
  apply Multiset.sum_nonneg
  intro t ht
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ht
  positivity

/-- A lower profile need only hold in the band where it is integrated. -/
theorem profile_energy {ι : Type*} [Fintype ι] (u w : ι → ℝ)
    (hu : ∀ j, u j ∈ Icc (0:ℝ) 1) (hw : ∀ j, 0 ≤ w j)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (F g : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g)
    (hprofile : ∀ h ∈ Ioo a b, g h < 2*h * ∑ j, if h ≤ u j then w j else 0) :
    F b - F a < ∑ j, w j * (u j)^2 := by
  classical
  let G (j : ι) := (Iic (u j)).indicator (fun t : ℝ => w j*(2*t))
  have hG (j : ι) (c e : ℝ) : IntervalIntegrable (G j) volume c e :=
    (intervalIntegrable_iff.mpr (((show Continuous (fun t : ℝ => w j*(2*t)) by fun_prop).intervalIntegrable c e).def'.indicator measurableSet_Iic))
  let S (t : ℝ) := ∑ j, G j t
  have hS (c e : ℝ) : IntervalIntegrable S volume c e := by
    convert IntervalIntegrable.sum univ (fun j _ => hG j c e) using 1
    funext t
    exact (map_sum (Pi.evalAddMonoidHom (fun _ : ℝ => ℝ) t) G univ).symm
  have hS_eq (t : ℝ) : S t = 2*t * ∑ j, if t ≤ u j then w j else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : t ≤ u j <;> simp [G,h,mul_comm]
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on ((hS a b).sub (hg.intervalIntegrable a b))
    (fun t ht => show 0 < S t - g t from sub_pos.mpr ((hprofile t ht).trans_eq (hS_eq t).symm)) hab
  rw [intervalIntegral.integral_sub (hS a b) (hg.intervalIntegrable a b), sub_pos,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hg.intervalIntegrable a b)] at hpos
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] S := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    change 0 ≤ S t
    rw [hS_eq]
    exact mul_nonneg (by linarith [ht.1]) (sum_nonneg fun j _ => ite_nonneg (hw j) le_rfl)
  have hmono := intervalIntegral.integral_mono_interval ha hab.le hb hnon (hS 0 1)
  refine hpos.trans_le (hmono.trans_eq ?_)
  dsimp only [S]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hG j 0 1)]
  apply sum_congr rfl
  intro j _
  change (∫ h in (0:ℝ)..1, ({h | h ≤ u j} : Set ℝ).indicator (fun t => w j*(2*t)) h) = _
  rw [intervalIntegral.integral_indicator (hu j),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id]
  ring

/-- The tangent at one half preserves the exact weighted mean of the ramified profile. -/
theorem ramified_energy {ι : Type*} [Fintype ι] (u w : ι → ℝ)
    (hu : ∀ j, u j ∈ Icc (0:ℝ) 1) (hw : ∀ j, 0 ≤ w j)
    (hprofile : ∀ h ∈ Ioo (0:ℝ) 1, (96/125)*(1-h)/(1+(147/3125)*h) <
      ∑ j, if h ≤ u j then w j else 0) :
    (1600:ℝ)/6397 < ∑ j, w j * (u j)^2 := by
  let c : ℝ := 147/3125
  let k : ℝ := (96/125)/(1+c/2)^2
  let F (h : ℝ) := k*((1+c)*h^2 - (2/3)*(1+2*c)*h^3 + (c/2)*h^4)
  let g (h : ℝ) := k*(2*h*(1-h)*(1+c-c*h))
  have hF (x : ℝ) : HasDerivAt F (g x) x := by
    unfold F g
    convert (HasDerivAt.const_mul k ((((hasDerivAt_pow 2 x).const_mul (1+c)).sub
      ((hasDerivAt_pow 3 x).const_mul ((2/3)*(1+2*c)))).add
      ((hasDerivAt_pow 4 x).const_mul (c/2)))) using 1; ring
  have H := profile_energy u w hu hw (a:=0) (b:=1) (by norm_num) (by norm_num) (by norm_num)
    F g hF (by dsimp [g]; fun_prop) (fun h hh => by
      apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left (hprofile h hh) (by linarith [hh.1] : 0 < 2*h))
      have hlo : 0 ≤ h*(1-h) := mul_nonneg hh.1.le (by linarith [hh.2])
      have hs : 0 ≤ h*(1-h)*(h-1/2)^2 := mul_nonneg hlo (sq_nonneg _)
      dsimp [g,k,c]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by linarith [hh.1])).mpr
      nlinarith)
  norm_num [F,k,c] at H
  exact H

/-- The restricted integration band in the effective large-degree proof retains 1971/2000. -/
theorem large_degree_energy {ι : Type*} [Fintype ι] (u w : ι → ℝ)
    (hu : ∀ j, u j ∈ Icc (0:ℝ) 1) (hw : ∀ j, 0 ≤ w j)
    (hprofile : ∀ h ∈ Ioo (1/20:ℝ) (19/20),
      (576/625)*(1-h) < ∑ j, if h ≤ u j then w j else 0) :
    (378432:ℝ)/1250000 < ∑ j, w j * (u j)^2 := by
  let F (h : ℝ) := (576/625)*(h^2-(2/3)*h^3)
  let g (h : ℝ) := 2*h*((576/625)*(1-h))
  have hF (x : ℝ) : HasDerivAt F (g x) x := by
    dsimp [F,g]
    convert (HasDerivAt.const_mul (576/625 : ℝ) ((hasDerivAt_pow 2 x).sub
      ((hasDerivAt_pow 3 x).const_mul (2/3)))) using 1; ring
  have H := profile_energy u w hu hw (a:=1/20) (b:=19/20) (by norm_num) (by norm_num) (by norm_num)
    F g hF (by dsimp [g]; fun_prop) (fun h hh => mul_lt_mul_of_pos_left (hprofile h hh)
      (by linarith [hh.1]))
  norm_num [F] at H ⊢
  exact H

noncomputable section

/-- The height cutoff retains the individual critical value, including zero. -/
def height {n : ℕ} (ζ : Fin n → ℂ) (ρ : ℝ) (j : Fin n) : ℝ :=
  min 1 (‖(criticalPolynomial ζ).eval (ζ j)‖/ρ)

def weight {n : ℕ} (ζ : Fin n → ℂ) (ρ : ℝ) (j : Fin n) : ℝ :=
  (n+1:ℕ)*(ρ/‖ζ j‖)^2

theorem height_mem {n : ℕ} (ζ : Fin n → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (j : Fin n) :
    height ζ ρ j ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (norm_nonneg _) hρ.le), min_le_left _ _⟩

theorem score_energy {n : ℕ} (ζ : Fin n → ℂ) (hz : ∀ j, ζ j ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ j, weight ζ ρ j*(height ζ ρ j)^2 ≤
      (∑ j, ‖criticalQuotient n (fun l => ζ j/ζ l)‖^2) / (n+1:ℕ) := by
  rw [sum_div]
  apply sum_le_sum
  intro j _
  have hnorm := norm_pos_iff.mpr (hz j)
  have hd : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hw : 0 ≤ weight ζ ρ j := by unfold weight; positivity
  have hle := (sq_le_sq₀ (height_mem ζ hρ j).1 (div_nonneg (norm_nonneg _) hρ.le)).mpr
    (min_le_right 1 (‖(criticalPolynomial ζ).eval (ζ j)‖/ρ))
  refine (mul_le_mul_of_nonneg_left hle hw).trans_eq ?_
  rw [criticalPolynomial_eval_quotient, norm_mul, norm_div, Complex.norm_natCast]
  unfold weight
  field_simp

/-- A lower bound for the integrated profile transfers directly to a frozen witness. -/
theorem witness_of_energy {n : ℕ} (ζ : Fin n → ℂ) (hz : ∀ j, ζ j ≠ 0)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    (H : t^2 < ∑ j, weight ζ ρ j*(height ζ ρ j)^2) :
    ∃ j, t < ‖criticalQuotient n (fun l => ζ j/ζ l)‖ := by
  by_contra! h
  have hs := sum_le_sum (s:=univ) (fun j _ => (sq_le_sq₀ (norm_nonneg _) ht).mpr (h j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hd : 0 < ((n+1:ℕ):ℝ) := by positivity
  have H' := (lt_div_iff₀ hd).mp (H.trans_le (score_energy ζ hz hρ))
  rw [Nat.cast_add_one] at H'
  nlinarith [sq_nonneg t]

theorem ramified_of_profile {n : ℕ} (ζ : Fin n → ℂ) (hz : ∀ j, ζ j ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (H : ∀ h ∈ Ioo (0:ℝ) 1, (96/125)*(1-h)/(1+(147/3125)*h)
      < ∑ j, if h ≤ height ζ ρ j then weight ζ ρ j else 0) :
    ∃ j, (1:ℝ)/2 < ‖criticalQuotient n (fun l => ζ j/ζ l)‖ := by
  apply witness_of_energy ζ hz hρ (by norm_num)
  exact lt_trans (by norm_num : ((1:ℝ)/2)^2 < 1600/6397)
    (ramified_energy _ _ (height_mem ζ hρ) (fun j => by unfold weight; positivity) H)

theorem large_degree_of_profile {n : ℕ} (ζ : Fin n → ℂ) (hz : ∀ j, ζ j ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (H : ∀ h ∈ Ioo (1/20:ℝ) (19/20), (576/625)*(1-h)
      < ∑ j, if h ≤ height ζ ρ j then weight ζ ρ j else 0) :
    ∃ j, (11:ℝ)/20 < ‖criticalQuotient n (fun l => ζ j/ζ l)‖ := by
  apply witness_of_energy ζ hz hρ (by norm_num)
  exact lt_trans (by norm_num : ((11:ℝ)/20)^2 < 378432/1250000)
    (large_degree_energy _ _ (height_mem ζ hρ) (fun j => by unfold weight; positivity) H)

end

/-- First-hit local mass gives an unconditional sum of the individual squared quotients. -/
theorem squared_quotient_sum {n : ℕ} (hn : 0 < n) (ζ : Fin n → ℂ) (hz : ∀ j, ζ j ≠ 0) :
    (4:ℝ)/25 * (n+1:ℕ) < ∑ j, ‖criticalQuotient n (fun l => ζ j/ζ l)‖^2 := by
  classical
  let P := criticalPolynomial ζ
  have hP : IsNormalized (n+1) P := by
    refine ⟨criticalPolynomial_degree hn ζ hz, criticalPolynomial_eval_zero ζ, ?_⟩
    simp [P,criticalPolynomial_derivative_eval]
  obtain ⟨f,ρ,A,c,hbr,hs⟩ := DualSmale.Proofs.exists_first_inverse_branch_and_singular_target
    (n+1) (by omega) P hP
  have hρ := hbr.1
  have hA := hs.1
  have hw (j : Fin n) : 0 ≤ weight ζ ρ j := by unfold weight; positivity
  have hE := GoldbachFirsthit.layerCake (height ζ ρ) (weight ζ ρ) (12/25)
    (height_mem ζ hρ) (fun h hh => by
      have hm := DualSmale.Proofs.layerMass_lt (by omega) hP hbr hs hh.1 hh.2
      unfold layerMassM criticalCopies at hm
      rw [hP.1, show P = criticalPolynomial ζ from rfl, criticalPolynomial_roots ζ hz,
        indexed_filter_weight, hA, mul_sum] at hm
      apply hm.trans_le (sum_le_sum fun j _ => ?_)
      by_cases hj : ζ j ∈ layerDomain P A c h
      · have hc := (connectedComponentIn_subset _ _ hj).2
        rw [hA] at hc
        have hhj : h ≤ height ζ ρ j := le_min hh.2.le ((le_div_iff₀ hρ).mpr hc.le)
        simp only [P] at hj
        simp [hj,hhj,weight,div_pow]
      · simp only [P] at hj
        simp only [ite_eq_right hj,mul_zero]
        exact ite_nonneg (hw j) le_rfl)
  have hd : 0 < ((n+1:ℕ):ℝ) := by positivity
  have H := (lt_div_iff₀ hd).mp (hE.trans_le (score_energy ζ hz hρ))
  linarith

/-- When only s copies have nonzero critical value, the degree factor improves from n to s. -/
theorem support_bound {n : ℕ} (hn : 0 < n) (ζ : Fin n → ℂ) (hz : ∀ j, ζ j ≠ 0)
    (t : ℝ) (ht : 0 ≤ t)
    (hc : (univ.filter (fun j => criticalQuotient n (fun l => ζ j/ζ l) ≠ 0)).card * t^2
      ≤ (4:ℝ)/25 * (n+1:ℕ)) :
    ∃ j, t < ‖criticalQuotient n (fun l => ζ j/ζ l)‖ := by
  classical
  by_contra! h
  let Q := fun j : Fin n => criticalQuotient n (fun l => ζ j/ζ l)
  let s := univ.filter fun j => Q j ≠ 0
  have he : ∑ j ∈ s, ‖Q j‖^2 = ∑ j, ‖Q j‖^2 := by
    apply Finset.sum_subset (filter_subset _ _)
    intro j _ hj
    have hq : Q j = 0 := by simpa [s] using hj
    simp [hq]
  have H := squared_quotient_sum hn ζ hz
  change (4:ℝ)/25*(n+1:ℕ) < ∑ j, ‖Q j‖^2 at H
  rw [← he] at H
  have hle := sum_le_sum (s := s) (fun j _ => (sq_le_sq₀ (norm_nonneg (Q j)) ht).mpr (h j))
  simp only [sum_const,nsmul_eq_mul] at hle
  exact (not_lt_of_ge hc) (H.trans_le hle)

/-- The first conjunct of the frozen problem. -/
theorem all_degrees (d : ℕ) (ζ : Fin (d-1) → ℂ) (hd : 2 ≤ d) (hz : ∀ j, ζ j ≠ 0) :
    ∃ k, (2:ℝ)/5 < ‖criticalQuotient (d-1) (fun l => ζ k/ζ l)‖ := by
  classical
  apply support_bound (by omega) ζ hz _ (by norm_num)
  have hh := card_filter_le univ (fun j : Fin (d-1) => criticalQuotient (d-1) (fun l => ζ j/ζ l) ≠ 0)
  rw [card_univ,Fintype.card_fin] at hh
  have h' := Nat.cast_le (α := ℝ).mpr hh
  push_cast
  nlinarith

/-- Scaling and superadditivity of sinh allow nondivisible local multiplicities. -/
private theorem sinh_scale {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) :
    a*Real.sinh t ≤ Real.sinh (a*t) := by
  let F (x : ℝ) := Real.sinh (a*x) - a*Real.sinh x
  have hder (x : ℝ) : HasDerivAt F (Real.cosh (a*x)*a - a*Real.cosh x) x := by
    exact ((Real.hasDerivAt_sinh (a*x)).comp x (by simpa using (hasDerivAt_id x).const_mul a)).sub
      ((Real.hasDerivAt_sinh x).const_mul a)
  have hmon : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    rw [(hder x).deriv]
    have hax : x ≤ a*x := by nlinarith
    have hc := Real.cosh_le_cosh.mpr (show |x| ≤ |a*x| by
      rw [abs_of_nonneg hx0, abs_of_nonneg (le_trans hx0 hax)]; exact hax)
    nlinarith [mul_nonneg (by linarith : 0 ≤ a) (sub_nonneg.mpr hc)]
  have H := hmon (le_rfl : (0:ℝ) ≤ 0) ht ht
  simpa [F,sub_nonneg] using H

private theorem sinh_sum {ι : Type*} (S : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i) :
    ∑ i ∈ S, Real.sinh (v i) ≤ Real.sinh (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hvi := hv i (mem_insert_self _ _)
    have hvS : ∀ j ∈ S, 0 ≤ v j := fun j hj => hv j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,Real.sinh_add]
    calc
      _ ≤ Real.sinh (v i) + Real.sinh (∑ j ∈ S, v j) := add_le_add le_rfl (ih hvS)
      _ ≤ _ := add_le_add (le_mul_of_one_le_right (Real.sinh_nonneg_iff.mpr hvi) (Real.one_le_cosh _))
        (le_mul_of_one_le_left (Real.sinh_nonneg_iff.mpr (sum_nonneg hvS)) (Real.one_le_cosh _))

/-- Logarithmic derivative comparison for a product of Schwarz-Pick factors with
individual multiplicities at least m. No common factor of the multiplicities is required. -/
theorem ramified_log_deriv {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (k : ι → ℕ)
    {m : ℝ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1)
    (hk : ∀ i ∈ S, m ≤ k i) (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) z)
    (h0 : ∀ i ∈ S, f i z ≠ 0) (h1 : ∀ i ∈ S, ‖f i z‖ ≤ 1)
    (hp : ∀ i ∈ S, (1-‖z‖^2)*‖deriv (f i) z‖ ≤ 1-‖f i z‖^2) :
    let C := fun v => ∏ i ∈ S, f i v ^ k i
    (1-‖z‖^2)*‖logDeriv C z‖ ≤ 2*m*Real.sinh ((-Real.log ‖C z‖)/m) := by
  classical
  let u := fun i => -Real.log ‖f i z‖
  have hu (i) (hi : i ∈ S) : 0 ≤ u i := neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (h1 i hi))
  have hzn : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hs (i) (hi : i ∈ S) : (1-‖z‖^2)*‖logDeriv (f i) z‖ ≤ 2*Real.sinh (u i) := by
    have hr := norm_pos_iff.mpr (h0 i hi)
    unfold u
    rw [logDeriv_apply, norm_div, Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log hr, ← mul_div_assoc]
    have h := (div_le_div_iff_of_pos_right hr).mpr (hp i hi)
    convert h using 1; field_simp
  intro C
  have hlog : -Real.log ‖C z‖ / m = ∑ i ∈ S, (k i / m)*u i := by
    dsimp only [C]
    rw [norm_prod,Real.log_prod (fun i hi => norm_ne_zero_iff.mpr (pow_ne_zero _ (h0 i hi))),
      ← sum_neg_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    rw [norm_pow,Real.log_pow]
    dsimp [u]
    ring
  rw [hlog]
  have hder : logDeriv C z = ∑ i ∈ S, (k i : ℂ)*logDeriv (f i) z := by
    dsimp only [C]
    rw [logDeriv_fun_prod (f := fun i v => f i v ^ k i) (fun i hi => pow_ne_zero _ (h0 i hi))
      (fun i hi => (hf i hi).pow (k i))]
    exact sum_congr rfl fun i hi => logDeriv_fun_pow (hf i hi) _
  rw [hder]
  calc
    _ ≤ (1-‖z‖^2)*∑ i ∈ S, ‖(k i:ℂ)*logDeriv (f i) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hzn
    _ ≤ ∑ i ∈ S, 2*m*Real.sinh ((k i / m)*u i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_natCast]
      have hsc := sinh_scale ((one_le_div hm).mpr (hk i hi)) (hu i hi)
      have h1' := mul_le_mul_of_nonneg_left (hs i hi) (show 0 ≤ (k i:ℝ) by positivity)
      have h2' := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2*m by positivity)
      have he : 2*m*((k i / m)*Real.sinh (u i)) = 2*k i*Real.sinh (u i) := by field_simp
      nlinarith only [h1', h2', he]
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sinh_sum S _ (fun i hi => mul_nonneg (div_nonneg (by positivity) hm.le) (hu i hi))

noncomputable section


def diskFactor (a z : ℂ) := (z-a)/(1-star a*z)

private theorem diskFactor_denom {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1-star a*z ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,norm_star] at he
  nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hz.le)]

theorem diskFactor_sq_identity (a z : ℂ) :
    ‖1-star a*z‖^2 - ‖z-a‖^2 = (1-‖z‖^2)*(1-‖a‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im]
  ring

theorem diskFactor_metric {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (diskFactor a) z ∧ ‖diskFactor a z‖ < 1 ∧
      (1-‖z‖^2)*‖deriv (diskFactor a) z‖ = 1-‖diskFactor a z‖^2 := by
  have hden := diskFactor_denom ha hz
  have hd0 : 0 < ‖1-star a*z‖ := norm_pos_iff.mpr hden
  have hnum : 1-star a*a = (((1-‖a‖^2):ℝ):ℂ) := by
    rw [mul_comm (star a), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hd : HasDerivAt (diskFactor a) ((1-star a*a)/(1-star a*z)^2) z := by
    have h1 : HasDerivAt (fun w : ℂ => w-a) 1 z := (hasDerivAt_id z).sub_const a
    have h2 : HasDerivAt (fun w : ℂ => 1 - star a*w) (-star a) z := by
      simpa using (((hasDerivAt_id z).const_mul (star a)).const_sub 1)
    convert h1.div h2 hden using 1 <;> first | rfl | ring
  have ha2 : 0 ≤ 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  have hid := diskFactor_sq_identity a z
  have he : (1-‖z‖^2)*‖deriv (diskFactor a) z‖ = 1-‖diskFactor a z‖^2 := by
    rw [hd.deriv,hnum,norm_div,Complex.norm_real,Real.norm_of_nonneg ha2,norm_pow]
    dsimp only [diskFactor]
    rw [norm_div,div_pow,one_sub_div (sq_pos_of_pos hd0).ne',hid,mul_div_assoc]
  have hds : 0 < ‖deriv (diskFactor a) z‖ := by
    rw [hd.deriv,hnum,norm_div,Complex.norm_real,Real.norm_of_nonneg ha2,norm_pow]
    exact div_pos (by nlinarith [norm_nonneg a]) (sq_pos_of_pos hd0)
  have hff : ‖diskFactor a z‖ < 1 := by
    have H := mul_pos (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z]) hds
    nlinarith [norm_nonneg (diskFactor a z)]
  exact ⟨hd.differentiableAt,hff,he⟩

theorem diskFactor_data {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hne : z ≠ a) :
    DifferentiableAt ℂ (diskFactor a) z ∧ diskFactor a z ≠ 0 ∧ ‖diskFactor a z‖ ≤ 1 ∧
      (1-‖z‖^2)*‖deriv (diskFactor a) z‖ = 1-‖diskFactor a z‖^2 := by
  obtain ⟨hd,hm,he⟩ := diskFactor_metric ha hz
  exact ⟨hd,div_ne_zero (sub_ne_zero.mpr hne) (diskFactor_denom ha hz),hm.le,he⟩

/-- The ramified Schwarz-Pick estimate for the logarithmic derivative, at every
nonzero value of a finite Blaschke product, for arbitrary multiplicities at least m. -/
theorem blaschke_gradient {ι : Type*} (S : Finset ι) (a : ι → ℂ) (k : ι → ℕ)
    {m : ℝ} (hm : 0 < m) (hk : ∀ i ∈ S, m ≤ k i)
    (ha : ∀ i ∈ S, ‖a i‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) (hn : ∀ i ∈ S, z ≠ a i) :
    let C := fun v : ℂ => ∏ i ∈ S, ((v-a i)/(1-star (a i)*v))^(k i)
    (1-‖z‖^2)*‖logDeriv C z‖ ≤ 2*m*Real.sinh ((-Real.log ‖C z‖)/m) := by
  have H (i) (hi : i ∈ S) := diskFactor_data (ha i hi) hz (hn i hi)
  exact ramified_log_deriv S (fun i => diskFactor (a i)) k hm hz hk
    (fun i hi => (H i hi).1) (fun i hi => (H i hi).2.1) (fun i hi => (H i hi).2.2.1)
    (fun i hi => (H i hi).2.2.2.le)
end

/-- The two remaining local analytic estimates, with the exact degree and multiplicity
ranges of the frozen problem. -/
def RamifiedProfile : Prop := ∀ (d : ℕ) (ζ : Fin (d-1) → ℂ), 5 ≤ d →
  (∀ j, ζ j ≠ 0) → (∀ k, 4 ≤ (univ.filter (fun j => ζ j = ζ k)).card) →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ h ∈ Ioo (0:ℝ) 1, (96/125)*(1-h)/(1+(147/3125)*h)
    < ∑ j, if h ≤ height ζ ρ j then weight ζ ρ j else 0

def EffectiveProfile : Prop := ∀ (d : ℕ) (ζ : Fin (d-1) → ℂ), 10^75 ≤ d →
  (∀ j, ζ j ≠ 0) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ h ∈ Ioo (1/20:ℝ) (19/20), (576/625)*(1-h)
    < ∑ j, if h ≤ height ζ ρ j then weight ζ ρ j else 0

theorem frozen_of_profiles (h4 : RamifiedProfile) (hE : EffectiveProfile) : (∀ (d : ℕ) (ζ : Fin (d - 1) → ℂ), 2 ≤ d → (∀ j : Fin (d - 1), ζ j ≠ 0) → ∃ k : Fin (d - 1), (2 : ℝ) / 5 < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖) ∧ (∀ (d : ℕ) (ζ : Fin (d - 1) → ℂ), 5 ≤ d → (∀ j : Fin (d - 1), ζ j ≠ 0) → (∀ k : Fin (d - 1), 4 ≤ (Finset.univ.filter (fun j : Fin (d - 1) => ζ j = ζ k)).card) → ∃ k : Fin (d - 1), (1 : ℝ) / 2 < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖) ∧ (∀ (d : ℕ) (ζ : Fin (d - 1) → ℂ), 10 ^ 75 ≤ d → (∀ j : Fin (d - 1), ζ j ≠ 0) → ∃ k : Fin (d - 1), (11 : ℝ) / 20 < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖) := by
  refine ⟨all_degrees, ?_, ?_⟩
  · intro d ζ hd hz hk
    obtain ⟨ρ,hρ,H⟩ := h4 d ζ hd hz hk
    exact ramified_of_profile ζ hz hρ H
  · intro d ζ hd hz
    obtain ⟨ρ,hρ,H⟩ := hE d ζ hd hz
    exact large_degree_of_profile ζ hz hρ H

noncomputable section

def density (B : ℂ → ℂ) (z : ℂ) := ‖deriv B z‖/(1-‖B z‖^2)

/-- The centred maximum principle for the ratio of disk densities. -/
private theorem centered_maximum {B G : ℂ → ℂ} {z : ℂ}
    (hb : AnalyticAt ℂ B z) (hg : AnalyticAt ℂ G z)
    (hb0 : B z = 0) (hg0 : G z = 0) (hd : deriv B z ≠ 0)
    (hm : IsLocalMax (fun w => density G w / density B w) z) :
    density G z / density B z ≤ 1 := by
  by_contra! h
  have H : ‖deriv B z‖ < ‖deriv G z‖ := by
    simpa [density,hb0,hg0,one_lt_div (norm_pos_iff.mpr hd)] using h
  have hG := hasDerivAt_iff_tendsto_slope.mp hg.differentiableAt.hasDerivAt
  have hB := hasDerivAt_iff_tendsto_slope.mp hb.differentiableAt.hasDerivAt
  have hsep : ∀ᶠ w in 𝓝[≠] z, ‖B w‖ < ‖G w‖ := by
    filter_upwards [hB.norm.eventually_lt hG.norm H,self_mem_nhdsWithin] with w hw hwn
    simp only [slope_def_field,hb0,hg0,sub_zero,norm_div] at hw
    apply (div_lt_div_iff_of_pos_right (norm_pos_iff.mpr (sub_ne_zero.mpr (show w ≠ z from hwn)))).mp hw
  let A := fun w => deriv G w / deriv B w
  have hA : AnalyticAt ℂ A z := hg.deriv.div hb.deriv hd
  have hAz : 0 < ‖A z‖ := by
    dsimp [A]; rw [norm_div]; exact div_pos ((norm_nonneg _).trans_lt H) (norm_pos_iff.mpr hd)
  have hcenter : density G z / density B z = ‖A z‖ := by simp [A,density,hg0,hb0]
  have hstrict : ∀ᶠ w in 𝓝[≠] z, ‖A w‖ < ‖A z‖ := by
    filter_upwards [hsep,hm.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.norm.tendsto.eventually (Iio_mem_nhds (show ‖G z‖ < 1 by simp [hg0]))).filter_mono nhdsWithin_le_nhds,
      (hA.continuousAt.norm.eventually_ne hAz.ne').filter_mono nhdsWithin_le_nhds] with w hlt hmax hw hg'
    change ‖G w‖ < 1 at hw
    have hgpos : 0 < 1-‖G w‖^2 := by nlinarith [norm_nonneg (G w)]
    have hratio : 1 < (1-‖B w‖^2)/(1-‖G w‖^2) := (one_lt_div hgpos).mpr (by nlinarith [sq_lt_sq' (by linarith [norm_nonneg (B w)]) hlt])
    have hid : density G w/density B w = ‖A w‖*((1-‖B w‖^2)/(1-‖G w‖^2)) := by
      dsimp [density,A]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,norm_mul,norm_inv]; ring
    change density G w/density B w ≤ density G z/density B z at hmax
    rw [hid,hcenter] at hmax
    exact (lt_mul_of_one_lt_right (lt_of_le_of_ne (norm_nonneg _) hg'.symm) hratio).trans_le hmax
  have hlocal : IsLocalMax (norm ∘ A) z := by
    change ∀ᶠ w in 𝓝 z, ‖A w‖ ≤ ‖A z‖
    exact (eventually_nhdsWithin_iff.mp (hstrict.mono fun _ h => h.le)).mono fun w hw => by
      by_cases he : w=z
      · simp [he]
      · exact hw he
  have heq := (Complex.norm_eventually_eq_of_isLocalMax
    (hA.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hlocal).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
  obtain ⟨w,hw,he⟩ := (hstrict.and heq).exists
  exact hw.ne he

private theorem adjusted_density {B : ℂ → ℂ} {z a : ℂ} (hB : DifferentiableAt ℂ B z)
    (ha : ‖a‖ < 1) (hz : ‖B z‖ < 1) :
    density (fun w => diskFactor a (B w)) z = density B z := by
  have ⟨hd,hr,he⟩ := diskFactor_metric ha hz
  have hh := hd.hasDerivAt.comp z hB.hasDerivAt
  unfold density
  change ‖deriv (diskFactor a ∘ B) z‖ / _ = _
  rw [hh.deriv,norm_mul]
  have hx : 0 < 1-‖B z‖^2 := by nlinarith [norm_nonneg (B z)]
  have hy : 0 < 1-‖diskFactor a (B z)‖^2 := by nlinarith [norm_nonneg (diskFactor a (B z))]
  apply (div_eq_div_iff hy.ne' hx.ne').mpr
  nlinarith only [congrArg (fun t => t*‖deriv B z‖) he]

theorem disk_density_local_max {B G : ℂ → ℂ} {z : ℂ}
    (hb : AnalyticAt ℂ B z) (hg : AnalyticAt ℂ G z)
    (hbv : ‖B z‖ < 1) (hgv : ‖G z‖ < 1) (hd : deriv B z ≠ 0)
    (hm : IsLocalMax (fun w => density G w / density B w) z) :
    density G z / density B z ≤ 1 := by
  let b := fun w => diskFactor (B z) (B w)
  let g := fun w => diskFactor (G z) (G w)
  have hnorm {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z) (hv : ‖F z‖ < 1) :
      AnalyticAt ℂ (fun w => diskFactor (F z) (F w)) z ∧
      (fun w => density (fun y => diskFactor (F z) (F y)) w) =ᶠ[𝓝 z] density F := by
    have hball := hF.continuousAt.norm.tendsto.eventually (Iio_mem_nhds hv)
    have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun y => diskFactor (F z) (F y)) w := by
      filter_upwards [hF.eventually_analyticAt,hball] with w hw h
      exact (diskFactor_metric hv h).1.comp w hw.differentiableAt
    refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff, ?_⟩
    filter_upwards [hF.eventually_analyticAt,hball] with w h h'
    exact adjusted_density h.differentiableAt hv h'
  obtain ⟨hb',heB⟩ := hnorm hb hbv
  obtain ⟨hg',heG⟩ := hnorm hg hgv
  have he : (fun w => density g w/density b w) =ᶠ[𝓝 z] (fun w => density G w/density B w) := heG.div heB
  have hb0 : b z=0 := by simp [b,diskFactor]
  have hg0 : g z=0 := by simp [g,diskFactor]
  have hp : 0 < density b z := by
    rw [show density b z = density B z from heB.self_of_nhds]
    exact div_pos (norm_pos_iff.mpr hd) (by nlinarith [norm_nonneg (B z)])
  have hdb : deriv b z ≠ 0 := by simpa [density,hb0] using hp
  exact le_trans (le_of_eq he.self_of_nhds.symm) (centered_maximum hb' hg' hb0 hg0 hdb (hm.congr he.symm))

private def powerRatio (B C : ℂ → ℂ) (p t : ℝ) (z : ℂ) : ℝ :=
  (t*p*‖C z‖^(p-1)*‖deriv C z‖)*(1-‖B z‖^2) /
    ((1-(t*‖C z‖^p)^2)*‖deriv B z‖)

private theorem power_chart {B C : ℂ → ℂ} {z : ℂ} {p t : ℝ}
    (hc : AnalyticAt ℂ C z) (hc0 : C z ≠ 0) (hp : 0 < p) (ht : 0 ≤ t) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ‖G z‖ = t*‖C z‖^p ∧
    (fun w => density G w / density B w) =ᶠ[𝓝 z] powerRatio B C p t := by
  let a : ℂ := (‖C z‖:ℂ)/C z
  have ha : ‖a‖=1 := by simp [a,norm_ne_zero_iff.mpr hc0]
  let F := fun w => a*C w
  let G := fun w => (t:ℂ)*(F w)^(p:ℂ)
  have hF : AnalyticAt ℂ F z := analyticAt_const.mul hc
  have hs : F z ∈ Complex.slitPlane := by
    have he : F z = (‖C z‖:ℂ) := div_mul_cancel₀ _ hc0
    rw [he,Complex.ofReal_mem_slitPlane]; exact norm_pos_iff.mpr hc0
  have hn (w : ℂ) : ‖F w‖ = ‖C w‖ := by simp [F,ha]
  have hnorm (w : ℂ) : ‖G w‖ = t*‖C w‖^p := by
    simp [G,Complex.norm_real,Real.norm_of_nonneg ht,Complex.norm_cpow_real,hn]
  have hev := hF.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hs)
  have hder : ∀ᶠ w in 𝓝 z, HasDerivAt G
      ((t:ℂ)*((p:ℂ)*F w^((p:ℂ)-1)*(a*deriv C w))) w := by
    filter_upwards [hev,hc.eventually_analyticAt] with w hw h
    exact (((h.differentiableAt.hasDerivAt.const_mul a).cpow_const hw).const_mul (t:ℂ))
  refine ⟨G,Complex.analyticAt_iff_eventually_differentiableAt.mpr (hder.mono fun _ h => h.differentiableAt),hnorm z,?_⟩
  filter_upwards [hder] with w h
  unfold density powerRatio
  rw [h.deriv,hnorm, ← Complex.ofReal_one,← Complex.ofReal_sub]
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht, Real.norm_of_nonneg hp.le,
    Complex.norm_cpow_real,ha,hn,one_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- A finite disk exhaustion reduces domination to the boundary and shared critical points. -/
private theorem power_maximum {B C : ℂ → ℂ} {p t : ℝ} (hp : 1 < p) (ht : 0 < t) (ht1 : t < 1)
    (hB : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ B z ∧ ‖B z‖ < 1)
    (hC : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ C z ∧ ‖C z‖ ≤ 1)
    (hcont : ContinuousOn (powerRatio B C p t) (Metric.closedBall 0 1))
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1) :
    ∀ z : ℂ, ‖z‖ < 1 → powerRatio B C p t z ≤ 1 := by
  obtain ⟨z₀, hz₀, hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ hcont
  intro z hz
  have hzz : z ∈ Metric.closedBall (0:ℂ) 1 := by simpa using hz.le
  apply (hm hzz).trans
  by_contra! H
  have hzero (h : C z₀ = 0 ∨ deriv B z₀ = 0 ∨ ‖B z₀‖=1) : False := by
    rcases h with h | h | h <;> simp [powerRatio,h,Real.zero_rpow (sub_pos.mpr hp).ne'] at H <;> norm_num at H
  have hzi : ‖z₀‖ < 1 := lt_of_le_of_ne (by simpa using hz₀) (fun he => hzero (Or.inr (Or.inr (hbd _ he))))
  obtain ⟨G,hg,hgn,hchart⟩ := power_chart (B:=B) (hC _ hzi).1 (fun h => hzero (.inl h)) (by linarith : 0<p) ht.le
  have hgv : ‖G z₀‖ < 1 := by
    rw [hgn]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le (Real.rpow_le_one (norm_nonneg _) (hC _ hzi).2 (by linarith))) ht1
  have hloc := hm.isLocalMax (Metric.closedBall_mem_nhds_of_mem (by simpa using hzi))
  have hle := disk_density_local_max (hB _ hzi).1 hg (hB _ hzi).2 hgv
    (fun h => hzero (.inr (.inl h))) (hloc.congr hchart.symm)
  exact H.not_ge (hchart.self_of_nhds ▸ hle)

private theorem fourth_cap {C : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) (hr : C w ≠ 0)
    (h : (1-‖w‖^2)*‖logDeriv C w‖ ≤ 2*4*Real.sinh (-Real.log ‖C w‖/4)) :
    ‖C w‖^(1/4:ℝ)*‖logDeriv C w‖ ≤ 4/(1-‖w‖^2) := by
  have hr0 := norm_pos_iff.mpr hr
  have hw0 : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hv : 0 < ‖C w‖^(1/4:ℝ) := Real.rpow_pos_of_pos hr0 _
  have he : Real.exp (-Real.log ‖C w‖/4) = (‖C w‖^(1/4:ℝ))⁻¹ := by
    rw [Real.rpow_def_of_pos hr0, ← Real.exp_neg]; congr 1; ring
  rw [Real.sinh_eq,he] at h
  have hh : (1-‖w‖^2)*‖logDeriv C w‖ ≤ 4/(‖C w‖^(1/4:ℝ)) := by
    rw [div_eq_mul_inv]
    linarith [Real.exp_pos (-(-Real.log ‖C w‖/4))]
  apply (le_div_iff₀ hw0).mpr
  nlinarith only [(le_div_iff₀ hv).mp hh]

/-- The surplus exponent p-5/4 makes the density ratio tend to zero at a common critical point. -/
private theorem continuous_at_shared_zero {B C q : ℂ → ℂ} {z : ℂ} {p t : ℝ}
    (hp : 5/4 < p) (ht : 0 < t) (ht1 : t < 1) (hz : ‖z‖ < 1)
    (hB : ContinuousAt B z) (hC : ContinuousAt C z) (hq : ContinuousAt q z)
    (hq0 : q z ≠ 0) (hzero : C z = 0)
    (hfac : ∀ᶠ w in 𝓝 z, deriv B w = C w*q w)
    (hcap : ∀ᶠ w in 𝓝 z, C w ≠ 0 → ‖C w‖^(1/4:ℝ)*‖logDeriv C w‖ ≤ 4/(1-‖w‖^2)) :
    ContinuousAt (powerRatio B C p t) z := by
  have hp1 : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  have he : 0 < p-5/4 := by linarith
  let A := fun w : ℂ => t*p*(1-‖B w‖^2)/((1-(t*‖C w‖^p)^2)*‖q w‖)
  let K := fun w : ℂ => 4/(1-‖w‖^2)
  have hz0 : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hD : 0 < 1-(t*‖C z‖^p)^2 := by simp [hzero,Real.zero_rpow hp0.ne']
  have hcc : ContinuousAt (fun w => ‖C w‖^p) z := hC.norm.rpow_const (.inr hp0.le)
  have hAc : ContinuousAt A z := by
    apply ((continuousAt_const).mul (continuousAt_const.sub (hB.norm.pow 2))).div
      ((continuousAt_const.sub ((continuousAt_const.mul hcc).pow 2)).mul hq.norm)
    exact mul_ne_zero hD.ne' (norm_ne_zero_iff.mpr hq0)
  have hKc : ContinuousAt K z := continuousAt_const.div
    (continuousAt_const.sub (continuousAt_id.norm.pow 2)) hz0.ne'
  have hrpow := hC.norm.rpow_const (p:=p-5/4) (.inr he.le)
  have hlim : Tendsto (fun w => |A w| * (‖C w‖^(p-5/4) * K w)) (𝓝 z) (𝓝 0) := by
    have H : ContinuousAt (fun w => |A w| *(‖C w‖^(p-5/4)*K w)) z := hAc.abs.mul (hrpow.mul hKc)
    simpa [hzero,Real.zero_rpow he.ne'] using H.tendsto
  have hR0 : powerRatio B C p t z=0 := by simp [powerRatio,hzero,Real.zero_rpow hp1.ne']
  rw [ContinuousAt, hR0, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [hfac,hcap,hq.eventually_ne hq0,
    continuousAt_id.norm.tendsto.eventually (Iio_mem_nhds hz)] with w hf hh hqw hw
  have hKw : 0 ≤ K w := div_nonneg (by norm_num) (by nlinarith [show ‖w‖<1 from hw,norm_nonneg w])
  by_cases hcw : C w=0
  · simp [powerRatio,hcw, Real.zero_rpow hp1.ne',Real.zero_rpow he.ne']
  have hcw0 := norm_pos_iff.mpr hcw
  have hadd : ‖C w‖^(p-1) = ‖C w‖^(p-5/4)*‖C w‖^(1/4:ℝ) := by
    rw [← Real.rpow_add hcw0]; ring_nf
  have hid : powerRatio B C p t w = A w * (‖C w‖^(p-5/4)*(‖C w‖^(1/4:ℝ)*‖logDeriv C w‖)) := by
    simp only [powerRatio,A,hf,norm_mul,hadd,logDeriv_apply,div_eq_mul_inv,mul_inv_rev,norm_mul,norm_inv]
    ring
  rw [hid,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖C w‖^(p-5/4)*(‖C w‖^(1/4:ℝ)*‖logDeriv C w‖))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh hcw) (by positivity)) (abs_nonneg _)

/-- Comparison for a fourth-order ramified critical product. The damping parameter
keeps the boundary regular. Interior zeros are handled by the surplus exponent. -/
theorem critical_power_dominates {B C q : ℂ → ℂ} {p t : ℝ}
    (hp : 5/4 < p) (ht : 0 < t) (ht1 : t < 1)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ B z)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ C z)
    (hbv : ∀ z : ℂ, ‖z‖ < 1 → ‖B z‖ < 1)
    (hcv : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖C z‖ ≤ 1)
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1 ∧ deriv B z ≠ 0)
    (hfactor : ∀ z : ℂ, ‖z‖ < 1 → deriv B z = C z*q z ∧ q z ≠ 0 ∧ ContinuousAt q z)
    (hgrad : ∀ z : ℂ, ‖z‖ < 1 → C z ≠ 0 →
      (1-‖z‖^2)*‖logDeriv C z‖ ≤ 2*4*Real.sinh (-Real.log ‖C z‖/4)) :
    ∀ z : ℂ, ‖z‖ < 1 → powerRatio B C p t z ≤ 1 := by
  have hp1 : 1 < p := by linarith
  apply power_maximum hp1 ht ht1 (fun z hz => ⟨hb z hz.le,hbv z hz⟩)
    (fun z hz => ⟨hc z hz.le,hcv z hz.le⟩) _ (fun z hz => (hbd z hz).1)
  intro z hz
  have hz1 : ‖z‖ ≤ 1 := by simpa using hz
  have hB := hb z hz1
  have hC := hc z hz1
  apply ContinuousAt.continuousWithinAt
  by_cases hd : deriv B z = 0
  · have hzi : ‖z‖ < 1 := lt_of_le_of_ne hz1 (fun h => (hbd z h).2 hd)
    obtain ⟨he,hq,hqc⟩ := hfactor z hzi
    have hzero := (mul_eq_zero.mp (he.symm.trans hd)).resolve_right hq
    have hnear := continuousAt_id.norm.tendsto.eventually (Iio_mem_nhds hzi)
    exact continuous_at_shared_zero hp ht ht1 hzi hB.continuousAt hC.continuousAt hqc hq hzero
      (hnear.mono fun w hw => (hfactor w hw).1)
      (hnear.mono fun w hw hr => fourth_cap hw hr (hgrad w hw hr))
  · have hX := hC.continuousAt.norm.rpow_const (p:=p-1) (.inr (by linarith))
    have hY := hC.continuousAt.norm.rpow_const (p:=p) (.inr (by linarith))
    have hv : t*‖C z‖^p < 1 := lt_of_le_of_lt
      (mul_le_of_le_one_right ht.le (Real.rpow_le_one (norm_nonneg _) (hcv _ hz1) (by linarith))) ht1
    apply (((continuousAt_const.mul hX).mul hC.deriv.continuousAt.norm).mul
      (continuousAt_const.sub (hB.continuousAt.norm.pow 2))).div
      ((continuousAt_const.sub ((continuousAt_const.mul hY).pow 2)).mul hB.deriv.continuousAt.norm)
    exact mul_ne_zero (ne_of_gt (by nlinarith [show 0 ≤ t*‖C z‖^p by positivity] : 0 < 1-(t*‖C z‖^p)^2)) (norm_ne_zero_iff.mpr hd)

/-- Scalar first-hit comparison in pseudohyperbolic coordinates.  The radial lift may
meet a zero early. Differentiability at the first zero is unnecessary. -/
theorem radial_first_zero {y : ℝ → ℝ} {σ : ℝ} (hs : 0 < σ)
    (hc : ContinuousOn y (Icc 0 1)) (hy : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ y t) (h1 : y 1 = 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, 0 < y t → ∃ v : ℝ, HasDerivAt y v t ∧
      0 ≤ v*(1-(t*σ)^2) + σ*(1-(y t)^2)) : y 0 ≤ σ := by
  let S := (Icc (0:ℝ) 1) ∩ y ⁻¹' ({0}:Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hm : (1:ℝ) ∈ S := ⟨⟨by norm_num,le_rfl⟩,h1⟩
  obtain ⟨τ,hτ,hmin⟩ := hS.exists_isMinOn (f:=id) ⟨1,hm⟩ continuousOn_id
  have ht0 := hτ.1.1
  have ht1 := hτ.1.2
  have htzero : y τ = 0 := hτ.2
  let f := fun t : ℝ => (y t+t*σ)/(1+y t*(t*σ))
  have hi : Icc (0:ℝ) τ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht1
  have hden (t : ℝ) (ht : t ∈ Icc 0 τ) : 0 < 1+y t*(t*σ) := by
    have := hy t (hi ht)
    have ht0 := ht.1
    positivity
  have hfcont : ContinuousOn f (Icc 0 τ) := by
    apply ((hc.mono hi).add (continuous_id.mul continuous_const).continuousOn).div
      (continuousOn_const.add ((hc.mono hi).mul (continuous_id.mul continuous_const).continuousOn))
    exact fun t ht => (hden t ht).ne'
  have hmono : MonotoneOn f (Icc 0 τ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) hfcont
      (f' := fun t => (deriv y t*(1-(t*σ)^2)+σ*(1-(y t)^2))/(1+y t*(t*σ))^2)
    · intro t ht
      rw [interior_Icc] at ht
      have hyt : 0 < y t := by
        apply lt_of_le_of_ne (hy t (hi (Ioo_subset_Icc_self ht)))
        intro h
        exact (not_lt_of_ge (hmin (show t ∈ S from ⟨hi (Ioo_subset_Icc_self ht),h.symm⟩))) ht.2
      obtain ⟨v,hv,_⟩ := hd t ⟨ht.1,ht.2.trans_le ht1⟩ hyt
      have hσ : HasDerivAt (fun s : ℝ => s*σ) σ t := by simpa using (hasDerivAt_id t).mul_const σ
      have H := (hv.add hσ).div ((hv.mul hσ).const_add 1) (hden t (Ioo_subset_Icc_self ht)).ne'
      apply HasDerivAt.hasDerivWithinAt
      convert H using 1
      rw [hv.deriv]
      simp only [Pi.mul_apply,Pi.add_apply]
      ring
    · intro t ht
      rw [interior_Icc] at ht
      have hyt : 0 < y t := by
        apply lt_of_le_of_ne (hy t (hi (Ioo_subset_Icc_self ht)))
        intro h
        exact (not_lt_of_ge (hmin (show t ∈ S from ⟨hi (Ioo_subset_Icc_self ht),h.symm⟩))) ht.2
      obtain ⟨v,hv,hv'⟩ := hd t ⟨ht.1,ht.2.trans_le ht1⟩ hyt
      rw [hv.deriv]
      exact div_nonneg hv' (sq_nonneg _)
  have H := hmono ⟨le_rfl,ht0⟩ ⟨ht0,le_rfl⟩ ht0
  simpa [f,htzero] using H.trans (show f τ ≤ σ by
    simp [f,htzero]; nlinarith)

theorem lift_hasDeriv {B : ℂ → ℂ} {γ : ℝ → ℂ} {s σ : ℝ}
    (hc : ContinuousAt γ s) (hb : DifferentiableAt ℂ B (γ s)) (hd : deriv B (γ s) ≠ 0)
    (he : (B ∘ γ) =ᶠ[𝓝 s] (fun t : ℝ => (t:ℂ)*(σ:ℂ))) :
    HasDerivAt γ ((σ:ℂ)/deriv B (γ s)) s := by
  let A := deriv B (γ s)
  let L : ℂ →L[ℝ] ℂ := A⁻¹ • (1 : ℂ →L[ℝ] ℂ)
  have hσ : HasDerivAt (fun t : ℝ => (t:ℂ)*(σ:ℂ)) (σ:ℂ) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (σ:ℂ))
  have H := hb.hasDerivAt.complexToReal_fderiv.of_comp_of_leftInverse hc hσ.hasFDerivAt he
    (f'symm:=L) (fun v => by simp [L,A,smul_eq_mul,hd])
  convert H.hasDerivAt using 1
  simp [L,A,div_eq_mul_inv,mul_comm,smul_eq_mul]

private theorem norm_power_slope {f : ℝ → ℂ} {t p : ℝ} {v : ℂ}
    (h : HasDerivAt f v t) (hp : 1 < p) (hf : f t ≠ 0) :
    ∃ b : ℝ, HasDerivAt (fun s => ‖f s‖^p) b t ∧ |b| ≤ p*‖f t‖^(p-1)*‖v‖ := by
  have H := (hasFDerivAt_norm_rpow (f t) hp).comp_hasDerivAt t h
  refine ⟨_,H,?_⟩
  change |(p*‖f t‖^(p-2))*inner ℝ (f t) v| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ p*‖f t‖^(p-2))]
  calc
    _ ≤ (p*‖f t‖^(p-2))*(‖f t‖*‖v‖) := by gcongr; exact abs_real_inner_le_norm _ _
    _ = _ := by
      rw [show p-1=(p-2)+1 by ring,Real.rpow_add_one (norm_ne_zero_iff.mpr hf)]
      ring

/-- Along a continuous radial inverse, pointwise domination bounds the critical
product at its starting point. No smoothness of the inverse at a critical endpoint is used. -/
private theorem powered_ray {B C : ℂ → ℂ} {γ : ℝ → ℂ} {σ t p : ℝ}
    (hs : 0 < σ) (hs1 : σ < 1) (ht : 0 < t) (ht1 : t < 1) (hp : 1 < p)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγb : ∀ s ∈ Icc (0:ℝ) 1, ‖γ s‖ < 1)
    (hb : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ B z)
    (hc : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ C z ∧ ‖C z‖ ≤ 1)
    (hval : ∀ s ∈ Ioo (0:ℝ) 1, B (γ s) = (s:ℂ)*(σ:ℂ))
    (hreg : ∀ z : ℂ, ‖z‖ < 1 → C z ≠ 0 → deriv B z ≠ 0)
    (hend : C (γ 1)=0)
    (hmetric : ∀ z : ℂ, ‖z‖ < 1 → powerRatio B C p t z ≤ 1) :
    t*‖C (γ 0)‖^p ≤ σ := by
  let y := fun s => t*‖C (γ s)‖^p
  have hy (s : ℝ) : 0 ≤ y s := by dsimp [y]; positivity
  have hcγ : ContinuousOn (fun s => C (γ s)) (Icc (0:ℝ) 1) :=
    fun s hs => (hc _ (hγb s hs)).1.continuousAt.comp_continuousWithinAt (hγ s hs)
  apply radial_first_zero hs (y:=y) (continuousOn_const.mul (hcγ.norm.rpow_const (fun _ _ => .inr (by linarith))))
    (fun s _ => hy s) (by simp [y,hend,Real.zero_rpow (by linarith : p ≠ 0)])
  intro s hsi hys
  have hsc := Ioo_subset_Icc_self hsi
  have hz := hγb s hsc
  have hcz : C (γ s) ≠ 0 := by
    intro he; simp [he,y,Real.zero_rpow (by linarith : p ≠ 0)] at hys
  have hd := hreg _ hz hcz
  have hγd := lift_hasDeriv ((hγ s hsc).continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hsi) Ioo_subset_Icc_self))
    (hb _ hz).differentiableAt hd (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hsi) fun v hv => hval v hv)
  have hc' := ((hc _ hz).1.differentiableAt.hasDerivAt.complexToReal_fderiv).comp_hasDerivAt s hγd
  have hc'' : HasDerivAt (fun s => C (γ s)) (deriv C (γ s)*((σ:ℂ)/deriv B (γ s))) s := by
    simpa [Function.comp_def,smul_eq_mul] using hc'
  obtain ⟨b, hdy, hbound⟩ := norm_power_slope hc'' hp hcz
  refine ⟨t*b,hdy.const_mul t,?_⟩
  have hσs : ‖B (γ s)‖ = s*σ := by
    rw [hval s hsi,norm_mul]; simp [Complex.norm_real,Real.norm_of_nonneg hsi.1.le,Real.norm_of_nonneg hs.le]
  have hx : 0 < 1-(s*σ)^2 := by
    have hlt := (mul_le_of_le_one_left hs.le hsi.2.le).trans_lt hs1
    nlinarith [mul_nonneg hsi.1.le hs.le]
  have hyt : y s < 1 := lt_of_le_of_lt
    (mul_le_of_le_one_right ht.le (Real.rpow_le_one (norm_nonneg _) (hc _ hz).2 (by linarith))) ht1
  have hd0 := norm_pos_iff.mpr hd
  have den : 0 < (1-(y s)^2)*‖deriv B (γ s)‖ := mul_pos (by nlinarith [hy s]) hd0
  have hmet := hmetric _ hz
  unfold powerRatio at hmet
  rw [hσs] at hmet
  have H := (div_le_one den).mp hmet
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le] at hbound
  have hbound' : (-b)*‖deriv B (γ s)‖ ≤ p*‖C (γ s)‖^(p-1)*‖deriv C (γ s)‖*σ := by
    apply (le_div_iff₀ hd0).mp
    calc
      -b ≤ |b| := neg_le_abs _
      _ ≤ _ := hbound.trans_eq (by ring)
  have hfinal := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound' ht.le) hx.le
  have hfinal' := mul_le_mul_of_nonneg_right H hs.le
  apply nonneg_of_mul_nonneg_left (b:=‖deriv B (γ s)‖) _ hd0
  nlinarith only [hfinal,hfinal']

/-- Removing the damping and the surplus exponent gives the sharp first-hit power. -/
theorem fourth_first_hit {B C q : ℂ → ℂ} {γ : ℝ → ℂ} {σ : ℝ}
    (hs : 0 < σ) (hs1 : σ < 1)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ B z)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ C z)
    (hbv : ∀ z : ℂ, ‖z‖ < 1 → ‖B z‖ < 1) (hcv : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖C z‖ ≤ 1)
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1 ∧ deriv B z ≠ 0)
    (hfactor : ∀ z : ℂ, ‖z‖ < 1 → deriv B z = C z*q z ∧ q z ≠ 0 ∧ ContinuousAt q z)
    (hgrad : ∀ z : ℂ, ‖z‖ < 1 → C z ≠ 0 →
      (1-‖z‖^2)*‖logDeriv C z‖ ≤ 2*4*Real.sinh (-Real.log ‖C z‖/4))
    (hγ : ContinuousOn γ (Icc 0 1)) (hγb : ∀ s ∈ Icc (0:ℝ) 1, ‖γ s‖ < 1)
    (hval : ∀ s ∈ Ioo (0:ℝ) 1, B (γ s) = (s:ℂ)*(σ:ℂ)) (hend : C (γ 1)=0) :
    ‖C (γ 0)‖ ≤ σ^(4/5:ℝ) := by
  have hlim (p : ℝ) (hp : 5/4 < p) : ‖C (γ 0)‖^p ≤ σ := by
    have hcont : Tendsto (fun t : ℝ => t*‖C (γ 0)‖^p) (𝓝[<] 1) (𝓝 (1*‖C (γ 0)‖^p)) :=
      (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    rw [one_mul] at hcont
    apply le_of_tendsto hcont
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ t : ℝ in 𝓝 1, 0<t from Ioi_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht0
    exact powered_ray hs hs1 ht0 ht (by linarith) hγ hγb (fun z hz => hb z hz.le)
      (fun z hz => ⟨hc z hz.le,hcv z hz.le⟩) hval
      (fun z hz h => (hfactor z hz).1 ▸ mul_ne_zero h (hfactor z hz).2.1) hend
      (critical_power_dominates hp ht0 ht hb hc hbv hcv hbd hfactor hgrad)
  by_cases hz : C (γ 0) = 0
  · simp [hz,Real.rpow_nonneg hs.le]
  have hpow : ‖C (γ 0)‖^(5/4:ℝ) ≤ σ := by
    have hl : Tendsto (fun p : ℝ => ‖C (γ 0)‖^p) (𝓝[>] (5/4:ℝ)) (𝓝 (‖C (γ 0)‖^(5/4:ℝ))) := (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hz)).continuousWithinAt
    apply le_of_tendsto hl
    exact Filter.eventually_of_mem self_mem_nhdsWithin fun p hp => hlim p hp
  have H := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (by norm_num : 0 ≤ (4/5:ℝ))
  rwa [← Real.rpow_mul (norm_nonneg _),show (5/4:ℝ)*(4/5)=1 by norm_num,Real.rpow_one] at H

/-- Sharp product bound with exactly the repeated critical copies and the radial-path
interface used in the accepted first-hit decomposition. -/
theorem ramified_blaschke_product {n m : ℕ} (a : Fin n → ℂ) (lam : ℂ) (hlam : ‖lam‖=1)
    (ha : ∀ i, ‖a i‖<1) (u : Fin m → ℂ) (hu : ∀ j, ‖u j‖<1)
    (hm : ∀ j, 4 ≤ (univ.filter (fun i => u i=u j)).card)
    (B : ℂ → ℂ) (hB : ∀ w, B w = lam*∏ i, (w-a i)/(1-star (a i)*w))
    (hbv : ∀ w : ℂ, ‖w‖<1 → ‖B w‖<1)
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hq0 : ∀ w ∈ Metric.ball (0:ℂ) 1, q w ≠ 0)
    (hfac : ∀ w ∈ Metric.ball (0:ℂ) 1, deriv B w = (∏ j, (w-u j)/(1-star (u j)*w))*q w)
    (hn : (univ : Finset (Fin n)).Nonempty)
    {σ : ℝ} (hs : 0<σ) (hs1 : σ<1) (γ : ℝ → ℂ) (hcγ : ContinuousOn γ (Ico 0 1))
    (hγb : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ Metric.ball (0:ℂ) 1) (hγ0 : γ 0=0)
    (hval : ∀ t ∈ Ico (0:ℝ) 1, B (γ t)=(t:ℂ)*(σ:ℂ))
    (c : ℂ) (hc : c ∈ Metric.ball (0:ℂ) 1) (hlim : Tendsto γ (𝓝[<] 1) (𝓝 c))
    (hcrit : deriv B c=0) : ∏ j, ‖u j‖ ≤ σ^(4/5:ℝ) := by
  classical
  let C := fun w : ℂ => ∏ j, (w-u j)/(1-star (u j)*w)
  let g := Function.update γ 1 c
  have hgc : ContinuousOn g (Icc 0 1) := by
    rw [show g = Function.update γ 1 c from rfl,continuousOn_update_iff,Icc_sdiff_right]
    exact ⟨hcγ,fun _ => hlim.mono_left (nhdsWithin_mono _ fun _ h => h.2)⟩
  have hg1 : g 1=c := Function.update_self ..
  have hg0 : g 0=0 := by simpa [g] using hγ0
  have hgb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖g t‖<1 := by
    rcases eq_or_lt_of_le ht.2 with he | h
    · rw [he,hg1]; exact mem_ball_zero_iff.mp hc
    · simpa [g,Function.update_of_ne h.ne] using mem_ball_zero_iff.mp (hγb t ⟨ht.1,h⟩)
  have hv (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : B (g t)=(t:ℂ)*(σ:ℂ) := by
    simpa [g,Function.update_of_ne ht.2.ne] using hval t ⟨ht.1.le,ht.2⟩
  have hmb {z : ℂ} (hz : ‖z‖<1) : z ∈ Metric.ball (0:ℂ) 1 := mem_ball_zero_iff.mpr hz
  have endC : C (g 1)=0 := by
    rw [hg1]
    exact (mul_eq_zero.mp ((hfac c hc).symm.trans hcrit)).resolve_right (hq0 c hc)
  have hprod {l : ℕ} (s : Fin l → ℂ) (hs : ∀ i, ‖s i‖<1) (w : ℂ) (hw : ‖w‖≤1) :
      AnalyticAt ℂ (fun v => ∏ i, (v-s i)/(1-star (s i)*v)) w := by
    obtain ⟨R,hR,H⟩ := DualSmale.Proofs.exists_radius_gt_one_blaschke univ s (fun i _ => hs i)
    have hd := DualSmale.Proofs.blaschke_differentiableOn_ball univ 1 s H
    simpa using hd.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hw.trans_lt hR)))
  have hB' (w : ℂ) (hw : ‖w‖≤1) : AnalyticAt ℂ B w := by
    rw [show B = _ from funext hB]; exact analyticAt_const.mul (hprod a ha w hw)
  have hC' (w : ℂ) (hw : ‖w‖≤1) : AnalyticAt ℂ C w := hprod u hu w hw
  have hC1 (w : ℂ) (hw : ‖w‖≤1) : ‖C w‖≤1 := by
    rcases eq_or_lt_of_le hw with he | he
    · have H := (DualSmale.Proofs.lemma_2_3_blaschke_boundary_modulus_and_deriv univ 1 (by simp) u
        (fun j _ => hu j) w he).1
      simpa [C] using H.le
    · simpa [C] using DualSmale.Proofs.blaschke_norm_le_one univ 1 (by simp) u (fun j _ => hu j) (hmb he)
  have hbd (w : ℂ) (hw : ‖w‖=1) : ‖B w‖=1 ∧ deriv B w ≠ 0 := by
    have H := DualSmale.Proofs.lemma_2_3_blaschke_boundary_modulus_and_deriv univ lam hlam a (fun i _ => ha i) w hw
    rw [show B = _ from funext hB]
    refine ⟨H.1,norm_pos_iff.mp (H.2 ▸ ?_)⟩
    apply Finset.sum_pos (fun i _ => ?_) hn
    have hne : w ≠ a i := fun he => (ha i).ne (he ▸ hw)
    exact div_pos (by nlinarith [ha i,norm_nonneg (a i)]) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hgrad (w : ℂ) (hw : ‖w‖<1) (hcw : C w ≠ 0) :
      (1-‖w‖^2)*‖logDeriv C w‖ ≤ 2*4*Real.sinh (-Real.log ‖C w‖/4) := by
    let S : Finset ℂ := Finset.univ.image u
    let k := fun b : ℂ => (univ.filter (fun i => u i=b)).card
    have he : C = (fun v => ∏ b ∈ S, ((v-b)/(1-star b*v))^(k b)) :=
      funext fun v => Finset.prod_comp (s := (Finset.univ : Finset (Fin m))) (fun b : ℂ => (v-b)/(1-star b*v)) u
    rw [he] at hcw ⊢
    apply blaschke_gradient S id k (by norm_num) _ _ hw
    · intro b hb heb
      apply hcw
      apply Finset.prod_eq_zero hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have h4 := hm j
      have hpos : k (u j) ≠ 0 := by dsimp [k]; omega
      simp [heb,hpos]
    · rintro b hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact_mod_cast hm j
    · rintro b hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact hu j
  have H := fourth_first_hit hs hs1 hB' hC' hbv hC1 hbd
    (fun w hw => ⟨hfac w (hmb hw),hq0 w (hmb hw),hq.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hmb hw))⟩)
    hgrad hgc hgb hv endC
  simpa [hg0,C,norm_prod] using H

end
end GoldbachGrunsky
