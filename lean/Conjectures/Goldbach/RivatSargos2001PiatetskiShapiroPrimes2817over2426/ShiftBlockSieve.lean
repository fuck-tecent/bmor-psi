import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertBoxEnergy
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShiftCurveCount

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add eK_sub eK_neg
  norm_one_sub_eK complex_sum_norm_sq)

private def geometricKernel (K : ℕ) (x : ℝ) := ∑ j ∈ range K, eK ((j:ℝ)*x)

private theorem geometricKernel_trivial (K : ℕ) (x : ℝ) : ‖geometricKernel K x‖ ≤ K :=
  (norm_sum_le _ _).trans_eq (by simp [eK_norm])

private theorem geometricKernel_frequency (K : ℕ) {x : ℝ} (hx : |x| ≤ 1/2) :
    ‖geometricKernel K x‖ * |x| ≤ 1 := by
  have hnat (j : ℕ) : eK ((j:ℝ)*x) = (eK x)^j := by
    induction j with
    | zero => simp [eK]
    | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,eK_add,ih,pow_succ]
  have he : geometricKernel K x * (eK x-1) = (eK x)^K-1 := by
    dsimp [geometricKernel]
    simp_rw [hnat]
    exact geom_sum_mul _ _
  have hb : ‖geometricKernel K x‖ * ‖1-eK x‖ ≤ 2 := by
    rw [norm_sub_rev,← norm_mul,he]
    exact (norm_sub_le ..).trans_eq (by rw [norm_pow,eK_norm,one_pow,norm_one]; norm_num)
  have hs : 2*|x| ≤ |Real.sin (Real.pi*x)| := by
    have h := PSScratch.FiniteFourierCutoff.sin_pi_mul_ge_two_min (abs_nonneg x) (by linarith : |x| ≤ 1)
    rw [min_eq_left (by linarith : |x| ≤ 1-|x|)] at h
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp] at h ⊢
      exact h.trans (le_abs_self _)
    · rw [abs_of_nonpos hn] at h ⊢
      rw [show Real.pi * -x = -(Real.pi * x) by ring,Real.sin_neg] at h
      exact h.trans (neg_le_abs _)
  rw [norm_one_sub_eK] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hs (norm_nonneg (geometricKernel K x))]

private theorem real_nat_distance (a b : ℕ) : (Nat.dist a b:ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem natural_floor_gap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Nat.dist ⌊u⌋₊ ⌊v⌋₊:ℝ) ≤ |u-v|+1 := by
  rw [real_nat_distance]
  have ha := Nat.floor_le hu
  have hb := Nat.floor_le hv
  have hc := Nat.lt_floor_add_one u
  have hd := Nat.lt_floor_add_one v
  exact abs_le.mpr ⟨by linarith only [ha,hb,hc,hd,neg_abs_le (u-v)],
    by linarith only [ha,hb,hc,hd,le_abs_self (u-v)]⟩

/-- For real frequencies in a half period, the sample kernel decays
    at least as the inverse distance between their bins. -/
theorem geometricKernel_cells (K : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 1/2) (hv' : v ≤ 1/2) :
    ‖∑ j ∈ range K, eK ((j:ℝ)*(u-v))‖ ≤
      3*(K:ℝ)*rsCellWeight ⌊(K:ℝ)*u⌋₊ ⌊(K:ℝ)*v⌋₊ := by
  let b := Nat.dist ⌊(K:ℝ)*u⌋₊ ⌊(K:ℝ)*v⌋₊
  let W := ‖geometricKernel K (u-v)‖
  have hW : 0 ≤ W := norm_nonneg _
  have hab : |u-v| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₀ : W ≤ K := geometricKernel_trivial K _
  have h₁ : W*|u-v| ≤ 1 := geometricKernel_frequency K hab
  have h := natural_floor_gap (mul_nonneg (Nat.cast_nonneg K) hu) (mul_nonneg (Nat.cast_nonneg K) hv)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg K)] at h
  change (b:ℝ) ≤ (K:ℝ)*|u-v|+1 at h
  change W ≤ 3*(K:ℝ)*(1/((b:ℝ)+1))
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h hW,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg K),h₀]

def binEnergy {ι : Type*} (s : Finset ι) (box : ι → ℕ) : ℝ :=
  ∑ i ∈ s, ((s.filter (fun j => box j=box i)).card:ℝ)

private theorem binEnergy_nonneg {ι : Type*} (s : Finset ι) (box : ι → ℕ) :
    0 ≤ binEnergy s box := sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- A finite sampling estimate for any bounded complex weights. -/
theorem doubleSieve_sampling {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ) (K : ℕ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1/2) :
    ∑ j ∈ range K, ‖∑ i ∈ s, a i*eK ((j:ℝ)*y i)‖^2 ≤
      6*(K:ℝ)*(1+Real.log (K+1))*binEnergy s (fun i => ⌊(K:ℝ)*y i⌋₊) := by
  classical
  let cell := fun i => ⌊(K:ℝ)*y i⌋₊
  let w := fun i j => rsCellWeight i j
  have hm (i : ι) (hi : i ∈ s) : cell i ∈ range (K+1) := by
    apply mem_range.mpr
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hy i hi).1)
    have hl : (K:ℝ)*y i ≤ K := mul_le_of_le_one_right (Nat.cast_nonneg _) ((hy i hi).2.trans (by norm_num))
    have hnat : cell i ≤ K := by exact_mod_cast h.trans hl
    omega
  have hrow := rs_box_interaction s (range (K+1)) cell hm w
    (fun i j => by dsimp [w,rsCellWeight]; positivity)
    (fun i j => by dsimp [w,rsCellWeight]; rw [Nat.dist_comm])
    (fun i hi => rs_cell_weight_row hi)
  let F := fun (j : ℕ) i => a i*eK ((j:ℝ)*y i)
  have heq (j : ℕ) (p q : ι) : F j p*(starRingEnd ℂ) (F j q) =
      (a p*(starRingEnd ℂ) (a q))*eK ((j:ℝ)*(y p-y q)) := by
    dsimp [F]
    rw [map_mul,mul_sub,eK_sub]
    ring
  have hsum : ∑ j ∈ range K, ‖∑ i ∈ s,F j i‖^2 =
      ∑ p ∈ s, ∑ q ∈ s, ((a p*(starRingEnd ℂ) (a q))*geometricKernel K (y p-y q)).re := by
    simp_rw [complex_sum_norm_sq,heq]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [geometricKernel,mul_sum,Complex.re_sum]
  rw [show (∑ j ∈ range K, ‖∑ i ∈ s, a i*eK ((j:ℝ)*y i)‖^2) = _ from hsum]
  calc
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, 3*(K:ℝ)*w (cell p) (cell q) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,norm_mul,Complex.norm_conj]
      apply (mul_le_of_le_one_left (norm_nonneg _)
        (by simpa using mul_le_mul (ha p hp) (ha q hq) (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)))).trans
      exact geometricKernel_cells K (hy p hp).1 (hy q hq).1 (hy p hp).2 (hy q hq).2
    _ = (3*(K:ℝ))*∑ p ∈ s, ∑ q ∈ s, w (cell p) (cell q) := by simp only [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ 3*(K:ℝ))).trans_eq (by
      dsimp [binEnergy,cell]
      push_cast
      ring)

private theorem cell_counts_sq {ι : Type*} (s : Finset ι) (box : ι → ℕ) (K : ℕ)
    (hbox : ∀ i ∈ s, box i ∈ range K) :
    ∑ j ∈ range K, ((s.filter (fun i => box i=j)).card:ℝ)^2 = binEnergy s box := by
  classical
  let count := fun j => ((s.filter (fun i => box i=j)).card:ℝ)
  change ∑ j ∈ range K, count j ^ 2 = ∑ i ∈ s, count (box i)
  rw [← sum_fiberwise_of_maps_to hbox]
  refine sum_congr rfl fun j _ => ?_
  have h : ∑ i ∈ s.filter (fun i => box i=j), count (box i) =
      ∑ i ∈ s.filter (fun i => box i=j), count j :=
    sum_congr rfl fun i hi => congrArg count (mem_filter.mp hi).2
  rw [h,sum_const,nsmul_eq_mul]
  simp [count,pow_two]

/-- Both index sets may have multiplicity within an individual cell. -/
theorem doubleSieve_lattice {ι κ : Type*} (s : Finset ι) (t : Finset κ) (K : ℕ)
    (box : ι → ℕ) (y : κ → ℝ) (a : ι → ℂ) (b : κ → ℂ)
    (hbox : ∀ i ∈ s, box i ∈ range K) (hy : ∀ j ∈ t, 0 ≤ y j ∧ y j ≤ 1/2)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) :
    ‖∑ i ∈ s, a i*(∑ j ∈ t, b j*eK ((box i:ℝ)*y j))‖ ≤
      √(binEnergy s box*(6*(K:ℝ)*(1+Real.log (K+1))*binEnergy t (fun j => ⌊(K:ℝ)*y j⌋₊))) := by
  classical
  let F := fun (k : ℕ) => ∑ j ∈ t, b j*eK ((k:ℝ)*y j)
  let count := fun k => ((s.filter (fun i => box i=k)).card:ℝ)
  have hnorm : ‖∑ i ∈ s, a i*F (box i)‖ ≤ ∑ k ∈ range K, count k * ‖F k‖ := by
    apply (norm_sum_le _ _).trans
    rw [← sum_fiberwise_of_maps_to hbox]
    refine sum_le_sum fun k _ => ?_
    calc
      _ ≤ ∑ _i ∈ s.filter (fun i => box i=k), ‖F k‖ := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul,(mem_filter.mp hi).2]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha i (mem_filter.mp hi).1)
      _ = _ := by simp [count]
  apply hnorm.trans
  apply Real.le_sqrt_of_sq_le
  have hc := sum_mul_sq_le_sq_mul_sq (range K) count (fun k => ‖F k‖)
  apply hc.trans
  rw [show ∑ k ∈ range K, count k ^ 2 = binEnergy s box from cell_counts_sq s box K hbox]
  exact mul_le_mul_of_nonneg_left (doubleSieve_sampling t b y K hb hy)
    (by dsimp [binEnergy]; positivity)

private def expCoefficient (l : ℕ) : ℂ :=
  ((2 * (Real.pi:ℂ)) * Complex.I)^l / (l.factorial:ℂ)

private theorem expCoefficient_norm (l : ℕ) :
    ‖expCoefficient l‖ = (2*Real.pi)^l / (l.factorial:ℝ) := by
  simp [expCoefficient,norm_pow,Real.norm_of_nonneg Real.pi_pos.le]

private theorem eK_product_hasSum (u z : ℝ) :
    HasSum (fun l : ℕ => expCoefficient l*((u:ℂ)^l)*((z:ℂ)^l)) (eK (u*z)) := by
  rw [eK,Complex.exp_eq_exp_ℂ]
  convert NormedSpace.expSeries_div_hasSum_exp ((((2*Real.pi*(u*z):ℝ):ℂ))*Complex.I) using 1
  funext l
  dsimp [expCoefficient]
  push_cast
  simp only [mul_pow,div_eq_mul_inv]
  ring

private theorem finite_hasSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (v : ι → ℂ)
    (hf : ∀ i ∈ s, HasSum (f i) (v i)) :
    HasSum (fun l => ∑ i ∈ s, f i l) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa only [sum_insert hi] using
      (hf i (mem_insert_self ..)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

/-- A double large sieve with both sets of locations allowed to vary continuously. -/
theorem doubleSieve_continuous {ι κ : Type*} (s : Finset ι) (t : Finset κ) (K : ℕ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ℂ) (b : κ → ℂ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i < K) (hy : ∀ j ∈ t, 0 ≤ y j ∧ y j ≤ 1/2)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) :
    ‖∑ i ∈ s, a i*(∑ j ∈ t, b j*eK (x i*y j))‖ ≤
      Real.exp (2*Real.pi)*√(binEnergy s (fun i => ⌊x i⌋₊)*
        (6*(K:ℝ)*(1+Real.log (K+1))*binEnergy t (fun j => ⌊(K:ℝ)*y j⌋₊))) := by
  classical
  let box := fun i => ⌊x i⌋₊
  let u := fun i => x i-(box i:ℝ)
  let U := fun (l : ℕ) i => a i*((u i:ℂ)^l)
  let V := fun (l : ℕ) j => b j*((y j:ℂ)^l)
  let F := fun (l : ℕ) => ∑ i ∈ s, U l i * (∑ j ∈ t, V l j * eK ((box i:ℝ)*y j))
  let B := √(binEnergy s box * (6*(K:ℝ)*(1+Real.log (K+1))*binEnergy t (fun j => ⌊(K:ℝ)*y j⌋₊)))
  have hbox (i : ι) (hi : i ∈ s) : box i ∈ range K :=
    mem_range.mpr (by exact_mod_cast (Nat.floor_le (hx i hi).1).trans_lt (hx i hi).2)
  have hu (i : ι) (hi : i ∈ s) : 0 ≤ u i ∧ u i ≤ 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (hx i hi).1),by dsimp [u,box]; linarith [Nat.lt_floor_add_one (x i)]⟩
  have hF (l : ℕ) : ‖F l‖ ≤ B := by
    apply doubleSieve_lattice s t K box y (U l) (V l) hbox hy
    · intro i hi
      dsimp [U]
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hu i hi).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hu i hi).1 (hu i hi).2)).trans (ha i hi)
    · intro j hj
      dsimp [V]
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hy j hj).1]
      apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hy j hj).1 _)).trans (hb j hj)
      linarith [(hy j hj).2]
  have hG : HasSum (fun l => expCoefficient l*F l)
      (∑ i ∈ s, a i*(∑ j ∈ t, b j*eK (x i*y j))) := by
    let g := fun i j (l : ℕ) => expCoefficient l*(U l i*(V l j*eK ((box i:ℝ)*y j)))
    have hg (i : ι) (j : κ) : HasSum (g i j) (a i*(b j*eK (x i*y j))) := by
      have h := (eK_product_hasSum (u i) (y j)).mul_left (a i*(b j*eK ((box i:ℝ)*y j)))
      have hi : x i*y j = (box i:ℝ)*y j+u i*y j := by dsimp [u]; ring
      convert h using 1
      · funext l
        dsimp [g,U,V]
        ring
      · rw [hi,eK_add]
        ring
    have h := finite_hasSum s (fun i l => ∑ j ∈ t, g i j l)
      (fun i => ∑ j ∈ t, a i*(b j*eK (x i*y j)))
      (fun i _ => finite_hasSum t (g i) _ (fun j _ => hg i j))
    convert h using 1
    · funext l
      simp only [F,g,mul_sum]
    · simp only [mul_sum]
  have hMaj : HasSum (fun l => ((2*Real.pi)^l/(l.factorial:ℝ))*B) (Real.exp (2*Real.pi)*B) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (2*Real.pi)).mul_right B
  apply le_of_tendsto_of_tendsto' hG.tendsto_sum_nat.norm hMaj.tendsto_sum_nat
  intro n
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [norm_mul,expCoefficient_norm]
  exact mul_le_mul_of_nonneg_left (hF l) (by positivity)

/-- Ordered pairs, including equal indices, at distance at most the specified radius. -/
def closePairCount {ι : Type*} (s : Finset ι) (x : ι → ℝ) (δ : ℝ) : ℝ :=
  ∑ i ∈ s, ((s.filter (fun j => |x i-x j|≤δ)).card:ℝ)

private theorem closePairCount_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ) (δ : ℝ) :
    0 ≤ closePairCount s x δ := sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem binEnergy_scaled_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {W δ : ℝ} (hW : 0 < W) (hx : ∀ i ∈ s, 0 ≤ x i) (hδ : 1 ≤ W*δ) :
    binEnergy s (fun i => ⌊W*x i⌋₊) ≤ closePairCount s x δ := by
  classical
  apply sum_le_sum
  intro i hi
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hjmem
  obtain ⟨hji,hj⟩ := mem_filter.mp hjmem
  apply mem_filter.mpr
  refine ⟨hji,?_⟩
  have hfi := Nat.floor_le (mul_nonneg hW.le (hx i hi))
  have hfj := Nat.floor_le (mul_nonneg hW.le (hx j hji))
  have hli := Nat.lt_floor_add_one (W*x i)
  have hlj := Nat.lt_floor_add_one (W*x j)
  change ⌊W*x j⌋₊ = ⌊W*x i⌋₊ at hj
  rw [hj] at hfj hlj
  have hpair : |W*x i-W*x j| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← mul_sub,abs_mul,abs_of_pos hW] at hpair
  exact le_of_mul_le_mul_left (hpair.trans hδ) hW

/-- A bilinear double large sieve at the original reciprocal spacing scales. -/
theorem double_large_sieve {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ℂ) (b : κ → ℂ)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ X) (hy : ∀ j ∈ t, 0 ≤ y j ∧ y j ≤ Y)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) :
    ‖∑ i ∈ s, a i*(∑ j ∈ t, b j*eK (x i*y j))‖ ≤
      Real.exp (2*Real.pi)*√(closePairCount s x (1/Y)*
        (6*(2*X*Y+1)*(1+Real.log (2*X*Y+2))*closePairCount t y (1/X))) := by
  classical
  let K := ⌊2*X*Y⌋₊+1
  have hpos : 0 ≤ 2*X*Y := by positivity
  have hK : 2*X*Y < (K:ℝ) := by simpa [K] using Nat.lt_floor_add_one (2*X*Y)
  have hKpos : 0 < (K:ℝ) := hpos.trans_lt hK
  have hKu : (K:ℝ) ≤ 2*X*Y+1 := by simpa [K] using add_le_add_right (Nat.floor_le hpos) 1
  let v := fun i => (2*Y)*x i
  let z := fun j => y j/(2*Y)
  have hv (i : ι) (hi : i ∈ s) : 0 ≤ v i ∧ v i < K := by
    refine ⟨mul_nonneg (by positivity) (hx i hi).1,?_⟩
    exact (mul_le_mul_of_nonneg_left (hx i hi).2 (by positivity : 0 ≤ 2*Y)).trans_lt (by linarith only [hK])
  have hz (j : κ) (hj : j ∈ t) : 0 ≤ z j ∧ z j ≤ 1/2 := by
    refine ⟨div_nonneg (hy j hj).1 (by positivity), (div_le_iff₀ (by positivity : 0 < 2*Y)).mpr ?_⟩
    linarith only [(hy j hj).2]
  have hvz (i : ι) (j : κ) : v i*z j = x i*y j := by dsimp [v,z]; field_simp
  have hbase := doubleSieve_continuous s t K v z a b hv hz ha hb
  simp_rw [hvz] at hbase
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.sqrt_le_sqrt
  have hEx := binEnergy_scaled_le s x (W:=2*Y) (δ:=1/Y) (by positivity)
    (fun i hi => (hx i hi).1) (by field_simp; linarith)
  have hEy := binEnergy_scaled_le t y (W:=(K:ℝ)/(2*Y)) (δ:=1/X) (by positivity)
    (fun j hj => (hy j hj).1) (by
      rw [div_mul_div_comm,mul_one,le_div_iff₀ (by positivity)]
      linarith only [hK])
  have he (j : κ) : (K:ℝ)*z j = ((K:ℝ)/(2*Y))*y j := by dsimp [z]; ring
  simp_rw [he]
  have hlog : 0 ≤ Real.log ((K:ℝ)+1) := Real.log_nonneg (by linarith)
  have hlog' : Real.log ((K:ℝ)+1) ≤ Real.log (2*X*Y+2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogK : 0 ≤ 1+Real.log ((K:ℝ)+1) := by linarith only [hlog]
  have hlogXY : 0 ≤ 1+Real.log (2*X*Y+2) := by linarith only [hlog,hlog']
  have hcoef := mul_le_mul (mul_le_mul_of_nonneg_left hKu (by norm_num : (0:ℝ) ≤ 6))
    (by linarith only [hlog'] : 1+Real.log ((K:ℝ)+1) ≤ 1+Real.log (2*X*Y+2))
    hlogK (by linarith only [hpos] : 0 ≤ 6*(2*X*Y+1))
  apply mul_le_mul hEx _ (mul_nonneg (mul_nonneg (by positivity) hlogK) (binEnergy_nonneg ..))
    (closePairCount_nonneg ..)
  exact mul_le_mul hcoef hEy (binEnergy_nonneg ..) (mul_nonneg (by positivity) hlogXY)

end
end RivatSargos2001

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)

def shiftBlock (H N : ℕ) := Ico H (2*H) ×ˢ Ioc N (2*N)

theorem closePairCount_product {ι : Type*} (s : Finset ι) (x : ι → ℝ) (δ : ℝ) :
    closePairCount s x δ = (((s ×ˢ s).filter (fun ij => |x ij.1-x ij.2|≤δ)).card:ℝ) := by
  classical
  simp only [closePairCount,card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem shiftBlock_close_le (M Q : ℕ) (γ V : ℝ) :
    closePairCount (shiftBlock Q M) (fun z => symmetricShift γ z.1 z.2) V ≤
      ((shiftNear M Q γ V).card:ℝ) := by
  rw [closePairCount_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
  · rintro ⟨⟨q,m⟩,q',m'⟩ hp
    simp only [mem_coe,mem_filter,mem_product,shiftBlock,shiftNear,shiftPairs] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1,hp.1.2.1⟩,hp.1.1.2,hp.1.2.2⟩,hp.2⟩
  · rintro ⟨⟨q,m⟩,q',m'⟩ _ ⟨⟨k,n⟩,k',n'⟩ _ h
    simpa only [Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using h

/-- Close products become close candidate fractions in the Heath-Brown count. -/
theorem shiftBlock_product_close {γ V : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1) (hV : 0 ≤ V)
    (H N : ℕ) (hH : 1 ≤ H) (hN : 1 ≤ N) :
    closePairCount (shiftBlock H N) (fun z => (z.1:ℝ)*(z.2:ℝ)^γ) V ≤
      (256/γ)*(V/((H:ℝ)*(N:ℝ)^γ))*(H:ℝ)^2*(N:ℝ)^2 +
        16*(H:ℝ)*(N:ℝ)*(2+Real.log (2*(H:ℝ))+Real.log (2*(N:ℝ))) := by
  have hHp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  apply le_trans _ (PSScratch.HBSpacing.hb_spacing_lemma hg hg1 (div_nonneg hV (by positivity)) H N hH hN)
  rw [closePairCount_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun p => ((p.1.1,p.2.1),(p.2.2,p.1.2)))
  · rintro ⟨⟨h,n⟩,k,m⟩ hp
    simp only [mem_coe,mem_filter,mem_product,shiftBlock] at hp ⊢
    obtain ⟨⟨⟨hh,hn⟩,hk,hm⟩,hp⟩ := hp
    refine ⟨⟨⟨hh,hk⟩,hm,hn⟩,?_⟩
    have hk' : (H:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
    have hkpos := hHp.trans_le hk'
    have hnpos := hNp.trans_le hn'
    have hden : (H:ℝ)*(N:ℝ)^γ ≤ (k:ℝ)*(n:ℝ)^γ :=
      mul_le_mul hk' (Real.rpow_le_rpow hNp.le hn' hg.le) (by positivity) hkpos.le
    have he : (h:ℝ)/k-((m:ℝ)/n)^γ = ((h:ℝ)*(n:ℝ)^γ-(k:ℝ)*(m:ℝ)^γ)/((k:ℝ)*(n:ℝ)^γ) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hnpos.le]
      field_simp
    rw [he,abs_div,abs_of_pos (by positivity : 0 < (k:ℝ)*(n:ℝ)^γ)]
    exact (div_le_div_of_nonneg_right hp (by positivity)).trans
      (div_le_div_of_nonneg_left hV (by positivity) hden)
  · rintro ⟨⟨q,m⟩,q',m'⟩ _ ⟨⟨k,n⟩,k',n'⟩ _ h
    simpa only [Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using h

/-- The size of a power difference on the support of the symmetric shift. -/
theorem shiftBlock_shift_bounds {γ : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    {Q M : ℕ} (hQ : 0 < Q) (hQM : 4*Q ≤ M) {z : ℕ × ℕ} (hz : z ∈ shiftBlock Q M) :
    0 ≤ symmetricShift γ z.1 z.2 ∧ symmetricShift γ z.1 z.2 ≤
      8*(Q:ℝ)*(M:ℝ)^(γ-1) := by
  obtain ⟨hq,hm⟩ := mem_product.mp hz
  have hq₀ : 0 < (z.1:ℝ) := by exact_mod_cast hQ.trans_le (mem_Ico.mp hq).1
  have hq₁ : (z.1:ℝ) < 2*Q := by exact_mod_cast (mem_Ico.mp hq).2
  have hm₀ : (M:ℝ) ≤ z.2 := by exact_mod_cast (mem_Ioc.mp hm).1.le
  have hQM' : 4*(Q:ℝ) ≤ M := by exact_mod_cast hQM
  have hM : 0 < (M:ℝ) := by linarith only [hQM',hq₀,hq₁]
  have hleft : (M:ℝ)/2 ≤ (z.2:ℝ)-z.1 := by linarith only [hQM',hq₁,hm₀]
  have hleftpos : 0 < (z.2:ℝ)-z.1 := by linarith only [hM,hleft]
  have hab : (z.2:ℝ)-z.1 < (z.2:ℝ)+z.1 := by linarith only [hq₀]
  let D := fun t : ℝ => γ*t^(γ-1)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun r : ℝ => r^γ) (D t) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ D hab
    (fun u hu => (hd u (hleftpos.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hd u (hleftpos.trans hu.1))
  have htpos := hleftpos.trans ht.1
  have heq := (div_eq_iff (sub_pos.mpr hab).ne').mp he.symm
  have hdiff : symmetricShift γ z.1 z.2 = γ*t^(γ-1)*(2*z.1) := by
    dsimp [symmetricShift,D] at heq ⊢
    linear_combination heq
  have h2 : (1/2:ℝ) ≤ (2:ℝ)^(γ-1) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : (-1:ℝ) ≤ γ-1)
    norm_num only [Real.rpow_neg_one,one_div] at h ⊢
    exact h
  have htbound : t^(γ-1) ≤ 2*(M:ℝ)^(γ-1) := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ)<(M:ℝ)/2) (hleft.trans ht.1.le)
      (by linarith : γ-1 ≤ 0)).trans
    rw [Real.div_rpow hM.le (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM.le (γ-1))]
  rw [hdiff]
  refine ⟨by positivity,?_⟩
  have hγt := mul_le_of_le_one_left (Real.rpow_nonneg htpos.le (γ-1)) hg1.le
  have hb := mul_le_mul (hγt.trans htbound) (by linarith : 2*(z.1:ℝ) ≤ 4*Q)
    (by positivity) (by positivity : 0 ≤ 2*(M:ℝ)^(γ-1))
  linarith only [hb]

theorem shiftBlock_product_bounds {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    {H N : ℕ} {z : ℕ × ℕ} (hz : z ∈ shiftBlock H N) :
    0 ≤ (z.1:ℝ)*(z.2:ℝ)^γ ∧ (z.1:ℝ)*(z.2:ℝ)^γ ≤ 4*(H:ℝ)*(N:ℝ)^γ := by
  obtain ⟨hh,hn⟩ := mem_product.mp hz
  have hh' : (z.1:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hh).2.le
  have hn' : (z.2:ℝ) ≤ 2*N := by exact_mod_cast (mem_Ioc.mp hn).2
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hn' hg.le
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hp
  have h2 : (2:ℝ)^γ ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg1
  have hprod := mul_le_mul hh' (hp.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
    (by positivity : 0 ≤ (z.2:ℝ)^γ) (by positivity : 0 ≤ 2*(H:ℝ))
  exact ⟨by positivity, by linarith only [hprod]⟩

/-- The unequal-shift block in the Fouvry-Iwaniec argument, with both
    near-pair factors evaluated. -/
theorem fouvryIwaniec_shift_block {γ : ℝ} (hg : 0 < γ) (hg1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M Q H N : ℕ), 0 < Q → 4*Q ≤ M → (Q:ℝ)^5 ≤ (M:ℝ)^3 →
    1 ≤ H → 1 ≤ N → ∀ (a b : ℕ × ℕ → ℂ), (∀ i ∈ shiftBlock Q M, ‖a i‖ ≤ 1) →
    (∀ j ∈ shiftBlock H N, ‖b j‖ ≤ 1) →
    let X := 8*(Q:ℝ)*(M:ℝ)^(γ-1)
    let Y := 4*(H:ℝ)*(N:ℝ)^γ
    let Δ := (1/Y)/((Q:ℝ)*(M:ℝ)^(γ-1))
    ‖∑ i ∈ shiftBlock Q M, a i*(∑ j ∈ shiftBlock H N, b j*
        eK (symmetricShift γ i.1 i.2*((j.1:ℝ)*(j.2:ℝ)^γ)))‖ ≤
      Real.exp (2*Real.pi)*√((C*(1+Real.log (2*(M:ℝ)))^3*((M:ℝ)*Q+Δ*((M:ℝ)*Q)^2))*
        (6*(2*X*Y+1)*(1+Real.log (2*X*Y+2))*((256/γ)*((1/X)/((H:ℝ)*(N:ℝ)^γ))*(H:ℝ)^2*(N:ℝ)^2+
          16*(H:ℝ)*(N:ℝ)*(2+Real.log (2*(H:ℝ))+Real.log (2*(N:ℝ)))))) := by
  obtain ⟨C,hC,hcard⟩ := fouvryIwaniec_spacing_three_fifths hg hg1
  refine ⟨C,hC,?_⟩
  intro M Q H N hQ hQM hpow hH hN a b ha hb X Y Δ
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hMr : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hdelta : Δ*(Q:ℝ)*(M:ℝ)^(γ-1) = 1/Y := by dsimp [Δ]; field_simp
  have hx := hcard hQ (by omega : Q ≤ M) hpow (by dsimp [Δ]; positivity : 0 ≤ Δ)
  rw [hdelta] at hx
  have hx' := (shiftBlock_close_le M Q γ (1/Y)).trans hx
  have hy := shiftBlock_product_close hg hg1.le (by positivity : 0 ≤ 1/X) H N hH hN
  apply (double_large_sieve _ _ _ _ a b hX hY (fun _ hi => shiftBlock_shift_bounds hg hg1 hQ hQM hi)
    (fun _ hj => shiftBlock_product_bounds hg hg1.le hj) ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.sqrt_le_sqrt
  have hlog := Real.log_nonneg (by linarith only [mul_pos hX hY] : 1 ≤ 2*X*Y+2)
  have hcoef : 0 ≤ 6*(2*X*Y+1)*(1+Real.log (2*X*Y+2)) := by positivity
  exact mul_le_mul hx' (mul_le_mul_of_nonneg_left hy hcoef)
    (mul_nonneg hcoef (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    ((sum_nonneg fun _ _ => Nat.cast_nonneg _).trans hx')

end
end RivatSargos2001
