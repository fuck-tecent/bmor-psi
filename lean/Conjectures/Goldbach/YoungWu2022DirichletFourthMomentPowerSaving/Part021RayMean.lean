import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Calculus
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

-- RayMean
section
open Finset Real
namespace YoungWu
open private hz_coeff_weight from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

noncomputable def hurwitzRayCoeffTerm (u b c : ℝ) (j : Fin 5) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius (n+1):ℝ)/((n+1:ℕ):ℝ)^2*hurwitzRayCoeff u b c (log (n+1:ℕ)) j

noncomputable def hurwitzRayMean (u b c : ℝ) (j : Fin 5) : ℝ :=
  ∑' n,hurwitzRayCoeffTerm u b c j n

theorem hurwitz_ray_coeff_summable (u b c : ℝ) (j : Fin 5) :
    Summable (hurwitzRayCoeffTerm u b c j) := by
  obtain ⟨B,bp,h⟩ := hurwitz_ray_coeff_growth u b c j
  have s : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(7/4:ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  apply Summable.of_norm_bounded (s.mul_left (B*17^4))
  intro n
  exact hz_coeff_weight _ bp h (by omega : 1≤n+1)

theorem hurwitz_ray_mean_tail (u b c : ℝ) (j : Fin 5) :
    ∃ C : ℝ,0≤C ∧ ∀ Y : ℝ,1≤Y →
      |(∑ k∈Icc 1 ⌊Y^(1/7:ℝ)⌋₊,(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2*
        hurwitzRayCoeff u b c (log k) j)-hurwitzRayMean u b c j|≤C*Y^(-(1/14:ℝ)) := by
  obtain ⟨B,bp,h⟩ := hurwitz_ray_coeff_growth u b c j
  let D := B*17^4
  have dp : 0≤D := by dsimp [D];positivity
  let v (n : ℕ) := ((n+1:ℕ):ℝ)^(-(5/4:ℝ))
  have vs : Summable v := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  refine ⟨D*∑' n,v n,mul_nonneg dp (tsum_nonneg (fun n => rpow_nonneg (Nat.cast_nonneg _) _)),fun Y yp => ?_⟩
  let N := ⌊Y^(1/7:ℝ)⌋₊
  let f := hurwitzRayCoeffTerm u b c j
  have xp := zero_lt_one.trans_le yp
  have cut : Y^(1/7:ℝ)≤((N+1:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (Y^(1/7:ℝ))).le
  have eq (t : ℕ) : (∑ k∈Icc 1 t,(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2*hurwitzRayCoeff u b c (log k) j)=∑ n∈range t,f n := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_Icc_succ_top (by omega : 1≤t+1),sum_range_succ,ih];rfl
  change |(∑ k∈Icc 1 N,_)-∑' n,f n|≤_
  rw [eq,←(hurwitz_ray_coeff_summable u b c j).sum_add_tsum_nat_add N,sub_add_cancel_left,abs_neg]
  have bound (n : ℕ) : ‖f (n+N)‖ ≤ (D*Y^(-(1/14:ℝ)))*v n := by
    let k := n+N+1
    have kp : 0<(k:ℝ) := by dsimp [k];positivity
    have ku : Y^(1/7:ℝ)≤(k:ℝ) := cut.trans (by exact_mod_cast (show N+1≤k by dsimp [k];omega))
    have a : (k:ℝ)^(-(1/2:ℝ))≤Y^(-(1/14:ℝ)) := by
      apply (rpow_le_rpow_of_nonpos (rpow_pos_of_pos xp (1/7:ℝ)) ku (by norm_num : -(1/2:ℝ) ≤ 0)).trans_eq
      rw [←rpow_mul xp.le];norm_num
    have b : (k:ℝ)^(-(5/4:ℝ))≤v n := rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast (show n+1 ≤ k by dsimp [k];omega)) (by norm_num)
    apply (hz_coeff_weight _ bp h (by dsimp [k];omega : 1≤k)).trans
    change D*(k:ℝ)^(-(7/4:ℝ))≤_
    rw [show -(7/4:ℝ)= -(1/2:ℝ)+(-(5/4:ℝ)) by norm_num,rpow_add kp,mul_assoc D]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a b (rpow_nonneg kp.le _) (rpow_nonneg xp.le _)) dp
  exact (tsum_of_norm_bounded (vs.hasSum.mul_left (D*Y^(-(1/14:ℝ)))) bound).trans_eq (by ring)

theorem hurwitz_ray_mean_four (u β c : ℝ) :
    hurwitzRayMean u β c 4=(6/Real.pi^2)*hurwitzRayHyperbolicLeading β := by
  let f (n : ℕ) := (ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2
  have sm : HasSum f (6/Real.pi^2) := hurwitz_moebius_density
  have seq := sm.summable.sum_add_tsum_nat_add 1
  have ee : (∑' n : ℕ,f (n+1))=6/Real.pi^2 := by simpa [f,sm.tsum_eq] using seq
  dsimp only [hurwitzRayMean,hurwitzRayCoeffTerm];simp_rw [hurwitz_ray_coeff_four]
  change (∑' n : ℕ,f (n+1)*hurwitzRayHyperbolicLeading β)=_
  rw [tsum_mul_right,ee]

theorem hurwitz_ray_model_mean_error (u β c : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ P : ℝ,1≤P →
    |(∑ d∈Icc 1 ⌊P^(1/7:ℝ)⌋₊,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2*
      hurwitzRayHyperbolicPolynomial (u-2*log d+log P) c (β*log P-2*log d))-
        ∑ j : Fin 5,hurwitzRayMean u β c j*(log P)^j.val|≤C*(1+log P)^4*P^(-(1/14:ℝ)) := by
  choose C cz h using hurwitz_ray_mean_tail u β c
  refine ⟨∑ j : Fin 5,C j,sum_nonneg (fun j _ => cz j),fun P p1 => ?_⟩
  have lp := log_nonneg p1
  have w1 : 1≤1+log P := by linarith
  simp_rw [hurwitz_ray_coeff_expand,mul_sum]
  rw [sum_comm,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [sum_mul,sum_mul]
  apply sum_le_sum;intro j _
  have eq : (∑ d∈Icc 1 ⌊P^(1/7:ℝ)⌋₊,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2*(hurwitzRayCoeff u β c (log d) j*(log P)^j.val))-
       hurwitzRayMean u β c j*(log P)^j.val =
       ((∑ d∈Icc 1 ⌊P^(1/7:ℝ)⌋₊,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2*hurwitzRayCoeff u β c (log d) j)-hurwitzRayMean u β c j)*(log P)^j.val := by
    rw [sub_mul,sum_mul];simp_rw [mul_assoc]
  rw [eq,abs_mul,abs_of_nonneg (pow_nonneg lp j.val)]
  exact (mul_le_mul (h j P p1) ((pow_le_pow_left₀ lp (by linarith : log P≤1+log P) _).trans (pow_le_pow_right₀ w1 (by omega : j.val≤4)))
    (pow_nonneg lp _) (mul_nonneg (cz j) (Real.rpow_nonneg (zero_le_one.trans p1) _))).trans_eq (by ring)

end YoungWu
end

-- SquareModelEstimate
section
open Finset Real
namespace YoungWu

theorem hurwitz_square_model_exact (N : ℕ) (L c : ℝ) :
    (∑ z∈(Icc 1 N ×ˢ Icc 1 N),hurwitzLocalModel L c z)=
    hurwitzSquareValue L c (hurwitzLogHarmonic 0 N) (hurwitzLogHarmonic 1 N) (hurwitzLogHarmonic 2 N) := by
  let I := Icc 1 N
  let Q (i j : ℕ) := ∑ z∈I×ˢI,hurwitzLogTerm i z.1*hurwitzLogTerm j z.2
  have pair (i j : ℕ) : Q i j=hurwitzLogHarmonic i N*hurwitzLogHarmonic j N := by
    dsimp only [Q,hurwitzLogHarmonic,I];simp only [sum_product,←mul_sum,←sum_mul]
  have M : hurwitzSquareValue L c (hurwitzLogHarmonic 0 N) (hurwitzLogHarmonic 1 N) (hurwitzLogHarmonic 2 N)=
      (L^2+c^2)*Q 0 0-2*L*Q 1 0-2*L*Q 0 1+Q 2 0+Q 0 2+2*Q 1 1 := by
    simp only [pair,hurwitzSquareValue];ring
  rw [M];dsimp only [Q,I];simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro z hz
  obtain ⟨hs,ks⟩ := mem_product.mp hz
  have hr : 0<(z.1:ℝ) := by exact_mod_cast (mem_Icc.mp hs).1
  have kr : 0<(z.2:ℝ) := by exact_mod_cast (mem_Icc.mp ks).1
  dsimp [hurwitzLocalModel,hurwitzLogTerm];field_simp;ring

set_option maxHeartbeats 1200000 in

theorem hurwitz_square_model_estimate :
    ∃ C : ℝ,0≤C ∧ ∀ L c X : ℝ,1≤X →
    let A (j : ℕ) := hurwitzLogMomentAt j (log X)+hurwitzStieltjes j
    |(∑ z∈Icc 1 ⌊X⌋₊ ×ˢ Icc 1 ⌊X⌋₊,hurwitzLocalModel L c z)-hurwitzSquareValue L c (A 0) (A 1) (A 2)|≤
      C*(1+|L|+|c|+log X)^8/X := by
  obtain ⟨D,d0,err⟩ := hurwitz_log_error_bounds
  let G := ∑ j∈range 3,|hurwitzStieltjes j|
  let K := 1+G+D
  let B := 2*K*D
  have g0 : 0≤G := sum_nonneg (fun _ _ => abs_nonneg _)
  have k0 : 0≤K := by dsimp [K];positivity
  have b0 : 0≤B := by dsimp [B];positivity
  refine ⟨10*B,by positivity,fun L c X x1 => ?_⟩
  intro A
  let H (j : ℕ) := hurwitzLogHarmonic j ⌊X⌋₊
  let W := 1+|L|+|c|+log X
  have l0 := log_nonneg x1
  have xp := zero_lt_one.trans_le x1
  have w1 : 1≤W := by dsimp [W];linarith [abs_nonneg L,abs_nonneg c]
  have w0 := zero_le_one.trans w1
  have wx : log X≤W := by dsimp [W];linarith [abs_nonneg L,abs_nonneg c]
  have m (j : ℕ) (jj : j≤2) : |hurwitzLogMomentAt j (log X)|≤W^3 := by
    have n1 : (1:ℝ)≤j+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [hurwitzLogMomentAt,abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) n1).trans ((pow_le_pow_left₀ l0 wx _).trans (pow_le_pow_right₀ w1 (by omega)))
  have ae (j : ℕ) (jj : j≤2) : |A j|≤(1+G)*W^3 := by
    have cg : |hurwitzStieltjes j|≤G := single_le_sum (fun k _ => abs_nonneg (hurwitzStieltjes k)) (mem_range.mpr (by omega : j<3))
    exact (abs_add_le ..).trans ((add_le_add (m j jj) (cg.trans (le_mul_of_one_le_right g0 (show 1≤W^3 from one_le_pow₀ w1)))).trans_eq (by ring))
  have de (j : ℕ) (jj : j≤2) : |H j-A j|≤D*W^2/X := by
    have low := (err j (by omega)).1 X x1
    have id : H j-A j=hurwitzUpperLogError j X := by dsimp [H,A,hurwitzUpperLogError,hurwitzLogMomentAt,hurwitzLogPrimitive];ring
    rw [id];apply low.trans
    rw [hurwitzLogEnvelope,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ xp.le
    apply mul_le_mul_of_nonneg_left _ d0
    apply (pow_le_pow_left₀ (by linarith : 0≤1+log X) (show 1+log X≤W by dsimp [W];linarith [abs_nonneg L,abs_nonneg c]) j).trans
    exact pow_le_pow_right₀ w1 jj
  have w23 : W^2≤W^3 := pow_le_pow_right₀ w1 (by decide)
  have full (j : ℕ) (jj : j≤2) : |H j|≤K*W^3 ∧ |A j|≤K*W^3 := by
    have h := (abs_sub_le (H j) (A j) 0)
    simp only [sub_zero] at h
    have ee := (de j jj).trans ((div_le_self (by positivity) x1).trans (mul_le_mul_of_nonneg_left w23 d0))
    obtain ⟨ha,hb⟩ := (show |H j|≤D*W^3+(1+G)*W^3 ∧ |A j|≤(1+G)*W^3 from ⟨h.trans (add_le_add ee (ae j jj)),ae j jj⟩)
    constructor
    · exact ha.trans_eq (by dsimp [K];ring)
    · exact hb.trans (mul_le_mul_of_nonneg_right (by dsimp [K];linarith) (by positivity))
  let E := B*W^5/X
  have ez : 0≤E := by dsimp [E];positivity
  have prod (i j : ℕ) (hi : i≤2) (hj : j≤2) : |H i*H j-A i*A j|≤E := by
    rw [show H i*H j-A i*A j=(H i-A i)*H j+A i*(H j-A j) by ring]
    apply (abs_add_le ..).trans;rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul (de i hi) (full j hj).1 (abs_nonneg _) (by positivity))
      (mul_le_mul (full i hi).2 (de j hj) (abs_nonneg _) (by positivity))).trans_eq
    dsimp [E,B];ring
  rw [hurwitz_square_model_exact]
  change |hurwitzSquareValue L c (H 0) (H 1) (H 2)-_|≤_
  let V (i j : ℕ) := H i*H j-A i*A j
  have sq : hurwitzSquareValue L c (H 0) (H 1) (H 2)-hurwitzSquareValue L c (A 0) (A 1) (A 2)=
      ((L^2+c^2)*V 0 0-4*L*V 0 1)+2*V 0 2+2*V 1 1 := by dsimp [hurwitzSquareValue,V];ring
  rw [sq]
  have p00 := prod 0 0 (by decide) (by decide)
  have p01 := prod 0 1 (by decide) (by decide)
  have p02 := prod 0 2 (by decide) (by decide)
  have p11 := prod 1 1 (by decide) (by decide)
  have LL : |L|≤W := by dsimp [W];linarith [abs_nonneg c]
  have cc : |c|≤W := by dsimp [W];linarith [abs_nonneg L]
  have w2 : W≤W^2 := by simpa using (pow_le_pow_right₀ w1 (by decide : 1≤2))
  have a : |(L^2+c^2)*V 0 0|≤(2*W^2)*E := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤L^2+c^2)]
    apply mul_le_mul _ p00 (abs_nonneg _) (by positivity)
    nlinarith [sq_abs L,sq_abs c,pow_le_pow_left₀ (abs_nonneg L) LL 2,pow_le_pow_left₀ (abs_nonneg c) cc 2]
  have b : |4*L*V 0 1|≤(4*W^2)*E := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (LL.trans w2) (by norm_num)) p01 (abs_nonneg _) (by positivity)
  have t (v : ℝ) (h : |v|≤E) : |2*v|≤(2*W^2)*E := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ w1)) h (abs_nonneg _) (by positivity)
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add a b)) (t _ p02))) (t _ p11)).trans
  calc
    _ = (10*B)*W^7/X := by dsimp [E];ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w1 (by decide : 7≤8)) (by positivity)) xp.le

end YoungWu
end

-- ProductDivisorError
section
open Finset Real
namespace YoungWu

private theorem all_grid_rough {P L c W : ℝ} {B M : ℕ} (p1 : 1≤P) (bp : (B:ℝ)≤P)
    (wl : 1+log P≤W) (budget : |L|+|c|+2*log P≤5*W) :
    |∑ z∈hurwitzProductAll B M,hurwitzLocalModel L c z|≤25*W^4 := by
  let A := hurwitzProductAll B M
  let I := Icc 1 B
  have l0 := log_nonneg p1
  have w0 : 0≤W := by linarith
  have h (n : ℕ) (hn : n∈I) : 0≤log (n:ℝ) ∧ log (n:ℝ)≤log P := by
    have nr : (1:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hn).1
    exact ⟨log_nonneg nr,log_le_log (zero_lt_one.trans_le nr) ((show (n:ℝ)≤B by exact_mod_cast (mem_Icc.mp hn).2).trans bp)⟩
  have row (z : ℕ×ℕ) (hz : z∈A) : |hurwitzLocalModel L c z| ≤ (5*W)^2*((z.1:ℝ)*z.2)⁻¹ := by
    obtain ⟨hi,ki⟩ := mem_product.mp (mem_filter.mp hz).1
    have H := h _ hi;have K := h _ ki
    have aa : |L-log z.1-log z.2|+|c|≤5*W := by
      have e := abs_sub L (log (z.1:ℝ)); have d := abs_sub (L-log z.1) (log (z.2:ℝ))
      rw [abs_of_nonneg H.1] at e;rw [abs_of_nonneg K.1] at d;linarith
    have bb := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) aa 2
    have term : (L-log z.1-log z.2)^2+c^2≤(5*W)^2 := by
      nlinarith [mul_nonneg (abs_nonneg (L-log z.1-log z.2)) (abs_nonneg c),sq_abs (L-log z.1-log z.2),sq_abs c]
    rw [hurwitzLocalModel,abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right term (by positivity)
  have harmonicB : (harmonic B:ℝ)≤W := by
    by_cases bn : B=0
    · simpa [bn] using w0
    have lr := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero bn) : 0<(B:ℝ)) bp
    exact (harmonic_le_one_add_log B).trans (by linarith)
  have har : ∑ n∈I,(n:ℝ)⁻¹=(harmonic B:ℝ) := by rw [harmonic_eq_sum_Icc];push_cast;rfl
  have mass : (∑ z∈A,((z.1:ℝ)*z.2)⁻¹)≤ W^2 := by
    calc
      _ ≤ ∑ z∈I×ˢI,((z.1:ℝ)*z.2)⁻¹ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
      _ = (harmonic B:ℝ)^2 := by rw [←har,pow_two,sum_mul_sum];simp [sum_product,mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by rw [←har];exact sum_nonneg (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg i))) harmonicB _
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum row).trans ?_)
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left mass (sq_nonneg _)).trans_eq (by ring)

private theorem moebius_abs {d : ℕ} (_dp : 0<d) :
    |(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2|≤ (d:ℝ)^(-(2:ℝ)) := by
  have h : |(ArithmeticFunction.moebius d:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  rw [abs_div,abs_of_nonneg (sq_nonneg (d:ℝ)),Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two,←one_div]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

end YoungWu
end

-- RayDivisorError
section
open Finset Real
namespace YoungWu


private theorem ray_redundant_cap {B M : ℕ} (mb : M≤B) : hurwitzProductAll B M=hurwitzProductAll M M := by
  ext z
  simp only [hurwitzProductAll,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨⟨h,hb⟩,⟨k,kb⟩⟩,s⟩
    exact ⟨⟨⟨h,(Nat.le_mul_of_pos_right _ k).trans s⟩,⟨k,(Nat.le_mul_of_pos_left _ h).trans s⟩⟩,s⟩
  · rintro ⟨⟨⟨h,hb⟩,⟨k,kb⟩⟩,s⟩
    exact ⟨⟨⟨h,hb.trans mb⟩,⟨k,kb.trans mb⟩⟩,s⟩

def HurwitzRayUnfilteredEstimate : Prop :=
  ∃ C : ℝ,0≤C ∧ ∀ {Y : ℝ},1≤Y → ∀ L c : ℝ,
    |(∑ z∈hurwitzProductAll ⌊Y⌋₊ ⌊Y⌋₊,hurwitzLocalModel L c z)-hurwitzRayHyperbolicPolynomial L c (log Y)|≤
      C*(hurwitzGridEnvelope L c Y)^8/sqrt Y

set_option maxHeartbeats 1500000 in
theorem hurwitz_ray_divisor_error (unfiltered : HurwitzRayUnfilteredEstimate) {β : ℝ} (hc : 2/7≤β) (β1 : β≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ u c P : ℝ,1≤P →
    |(∑ z∈hurwitzProductRegion ⌊P^β⌋₊ ⌊P^β⌋₊,hurwitzLocalModel (u+log P) c z)-
      ∑ d∈Icc 1 ⌊P^(1/7:ℝ)⌋₊,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2*
        hurwitzRayHyperbolicPolynomial (u-2*log d+log P) c (β*log P-2*log d)|≤
        C*(1+|u|+|c|+log P)^8*P^(-(1/14:ℝ)) := by
  classical
  obtain ⟨C,c0,grid⟩ := unfiltered
  let g (n : ℕ) := (n:ℝ)^(-(3/2:ℝ))
  have gn (n : ℕ) : 0≤g n := rpow_nonneg (Nat.cast_nonneg _) _
  have gs : Summable g := Real.summable_nat_rpow.mpr (by norm_num)
  let Z := C*5^8+25
  have z0 : 0≤Z := by dsimp [Z];positivity
  refine ⟨Z*∑' n,g n,mul_nonneg z0 (tsum_nonneg gn),fun u c P p1 => ?_⟩
  let W := 1+|u|+|c|+log P
  let Y := P^β;let T := P^(1/7:ℝ)
  let B := ⌊Y⌋₊;let M:=⌊Y⌋₊;let I := Icc 1 B
  let w (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2
  let U (d : ℕ) := ∑ z∈hurwitzProductAll (B/d) (M/d^2),hurwitzLocalModel (u+log P-2*log d) c z
  let Q (d : ℕ) := hurwitzRayHyperbolicPolynomial (u-2*log d+log P) c (β*log P-2*log d)
  let E := Z*W^8*P^(-(1/14:ℝ))
  have lp := log_nonneg p1;have pp := zero_lt_one.trans_le p1
  have yp : 0<Y := rpow_pos_of_pos pp β
  have tp : 0<T := rpow_pos_of_pos pp _
  have w1 : 1≤W := by dsimp [W];linarith [abs_nonneg u,abs_nonneg c]
  have ez : 0≤E := by dsimp [E];positivity
  have tx : T≤Y := rpow_le_rpow_of_exponent_le p1 (by linarith)
  have yP : Y≤P := (rpow_le_rpow_of_exponent_le p1 β1).trans_eq (rpow_one _)
  have each (d : ℕ) (hd : d∈I) : |w d*U d-(if d≤⌊T⌋₊ then w d*Q d else 0)|≤E*g d := by
    obtain ⟨dp,db⟩ := mem_Icc.mp hd
    have dr : (1:ℝ)≤d := by exact_mod_cast dp
    have d0 := zero_lt_one.trans_le dr
    have dx : (d:ℝ)≤Y := (Nat.le_floor_iff yp.le).mp db
    have dP := dx.trans yP
    have ld0 := log_nonneg dr;have ld := log_le_log d0 dP
    have wb := moebius_abs dp
    change |w d|≤_ at wb
    by_cases keep : d≤⌊T⌋₊
    · rw [ite_eq_left keep,←mul_sub,abs_mul]
      have dt : (d:ℝ)≤T := (Nat.le_floor_iff tp.le).mp keep
      have dsq : (d:ℝ)^2≤Y := by
        apply (pow_le_pow_left₀ d0.le dt 2).trans
        dsimp [T,Y];rw [←rpow_mul_natCast pp.le];apply rpow_le_rpow_of_exponent_le p1;push_cast;linarith
      have y1 : 1≤Y/(d:ℝ)^2 := (one_le_div (sq_pos_of_pos d0)).mpr dsq
      have md : M/d^2≤B/d := Nat.div_le_div_left (by nlinarith [Nat.mul_self_le_mul_self (by omega : 1≤d)] : d≤d^2) dp
      have ly : log (Y/(d:ℝ)^2)=β*log P-2*log d := by dsimp [Y];rw [log_div yp.ne' (sq_pos_of_pos d0).ne',log_rpow pp,log_pow];norm_num
      have bd := grid y1 (u+log P-2*log d) c
      have mdl : |U d-Q d|≤C*(5*W)^8*(P^(-(β/2))*d) := by
        have env : hurwitzGridEnvelope (u+log P-2*log d) c (Y/(d:ℝ)^2)≤5*W := by
          have ee := abs_sub (u+log P) (2*log (d:ℝ));have ff := abs_add_le u (log P)
          rw [abs_of_nonneg lp] at ff;rw [abs_of_nonneg (by positivity : 0≤2*log (d:ℝ))] at ee
          unfold hurwitzGridEnvelope;rw [ly];dsimp [W];nlinarith [mul_nonneg (sub_nonneg.mpr β1) lp,abs_nonneg u,abs_nonneg c]
        have posenv : 0≤hurwitzGridEnvelope (u+log P-2*log d) c (Y/(d:ℝ)^2) := by
          unfold hurwitzGridEnvelope;positivity [log_nonneg y1]
        have fee : (sqrt (Y/(d:ℝ)^2))⁻¹=P^(-(β/2))*d := by
          rw [sqrt_div yp.le,sqrt_sq d0.le,Real.sqrt_eq_rpow,show Y^(1/2:ℝ)=P^(β/2) by dsimp [Y];rw [←rpow_mul pp.le];congr 1;ring,
            rpow_neg pp.le];field_simp
        have bd2 := bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ posenv env 8) c0) (sqrt_nonneg _))
        rw [div_eq_mul_inv (C*(5*W)^8) (sqrt (Y/(d:ℝ)^2)),fee,ly,show (d:ℝ)^2=((d^2:ℕ):ℝ) by push_cast;rfl,Nat.floor_div_natCast,
          show u+log P-2*log d=u-2*log d+log P by ring] at bd2
        simpa only [U,Q,M,B,ray_redundant_cap md,show u+log P-2*log d=u-2*log d+log P by ring] using bd2
      have kcap : (d:ℝ)^(1/2:ℝ)≤P^(1/14:ℝ) := by
        apply (rpow_le_rpow d0.le dt (by norm_num)).trans_eq;dsimp [T];rw [←rpow_mul pp.le];norm_num
      have pw : P^(-(β/2))*(d:ℝ)^(1/2:ℝ)≤P^(-(1/14:ℝ)) := by
        apply (mul_le_mul_of_nonneg_left kcap (rpow_nonneg pp.le _)).trans
        rw [←rpow_add pp];exact rpow_le_rpow_of_exponent_le p1 (by linarith)
      apply (mul_le_mul wb mdl (abs_nonneg _) (rpow_nonneg d0.le _)).trans
      have dd : (d:ℝ)^(-(2:ℝ))*d=(d:ℝ)^(-(3/2:ℝ))*(d:ℝ)^(1/2:ℝ) := by
        rw [←rpow_add d0,show -(3/2:ℝ)+1/2= -2+1 by norm_num,rpow_add d0,rpow_one]
      calc
        _ = (C*5^8*W^8*g d)*(P^(-(β/2))*(d:ℝ)^(1/2:ℝ)) := by dsimp [g];linear_combination (C*(5*W)^8*P^(-(β/2)))*dd
        _ ≤ (Z*W^8*g d)*P^(-(1/14:ℝ)) := by gcongr;dsimp [Z];linarith
        _ = _ := by dsimp [E];ring
    · rw [ite_eq_right keep,sub_zero,abs_mul]
      have big : T≤(d:ℝ) := (Nat.lt_of_floor_lt (by omega : ⌊T⌋₊<d)).le
      have f := rpow_le_rpow_of_nonpos tp big (by norm_num : -(1/2:ℝ)≤0)
      change (d:ℝ)^(-(1/2:ℝ))≤T^(-(1/2:ℝ)) at f
      have low : (d:ℝ)^(-(1/2:ℝ))≤P^(-(1/14:ℝ)) := f.trans_eq (by dsimp [T];rw [←rpow_mul pp.le];norm_num)
      have ru : |U d|≤25*W^4 := by
        apply all_grid_rough p1 ((show ((B/d:ℕ):ℝ)≤B by exact_mod_cast Nat.div_le_self B d).trans ((Nat.floor_le yp.le).trans yP))
        · dsimp [W];linarith [abs_nonneg c,abs_nonneg u]
        · have e:=abs_sub (u+log P) (2*log (d:ℝ));have e2:=abs_add_le u (log P)
          rw [abs_of_nonneg lp] at e2;rw [abs_of_nonneg (by positivity : 0≤2*log (d:ℝ))] at e
          dsimp [W];linarith [abs_nonneg c,abs_nonneg u]
      apply (mul_le_mul wb ru (abs_nonneg _) (rpow_nonneg d0.le _)).trans
      rw [show -(2:ℝ)= -(1/2:ℝ)+(-(3/2:ℝ)) by norm_num,rpow_add d0]
      calc
        _ = (25*W^4*g d)*(d:ℝ)^(-(1/2:ℝ)) := by dsimp [g];ring
        _ ≤ (Z*W^8*g d)*P^(-(1/14:ℝ)) := by
          have z : 25≤Z := by dsimp [Z];linarith only [mul_nonneg c0 (show (0:ℝ)≤5^8 by norm_num)]
          have ppw := pow_le_pow_right₀ w1 (by decide : 4≤8)
          gcongr
        _ = _ := by dsimp [E];ring
  have filt : I.filter (fun d => d≤⌊T⌋₊)=Icc 1 ⌊T⌋₊ := by
    ext d;simp only [I,mem_filter,mem_Icc];have le:=Nat.floor_mono tx;change _≤B at le;omega
  have eq : (∑ d∈I,if d≤⌊T⌋₊ then w d*Q d else 0)=∑ d∈Icc 1 ⌊T⌋₊,w d*Q d := by rw [←sum_filter,filt]
  rw [hurwitz_product_primitive_sum]
  change |(∑ d∈I,w d*U d)-∑ d∈Icc 1 ⌊T⌋₊,w d*Q d|≤_
  rw [←eq,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum each).trans ?_)
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (gs.sum_le_tsum I (fun n _ => gn n)) ez).trans_eq (by dsimp [E];ring)

end YoungWu
end

-- RayCoeffBound
section
open Real Finset
namespace YoungWu

theorem hurwitz_ray_row_coeff_bound :
    ∃ K : ℝ,0≤K ∧ ∀ L c Y : ℝ,1≤Y → ∀ j : Fin 4,
    |hurwitzRayRowCoeff L c (log Y) j|≤K*(hurwitzGridEnvelope L c Y)^3 := by
  let g := hurwitzStieltjes
  let G := 1+|g 0|+|g 1|+|g 2|
  have g1 : 1≤G := by dsimp [G];linarith [abs_nonneg (g 0),abs_nonneg (g 1),abs_nonneg (g 2)]
  have gp := zero_le_one.trans g1
  refine ⟨9*G^3,by positivity,?_⟩
  intro L c Y y1 j
  let b := log Y
  let R := hurwitzGridEnvelope L c Y
  let S := G*R
  have b0 : 0≤b := log_nonneg y1
  have r1 : 1≤R := by dsimp [R,hurwitzGridEnvelope];linarith [abs_nonneg L,abs_nonneg c,log_nonneg y1]
  have r0 := zero_le_one.trans r1
  have rs : R≤S := le_mul_of_one_le_left r0 g1
  have gs : G≤S := le_mul_of_one_le_right gp r1
  have s1 := r1.trans rs
  have s0 := zero_le_one.trans s1
  have lS : |L|≤S := by apply le_trans _ rs;dsimp [R,hurwitzGridEnvelope];linarith [log_nonneg y1,abs_nonneg c]
  have cS : |c|≤S := by apply le_trans _ rs;dsimp [R,hurwitzGridEnvelope];linarith [log_nonneg y1,abs_nonneg L]
  have bS : |b|≤S := by rw [abs_of_nonneg b0];apply le_trans _ rs;dsimp [b,R,hurwitzGridEnvelope];linarith [abs_nonneg L,abs_nonneg c]
  have lb : |L-b|≤S := by apply (abs_sub _ _).trans;rw [abs_of_nonneg b0];apply le_trans _ rs;dsimp [b,R,hurwitzGridEnvelope];linarith [abs_nonneg c]
  have g0S : |g 0|≤S := by apply le_trans _ gs;dsimp [G];linarith [abs_nonneg (g 1),abs_nonneg (g 2)]
  have g1S : |g 1|≤S := by apply le_trans _ gs;dsimp [G];linarith [abs_nonneg (g 0),abs_nonneg (g 2)]
  have g2S : |g 2|≤S := by apply le_trans _ gs;dsimp [G];linarith [abs_nonneg (g 1),abs_nonneg (g 0)]
  have s13 : S≤S^3 := by simpa only [pow_one] using pow_le_pow_right₀ s1 (by decide : 1≤3)
  have s23 := pow_le_pow_right₀ s1 (by decide : 2≤3)
  have single {u : ℝ} (a : |u|≤S) := abs_le.mp (a.trans s13)
  have pair {u v : ℝ} (a : |u|≤S) (b : |v|≤S) : -S^3≤u*v ∧ u*v≤S^3 := by
    apply abs_le.mp;rw [abs_mul]
    exact (mul_le_mul a b (abs_nonneg _) s0).trans (by simpa only [pow_two] using s23)
  have triple {u v w : ℝ} (a : |u|≤S) (b : |v|≤S) (c : |w|≤S) : -S^3≤u*v*w ∧ u*v*w≤S^3 := by
    apply abs_le.mp;rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul a b (abs_nonneg _) s0) c (abs_nonneg _) (mul_nonneg s0 s0)).trans_eq (by ring)
  have T := triple lS lS lS
  have U := triple lb lb lb
  have V := triple cS cS bS
  have P := triple lS lS g0S
  have Q := triple cS cS g0S
  have A := pair lS g1S
  have B := single g2S
  have H := pair lS g0S
  have D := single g1S
  have v := pair cS cS
  have w := pair lS lS
  have u := single lS
  have g₀ := single g0S
  have s03 := one_le_pow₀ (n:=3) s1
  have top : |hurwitzRayRowCoeff L c b j|≤9*S^3 := by
    fin_cases j
    · change |(L^3-(L-b)^3)/3+c^2*b+(L^2+c^2)*g 0-2*L*g 1+g 2|≤_
      rw [abs_le];constructor <;> linarith only [T.1,T.2,U.1,U.2,V.1,V.2,P.1,P.2,Q.1,Q.2,A.1,A.2,B.1,B.2,s03]
    · change |-L^2-c^2-2*L*g 0+2*g 1|≤_
      rw [abs_le];constructor <;> linarith only [v.1,v.2,w.1,w.2,H.1,H.2,D.1,D.2,s03]
    · change |L+g 0|≤_
      rw [abs_le];constructor <;> linarith only [u.1,u.2,g₀.1,g₀.2,s03]
    · change |(-1/3:ℝ)|≤_
      rw [abs_of_neg (by norm_num)];linarith
  exact top.trans_eq (by dsimp only [S,R];ring)

end YoungWu
end

-- RayHalfEstimate
section
open Finset Real
namespace YoungWu

theorem hurwitz_ray_upper_error :
    ∃ D : ℝ,0≤D ∧ ∀ j : ℕ,j≤3 → ∀ {t x Y : ℝ}, 1≤t → t≤x → x≤Y → ∀ L c : ℝ,
    |hurwitzUpperLogError j x|≤ D*(hurwitzGridEnvelope L c Y)^3/t := by
  obtain ⟨D,dp,est⟩ := hurwitz_log_error_bounds
  refine ⟨D,dp,?_⟩
  intro j j3 t x Y t1 tx xy L c
  have x1 := t1.trans tx
  have x0 := zero_lt_one.trans_le x1
  have ly := log_nonneg (x1.trans xy)
  have r1 : 1≤hurwitzGridEnvelope L c Y := by dsimp [hurwitzGridEnvelope];linarith [abs_nonneg L,abs_nonneg c]
  have r : 1+log x≤hurwitzGridEnvelope L c Y := by
    unfold hurwitzGridEnvelope;linarith [abs_nonneg L,abs_nonneg c,log_le_log x0 xy]
  apply ((est j j3).1 x x1).trans
  dsimp only [hurwitzLogEnvelope]
  rw [←mul_div_assoc]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by linarith [log_nonneg x1]) r j).trans (pow_le_pow_right₀ r1 j3)) dp) x0.le).trans
  exact div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le t1) tx

private theorem half_id {L c Y : ℝ} {h : ℕ} (y0 : 0<Y) (hp : 0<(h:ℝ)) :
    hurwitzRayHalfRow L c Y h-(∑ j : Fin 4,hurwitzRayRowCoeff L c (log Y) j*(log h)^j.val) =
    ((L-log h)^2+c^2)*hurwitzUpperLogError 0 (Y/h)-
      2*(L-log h)*hurwitzUpperLogError 1 (Y/h)+hurwitzUpperLogError 2 (Y/h) := by
  let N := ⌊Y/h⌋₊
  have id : hurwitzRayHalfRow L c Y h =
      ((L-log h)^2+c^2)*hurwitzLogHarmonic 0 N-2*(L-log h)*hurwitzLogHarmonic 1 N+hurwitzLogHarmonic 2 N := by
    rw [hurwitzRayHalfRow,hurwitzLogHarmonic,hurwitzLogHarmonic,hurwitzLogHarmonic,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro k _
    dsimp only [hurwitzLogTerm];ring
  rw [id]
  simp only [hurwitzUpperLogError,hurwitzLogPrimitive,Real.log_div y0.ne' hp.ne',N]
  simp [hurwitzRayRowCoeff,Fin.sum_univ_succ];ring

theorem hurwitz_ray_half_row_bound :
    ∃ C : ℝ,0≤C ∧ ∀ {Y : ℝ},1≤Y → ∀ (L c : ℝ) {h : ℕ},h∈Icc 1 ⌊sqrt Y⌋₊ →
    |hurwitzRayHalfRow L c Y h-(∑ j : Fin 4,hurwitzRayRowCoeff L c (log Y) j*(log h)^j.val)|
      ≤ C*(hurwitzGridEnvelope L c Y)^5/sqrt Y := by
  obtain ⟨D,dp,est⟩ := hurwitz_ray_upper_error
  refine ⟨5*D,by positivity,?_⟩
  intro Y y1 L c h hh
  obtain ⟨h1,hs⟩ := mem_Icc.mp hh
  have h0 := Nat.cast_pos (α:=ℝ).mpr h1
  have hp : (1:ℝ)≤h := by exact_mod_cast h1
  have y0 := zero_lt_one.trans_le y1
  have sp := sqrt_pos.mpr y0
  have s1 := one_le_sqrt.mpr y1
  have hle := (Nat.le_floor_iff sp.le).mp hs
  have low : sqrt Y ≤ Y/h := (le_div_iff₀ h0).mpr (by
    apply (mul_le_mul_of_nonneg_left hle sp.le).trans_eq
    rw [←sq,Real.sq_sqrt y0.le])
  have high : Y/(h:ℝ)≤Y := div_le_self y0.le hp
  let R := hurwitzGridEnvelope L c Y
  have ly := log_nonneg y1
  have lh := log_nonneg hp
  have lhy := log_le_log h0 (hle.trans (low.trans high))
  have r1 : 1≤R := by dsimp [R,hurwitzGridEnvelope];linarith [abs_nonneg L,abs_nonneg c]
  have r0 := zero_le_one.trans r1
  have ca : |c|≤R := by dsimp [R,hurwitzGridEnvelope];linarith [abs_nonneg L]
  have la : |L-log h|≤R := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg lh];dsimp [R,hurwitzGridEnvelope];linarith [abs_nonneg c]
  let E := D*R^3/sqrt Y
  have e0 : 0≤E := by dsimp [E];positivity
  have er (j : ℕ) (j3 : j≤3) : |hurwitzUpperLogError j (Y/h)|≤E := est j j3 s1 low high L c
  have a : |(L-log h)^2+c^2|≤2*R^2 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have b := pow_le_pow_left₀ (abs_nonneg _) la 2
    have d := pow_le_pow_left₀ (abs_nonneg _) ca 2
    rw [sq_abs] at b d;linarith
  have b : |2*(L-log h)|≤2*R := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];gcongr
  rw [half_id y0 h0]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) (er 2 (by decide))).trans
  rw [abs_mul,abs_mul]
  have m0 := mul_le_mul a (er 0 (by decide)) (abs_nonneg _) (by positivity : 0≤2*R^2)
  have m1 := mul_le_mul b (er 1 (by decide)) (abs_nonneg _) (by positivity : 0≤2*R)
  apply (add_le_add (add_le_add m0 m1) le_rfl).trans
  have r2 : R≤R^2 := by simpa only [pow_two] using le_mul_of_one_le_right r0 r1
  have e1 := mul_le_mul_of_nonneg_right r2 e0
  have e2 := mul_le_mul_of_nonneg_right (r1.trans r2) e0
  change 2*R^2*E+2*R*E+E≤5*D*R^5/sqrt Y
  calc
    _ ≤ 5*R^2*E := by linarith only [e1,e2]
    _ = _ := by dsimp only [E];ring

end YoungWu
end

-- RayGridEstimate
section
open Finset Real
namespace YoungWu

theorem hurwitz_ray_grid_estimate :
    ∃ C : ℝ,0≤C ∧ ∀ {Y : ℝ},1≤Y → ∀ L c : ℝ,
    |(∑ z∈hurwitzProductAll ⌊Y⌋₊ ⌊Y⌋₊,hurwitzLocalModel L c z)-
      hurwitzRayHyperbolicPolynomial L c (log Y)|≤C*(hurwitzGridEnvelope L c Y)^8/sqrt Y := by
  obtain ⟨A,ap,row⟩ := hurwitz_ray_half_row_bound
  obtain ⟨B,bp,upper⟩ := hurwitz_ray_upper_error
  obtain ⟨K,kp,coeff⟩ := hurwitz_ray_row_coeff_bound
  obtain ⟨D,dp,square⟩ := hurwitz_square_model_estimate
  refine ⟨2*(A+4*K*B)+D,by positivity,?_⟩
  intro Y y1 L c
  let X := sqrt Y
  let W := hurwitzGridEnvelope L c Y
  let I := Icc 1 ⌊X⌋₊
  let V (j : Fin 4) := hurwitzRayRowCoeff L c (log Y) j
  let T (j : ℕ) := hurwitzLogMomentAt j (log Y/2)+hurwitzStieltjes j
  let P := ∑ j : Fin 4,V j*T j
  let G := ∑ j : Fin 4,V j*hurwitzLogHarmonic j ⌊X⌋₊
  let S := ∑ z∈I×ˢI,hurwitzLocalModel L c z
  let Q := hurwitzSquareValue L c (T 0) (T 1) (T 2)
  have y0 := zero_lt_one.trans_le y1
  have x1 : 1≤X := one_le_sqrt.mpr y1
  have x0 := zero_lt_one.trans_le x1
  have xs : X^2=Y := Real.sq_sqrt y0.le
  have xy : X≤Y := by nlinarith [mul_nonneg x0.le (sub_nonneg.mpr x1)]
  have lx := log_nonneg x1
  have ly := log_nonneg y1
  have logxy := log_le_log x0 xy
  have w1 : 1≤W := by dsimp [W,hurwitzGridEnvelope];linarith [abs_nonneg L,abs_nonneg c]
  have w0 := zero_le_one.trans w1
  have wx : 1+log X≤W := by dsimp [W,hurwitzGridEnvelope];linarith [abs_nonneg L,abs_nonneg c]
  have sl : log X= log Y/2 := log_sqrt y0.le
  have hb : (∑ h∈I,(h:ℝ)⁻¹)≤W := by
    have t := harmonic_le_one_add_log ⌊X⌋₊
    rw [harmonic_eq_sum_Icc] at t;push_cast at t
    apply t.trans
    have n1 : 1≤⌊X⌋₊ := Nat.le_floor (by simpa using x1 : ((1:ℕ):ℝ)≤X)
    exact (add_le_add_right (log_le_log (Nat.cast_pos.mpr n1) (Nat.floor_le x0.le)) 1).trans wx
  have unfoldG : G=∑ h∈I,(∑ j : Fin 4,V j*(log h)^j.val)/h := by
    dsimp only [G,hurwitzLogHarmonic]
    simp_rw [mul_sum,Finset.sum_div];rw [sum_comm]
    apply sum_congr rfl;intro h _;apply sum_congr rfl;intro j _
    unfold hurwitzLogTerm;ring
  have h1 : |hurwitzRayHalfSum L c Y-G|≤A*W^6/X := by
    rw [unfoldG]
    change |(∑ h∈I,hurwitzRayHalfRow L c Y h/h)-∑ h∈I,(∑ j : Fin 4,V j*(log h)^j.val)/h|≤_
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have each (h : ℕ) (hh : h∈I) :
        |hurwitzRayHalfRow L c Y h/h-(∑ j : Fin 4,V j*(log h)^j.val)/h|≤(A*W^5/X)*(h:ℝ)⁻¹ := by
      rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg h : 0≤(h:ℝ)),←div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (row y1 L c hh) (Nat.cast_nonneg _)
    apply (sum_le_sum each).trans
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  have h2 : |G-P|≤4*K*B*W^6/X := by
    dsimp only [G,P];rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have each (j : Fin 4) : |V j*hurwitzLogHarmonic j ⌊X⌋₊-V j*T j|≤K*B*W^6/X := by
      rw [←mul_sub,abs_mul]
      have er := upper j (by omega) x1 le_rfl xy L c
      have e : |hurwitzLogHarmonic j ⌊X⌋₊-T j|≤B*W^3/X := by
        convert er using 2
        unfold T hurwitzUpperLogError hurwitzLogPrimitive hurwitzLogMomentAt;rw [sl];ring
      exact (mul_le_mul (coeff L c Y y1 j) e (abs_nonneg _) (by positivity)).trans_eq (by dsimp [W];ring)
    apply (sum_le_sum (fun j _ => each j)).trans_eq
    simp;ring
  have half : |hurwitzRayHalfSum L c Y-P|≤(A+4*K*B)*W^8/X := by
    apply (abs_sub_le _ G _).trans ((add_le_add h1 h2).trans ?_)
    rw [show A*W^6/X+4*K*B*W^6/X=(A+4*K*B)*W^6/X by ring]
    gcongr;norm_num
  have sqb : |S-Q|≤D*W^8/X := by
    have H := square L c X x1
    dsimp only at H
    rw [sl] at H
    apply H.trans
    have upperR : 1+|L|+|c|+log X≤W := by dsimp [W,hurwitzGridEnvelope];linarith
    have lowR : 0≤1+|L|+|c|+log X := by linarith [abs_nonneg L,abs_nonneg c]
    rw [←sl];gcongr
  rw [hurwitz_ray_hyperbola_split y1]
  change |(2*hurwitzRayHalfSum L c Y-S)-(2*P-Q)|≤(2*(A+4*K*B)+D)*W^8/X
  rw [show (2*hurwitzRayHalfSum L c Y-S)-(2*P-Q)=2*(hurwitzRayHalfSum L c Y-P)-(S-Q) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left half (by norm_num : (0:ℝ)≤2)) sqb).trans_eq (by ring)

end YoungWu
end

-- RayModelPolynomial
section
open Finset Real
namespace YoungWu

theorem hurwitz_ray_model_polynomial {β : ℝ} (hc : 2/7≤β) (β1 : β≤1) (u c : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ P : ℝ,1≤P →
    |(∑ z∈hurwitzProductRegion ⌊P^β⌋₊ ⌊P^β⌋₊,hurwitzLocalModel (u+log P) c z)-
      ∑ j : Fin 5,hurwitzRayMean u β c j*(log P)^j.val|≤
      C*(1+|u|+|c|+log P)^8*P^(-(1/14:ℝ)) := by
  obtain ⟨A,a0,H⟩ := hurwitz_ray_divisor_error hurwitz_ray_grid_estimate hc β1
  obtain ⟨B,b0,K⟩ := hurwitz_ray_model_mean_error u β c
  refine ⟨A+B,add_nonneg a0 b0,fun P p1 => ?_⟩
  let W := 1+|u|+|c|+log P
  have p0 := zero_le_one.trans p1
  have lp := log_nonneg p1
  have w1 : 1≤W := by dsimp [W];linarith [abs_nonneg u,abs_nonneg c]
  have w2 : 1+log P≤W := by dsimp [W];linarith [abs_nonneg u,abs_nonneg c]
  have pw := (pow_le_pow_left₀ (by linarith : 0≤1+log P) w2 4).trans (pow_le_pow_right₀ w1 (by decide : 4≤8))
  exact (abs_sub_le ..).trans ((add_le_add (H u c P p1) ((K P p1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pw b0) (rpow_nonneg p0 _)))).trans_eq (by ring))

theorem hurwitz_ray_model_prime_explicit {β : ℝ} (hc : 2/7≤β) (β1 : β≤1) (u c : ℝ) :
    HurwitzPrimeError (fun p _ => (∑ z∈hurwitzProductRegion ⌊(p:ℝ)^β⌋₊ ⌊(p:ℝ)^β⌋₊,
      hurwitzLocalModel (u+log p) c z)-hurwitzPolynomial (hurwitzRayMean u β c) p) := by
  obtain ⟨C,c0,H⟩ := hurwitz_ray_model_polynomial hc β1 u c
  intro ε ep
  let D := 1+|u|+|c|+8/ε
  have dp : 0<D := by dsimp [D];positivity
  refine ⟨(C+1)*D^8,by positivity,fun p _ pp => ?_⟩
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have pr := zero_lt_one.trans_le p1
  let R := (p:ℝ)^(ε/8)
  have r1 : 1≤R := one_le_rpow p1 (by positivity)
  have lp : log (p:ℝ)≤(8/ε)*R := by
    apply (log_le_rpow_div pr.le (by positivity : 0<ε/8)).trans_eq
    dsimp [R];field_simp
  have W : 1+|u|+|c|+log p ≤ D*R := by
    have h := le_mul_of_one_le_right (by positivity : 0≤1+|u|+|c|) r1
    dsimp [D];linarith only [h,lp]
  have h := H (p:ℝ) p1
  change |_ - ∑ j : Fin 5,hurwitzRayMean u β c j*(log p)^j.val|≤_
  apply h.trans
  have e : R^8=(p:ℝ)^ε := by dsimp [R];rw [←rpow_mul_natCast pr.le];congr 1;push_cast;ring
  calc
    _ ≤ (C+1)*(D*R)^8*(p:ℝ)^(-(1/14:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg pr.le _)
      exact mul_le_mul (by linarith only : C≤C+1) (pow_le_pow_left₀ (by positivity [log_nonneg p1]) W 8) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,e,show -(1/14:ℝ)+ε=ε+(-(1/14:ℝ)) by ring,rpow_add pr];ring

end YoungWu
end

-- ProductCriterion
section
open Finset Real
namespace YoungWu
open private hz_large_primes hz_poly_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem hurwitz_normalized_polynomial {G : (p : ℕ) → [Fact p.Prime] → ℝ} {a : Fin 5→ℝ}
    (H : HurwitzPrimeError (fun p _ => G p-hurwitzPolynomial a p)) :
    HurwitzPrimeError (fun p _ => ((p-1:ℕ):ℝ)/(p-2:ℕ)*G p-hurwitzPolynomial a p) := by
  apply hz_large_primes
  intro ε he
  obtain ⟨C,cp,K⟩ := H ε he
  let D := (∑ i : Fin 5,|a i|)*(1+6/(1/2:ℝ))^6
  have dp : 0≤D := by dsimp [D];positivity
  refine ⟨2*C+3*D,by positivity,fun p _ pl => ?_⟩
  let R := ((p-1:ℕ):ℝ)/(p-2:ℕ)
  have P : (128:ℝ)<p := by exact_mod_cast pl
  have pp : (1:ℝ)≤p := by linarith
  have p0 := zero_lt_one.trans_le pp
  have pm : 0<(p:ℝ)-2 := by linarith
  have id : R=((p:ℝ)-1)/((p:ℝ)-2) := by
    dsimp [R];rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_sub (by omega : 2≤p)];norm_num
  have r0 : 0≤R := by dsimp [R];positivity
  have rw2 : R≤2 := by rw [id,div_le_iff₀ pm];linarith
  have r1 : R-1=1/((p:ℝ)-2) := by rw [id];field_simp;ring
  have rb : |R-1|≤3/(p:ℝ) := by
    rw [r1,abs_of_nonneg (by positivity),div_le_div_iff₀ pm p0];linarith
  have pb := (hz_poly_bound a pp).trans (mul_le_mul_of_nonneg_left
    (hurwitz_log_six (by norm_num : (0:ℝ)<1/2) pp) (sum_nonneg (fun _ _ => abs_nonneg _)))
  have c1 := mul_le_mul rw2 (K p (by omega)) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  have c2 := mul_le_mul rb pb (abs_nonneg _) (by positivity)
  have f : (3/(p:ℝ))*((∑ i : Fin 5,|a i|)*((1+6/(1/2:ℝ))^6*(p:ℝ)^(1/2:ℝ)))=
      3*D*(p:ℝ)^(-(1/2:ℝ)) := by
    rw [show -(1/2:ℝ)=1/2-1 by norm_num,rpow_sub_one p0.ne'];dsimp [D];ring
  rw [f] at c2
  have pow := rpow_le_rpow_of_exponent_le pp (show -(1/2:ℝ)≤ -(1/14:ℝ)+ε by linarith)
  change |R*G p-hurwitzPolynomial a p|≤_
  rw [show R*G p-hurwitzPolynomial a p =
      R*(G p-hurwitzPolynomial a p)+(R-1)*hurwitzPolynomial a p by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg r0,add_mul]
  exact add_le_add (c1.trans_eq (by ring)) (c2.trans (mul_le_mul_of_nonneg_left pow (by positivity)))

end YoungWu
end

-- RayCollisionCriterion
section
open Real
namespace YoungWu

noncomputable def hurwitzNormalizedBucket (p : ℕ) (x : ℝ) := ((p-1:ℕ):ℝ)/(p-2:ℕ)*x

end YoungWu
end

-- RadialLineDerivative
section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzRadialLine (κ : ℕ) (x y : ℝ) :=
  (2*(Real.pi:ℂ))⁻¹*∫ t : ℝ,hurwitzRadialKernel κ 1 (vertical x t)*(y:ℂ)^(-vertical x t)

theorem hurwitz_radial_kernel_scale (κ : ℕ) (y : ℝ) (z : ℂ) :
    hurwitzRadialKernel κ 1 z*(y:ℂ)^(-z)=hurwitzRadialKernel κ y z := by
  simp only [hurwitzRadialKernel,hurwitzSecondIntegrand,hurwitzSecondNumerator,Complex.ofReal_one,Complex.one_cpow,mul_one]
  ring

theorem hurwitz_radial_line_integral (κ : ℕ) (x y : ℝ) : hurwitzRadialLine κ x y=
    (2*(Real.pi:ℂ))⁻¹*∫ t : ℝ,hurwitzRadialKernel κ y (vertical x t) := by
  simp only [hurwitzRadialLine,hurwitz_radial_kernel_scale]

theorem hurwitz_radial_line_derivative (κ : ℕ) {x : ℝ} (xmin : -(1/2)<x) (xn : x≠0)
    {B : ℝ} (b0 : 0≤B) (bb : ∀t,‖hurwitzRadialKernel κ 1 (vertical x t)‖≤B*Real.exp (-(1/2)*t^2)) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y → DifferentiableAt ℝ (hurwitzRadialLine κ x) y ∧
      ‖hurwitzRadialLine κ x y‖≤C*y^(-x) ∧ ‖(y:ℂ)*deriv (hurwitzRadialLine κ x) y‖≤C*y^(-x) := by
  let z := vertical x
  let K (t : ℝ) := hurwitzRadialKernel κ 1 (z t)
  let G (t : ℝ) := Real.exp (-(1/2)*t^2)
  let c := (2*(Real.pi:ℂ))⁻¹
  have vn (t : ℝ) : z t≠0 := fun e => xn (by simpa [z] using congrArg Complex.re e)
  have vc : Continuous z := by change Continuous (vertical x);unfold vertical;fun_prop
  have zlim (t : ℝ) : ‖z t‖≤|x|+|t| := by simpa [z] using Complex.norm_le_abs_re_add_abs_im (z t)
  have kc : Continuous K := by
    apply continuous_iff_continuousAt.mpr;intro t
    have A := (hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num) (z:=z t) (by simpa [z] using xmin)).continuousAt
    have a := (A.div (continuousAt_id.pow 2) (pow_ne_zero _ (vn t))).comp vc.continuousAt
    exact a.congr (Filter.Eventually.of_forall (fun u => hurwitz_radial_kernel_regular (vn u)))
  have gb : Integrable G := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
  have tg : Integrable (fun t : ℝ => |t| * G t) := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).norm
  have IK : Integrable (fun t => ‖K t‖) := (gb.const_mul B).mono' kc.norm.aestronglyMeasurable
    (.of_forall (fun t => by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using bb t))
  have IKZ : Integrable (fun t => ‖K t‖*‖z t‖) := by
    have dom := ((gb.const_mul |x|).add tg).const_mul B
    apply dom.mono' (kc.norm.mul vc.norm).aestronglyMeasurable (.of_forall fun t => ?_)
    change ‖‖K t‖*‖z t‖‖≤B*(|x| * G t + |t| * G t)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul (bb t) (zlim t) (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [G];ring)
  let M := ∫ t : ℝ,‖K t‖
  let L := ∫ t : ℝ,‖K t‖*‖z t‖
  have m0 : 0≤M := integral_nonneg (fun _ => norm_nonneg _)
  have l0 : 0≤L := integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let T := ‖c‖*(M+L)
  refine ⟨T,by dsimp [T];positivity,fun {y} hy => ?_⟩
  let F (u t : ℝ) := K t*(u:ℂ)^(-z t)
  let D (u t : ℝ) := K t*((-z t)*(u:ℂ)^(-z t-1))
  have fc (u : ℝ) (hu : 0<u) : Continuous (F u) := kc.mul (continuous_const.cpow vc.neg (fun _ => .inl (by simpa using hu)))
  have dc (u : ℝ) (hu : 0<u) : Continuous (D u) := kc.mul (vc.neg.mul (continuous_const.cpow (vc.neg.sub continuous_const) (fun _ => .inl (by simpa using hu))))
  have fn (u t : ℝ) (hu : 0<u) : ‖F u t‖=‖K t‖*u^(-x) := by
    rw [show F u t=K t*(u:ℂ)^(-z t) from rfl,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp [z]
  have dn (u t : ℝ) (hu : 0<u) : ‖D u t‖=(‖K t‖*‖z t‖)*u^(-x-1) := by
    dsimp only [D];rw [norm_mul,norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hu];simp only [sub_re,neg_re,z,vertical_re,one_re,mul_assoc]
  let I := Icc (y/2) (2*y)
  have Ip (u : ℝ) (h : u∈I) : 0<u := lt_of_lt_of_le (by linarith) h.1
  have In : I∈𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have fct : ContinuousOn (fun u : ℝ => u^(-x-1)) I := by
    intro u hu
    exact (Real.continuousAt_rpow_const _ _ (.inl (Ip u hu).ne')).continuousWithinAt
  obtain ⟨a,ha,am⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : y/2≤2*y)) fct
  have integ : Integrable (F y) := (IK.mul_const (y^(-x))).mono' (fc y hy).aestronglyMeasurable (.of_forall fun t => (fn y t hy).le)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) In
    (Filter.mem_of_superset In (fun u hu => (fc u (Ip u hu)).aestronglyMeasurable)) integ (dc y hy).aestronglyMeasurable
    (.of_forall (fun t u hu => (dn u t (Ip u hu)).le.trans (mul_le_mul_of_nonneg_left (am hu) (by positivity))))
    (IKZ.mul_const (a^(-x-1))) (.of_forall fun t u hu =>
      (hasDerivAt_ofReal_cpow_const (Ip u hu).ne' (neg_ne_zero.mpr (vn t))).const_mul (K t))
  have HD := H.2.const_mul c
  change HasDerivAt (hurwitzRadialLine κ x) (c* ∫ t : ℝ,D y t) y at HD
  refine ⟨HD.differentiableAt,?_,?_⟩
  · have est := norm_integral_le_of_norm_le (IK.mul_const (y^(-x))) (.of_forall fun t => (fn y t hy).le)
    rw [integral_mul_const] at est
    change ‖c*∫ t : ℝ,F y t‖≤_
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left est (norm_nonneg c)).trans
    dsimp only [T,M]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right l0) (Real.rpow_nonneg hy.le _)) (norm_nonneg c)
  · have est := norm_integral_le_of_norm_le (IKZ.mul_const (y^(-x-1))) (.of_forall fun t => (dn y t hy).le)
    rw [integral_mul_const] at est
    rw [HD.deriv,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    have powy : y*y^(-x-1)=y^(-x) := by
      calc
        _ = y^(1:ℝ)*y^(-x-1) := by rw [Real.rpow_one]
        _ = y^(-x) := by rw [←Real.rpow_add hy];congr 1;ring
    calc
      _ ≤ y*(‖c‖*(L*y^(-x-1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left est (norm_nonneg c)) hy.le
      _ = ‖c‖*(L*(y*y^(-x-1))) := by ring
      _ ≤ _ := by rw [powy];dsimp only [T];rw [mul_assoc];gcongr;linarith

end YoungWu
end

-- RadialRightLine
section
open Complex MeasureTheory
namespace YoungWu

private theorem radial_zeta_absolute :
    ∃ D : ℝ,0≤D ∧ ∀ {w : ℂ},3≤w.re → ‖riemannZeta w‖≤D := by
  let b (n : ℕ) := ‖LSeries.term 1 3 n‖
  have hb : Summable b := (LSeriesHasSum_one (s:=3) (by norm_num)).summable.norm
  refine ⟨∑' n,b n,tsum_nonneg (fun n => norm_nonneg _),?_⟩
  intro w hw
  have h := LSeriesHasSum_one (s:=w) (by linarith)
  rw [←h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans (h.summable.norm.tsum_le_tsum _ hb)
  intro n
  exact LSeries.norm_term_le_of_re_le_re 1 (s:=(3:ℂ)) (by simpa) n

theorem hurwitz_radial_right_bound (κ : ℕ) {A : ℝ} (hA : 1≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y → ∀ x t : ℝ,1≤x → x≤A →
    ‖hurwitzRadialKernel κ y (vertical x t)‖≤C*y^(-x)*Real.exp (-t^2) := by
  obtain ⟨D,dp,zeta⟩ := radial_zeta_absolute
  obtain ⟨C,cp,dec⟩ := hurwitz_second_strip_bound κ (by norm_num : -(1/2:ℝ)<1) hA (by norm_num : (0:ℝ)<1)
  refine ⟨2*D*C,by positivity,fun {y} hy x t xl xu => ?_⟩
  have z : 3≤((1:ℂ)+2*vertical x t).re := by simp;linarith
  have n : 1≤‖vertical x t‖ := xl.trans (by simpa using re_le_norm (vertical x t))
  rw [hurwitzRadialKernel,norm_mul,norm_mul];norm_num
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (zeta z) (by norm_num : (0:ℝ)≤2)) (dec hy x t xl xu n) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem hurwitz_radial_right_shift (κ : ℕ) {A y : ℝ} (hA : 1≤A) (hy : 0<y) :
    hurwitzRadialIntegral κ y=(2*(Real.pi:ℂ))⁻¹*∫ t : ℝ,hurwitzRadialKernel κ y (vertical A t) := by
  obtain ⟨C,cp,E⟩ := hurwitz_radial_right_bound κ hA
  let F := hurwitzRadialNumerator κ y
  let J (z : ℂ) := F z/z^2
  have vv (x t : ℝ) (xl : 1≤x) : vertical x t≠0 := by
    intro h;have := congrArg Complex.re h;simp at this;linarith
  have reg (x t : ℝ) (xl : 1≤x) : J (vertical x t)=hurwitzRadialKernel κ y (vertical x t) :=
    hurwitz_radial_kernel_regular (vv x t xl)
  have an {z : ℂ} (hz : 1≤z.re) : AnalyticAt ℂ J z :=
    (hurwitz_radial_numerator_analytic hy (by linarith)).div (analyticAt_id.pow 2)
      (pow_ne_zero _ (fun e => by simp [e] at hz;linarith))
  have gi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
  have cont (x : ℝ) (xl : 1≤x) : Continuous (fun t : ℝ => J (vertical x t)) := by
    have vc : Continuous (vertical x) := by unfold vertical;fun_prop
    exact continuous_iff_continuousAt.mpr (fun t => (an (z:=vertical x t) (by simpa using xl)).continuousAt.comp vc.continuousAt)
  have int (x : ℝ) (xl : 1≤x) (xu : x≤A) : Integrable (fun t : ℝ => J (vertical x t)) :=
    (gi.const_mul (C*y^(-x))).mono' (cont x xl).aestronglyMeasurable (.of_forall (fun t => by rw [reg x t xl];exact E hy x t xl xu))
  have u {x : ℝ} (xl : 1≤x) (xu : x≤A) : y^(-x) ≤ max (y^(-(1:ℝ))) (y^(-A)) := by
    by_cases h : 1≤y
    · exact (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg xl)).trans (le_max_left ..)
    · exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge h) (neg_le_neg xu)).trans (le_max_right ..)
  have shift := mellin_regular_shift hA J (fun _ hz _ => an hz) (int 1 le_rfl hA) (int A hA le_rfl)
    (C*max (y^(-(1:ℝ))) (y^(-A))) (by
      intro x t xl xu _
      rw [reg x t xl]
      apply (E hy x t xl xu).trans
      gcongr
      · exact u xl xu
      · nlinarith [sq_nonneg t])
  simp_rw [reg A _ hA,reg 1 _ le_rfl] at shift
  unfold hurwitzRadialIntegral;rw [shift]

end YoungWu
end

-- RadialDerivative
section
open Complex Real Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_radial_near_derivative (κ : ℕ) {δ : ℝ} (dp : 0<δ) (ds : δ<1/2) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y → DifferentiableAt ℝ (hurwitzRadialIntegral κ) y ∧
      ‖hurwitzRadialIntegral κ y-(hurwitzRadialConstant κ-(Real.log y:ℂ))‖≤C*y^δ ∧
      ‖(y:ℂ)*deriv (hurwitzRadialIntegral κ) y+1‖≤C*y^δ := by
  obtain ⟨_,_,split⟩ := hurwitz_radial_integral_split κ dp ds
  obtain ⟨B,b0,b⟩ := hurwitz_radial_strip_bound κ dp ds
  have point (t : ℝ) : ‖hurwitzRadialKernel κ 1 (vertical (-δ) t)‖≤B*Real.exp (-(1/2)*t^2) := by
    have dist : δ≤‖vertical (-δ) t‖ := by simpa only [vertical_re,abs_neg,abs_of_pos dp] using abs_re_le_norm (vertical (-δ) t)
    simpa only [Real.one_rpow,mul_one] using b (y:=1) one_pos (-δ) t le_rfl (by linarith) dist
  obtain ⟨C,cp,est⟩ := hurwitz_radial_line_derivative κ (by linarith : -(1/2:ℝ)< -δ) (neg_ne_zero.mpr dp.ne') b0 point
  refine ⟨C,cp,fun {y} hy => ?_⟩
  have funid {u : ℝ} (up : 0<u) : hurwitzRadialIntegral κ u=
      (hurwitzRadialConstant κ-(Real.log u:ℂ))+hurwitzRadialLine κ (-δ) u := by
    have eq := (split up).1
    rw [←hurwitz_radial_line_integral] at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm ..)
  obtain ⟨Hd,Hf,He⟩ := est hy
  rw [neg_neg] at Hf He
  have modD : HasDerivAt (fun u : ℝ => hurwitzRadialConstant κ-(Real.log u:ℂ)) (-((y:ℂ)⁻¹)) y := by
    simpa only [Complex.ofReal_inv] using ((Real.hasDerivAt_log hy.ne').ofReal_comp).const_sub (hurwitzRadialConstant κ)
  have ID := (modD.fun_add Hd.hasDerivAt).congr_of_eventuallyEq
    (show hurwitzRadialIntegral κ=ᶠ[𝓝 y] (fun u : ℝ => (hurwitzRadialConstant κ-(Real.log u:ℂ))+hurwitzRadialLine κ (-δ) u) from
      (eventually_gt_nhds hy).mono (fun u up => funid up))
  refine ⟨ID.differentiableAt,?_,?_⟩
  · rw [funid hy,add_sub_cancel_left];exact Hf
  · rw [ID.deriv]
    have ez := Complex.ofReal_ne_zero.mpr hy.ne'
    rwa [mul_add,mul_neg,mul_inv_cancel₀ ez,neg_add_cancel_comm]

theorem hurwitz_radial_far_derivative (κ : ℕ) (A : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},1≤y → DifferentiableAt ℝ (hurwitzRadialIntegral κ) y ∧
      ‖hurwitzRadialIntegral κ y‖≤C*y^(-A) ∧ ‖(y:ℂ)*deriv (hurwitzRadialIntegral κ) y‖≤C*y^(-A) := by
  let x := max 1 A
  have x1 : 1≤x := le_max_left ..
  have xp : 0<x := zero_lt_one.trans_le x1
  obtain ⟨B,b0,b⟩ := hurwitz_radial_right_bound κ x1
  have point (t : ℝ) : ‖hurwitzRadialKernel κ 1 (vertical x t)‖≤B*Real.exp (-(1/2)*t^2) := by
    have g := b (y:=1) one_pos x t x1 le_rfl
    rw [Real.one_rpow,mul_one] at g
    exact g.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) b0)
  obtain ⟨C,cp,est⟩ := hurwitz_radial_line_derivative κ (by linarith : -(1/2:ℝ)<x) xp.ne' b0 point
  refine ⟨C,cp,fun {y} y1 => ?_⟩
  have hy := zero_lt_one.trans_le y1
  have eq {u : ℝ} (up : 0<u) : hurwitzRadialIntegral κ u=hurwitzRadialLine κ x u :=
    (hurwitz_radial_right_shift κ x1 up).trans (hurwitz_radial_line_integral ..).symm
  obtain ⟨D,f,d⟩ := est hy
  have H := D.hasDerivAt.congr_of_eventuallyEq ((eventually_gt_nhds hy).mono (fun u up => eq up))
  have scale := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le y1 (neg_le_neg (le_max_right 1 A))) cp
  exact ⟨H.differentiableAt,(congrArg norm (eq hy)).le.trans (f.trans scale),by rw [H.deriv];exact d.trans scale⟩

end YoungWu
end

-- RayHarmonicMass
section
open Finset Real
namespace YoungWu
open private reconstruct from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzRayMass (X : ℝ) : ℝ :=
  ∑ z∈hurwitzProductRegion ⌊X⌋₊ ⌊X⌋₊,((z.1:ℝ)*z.2)⁻¹

private theorem ray_polynomial_delta (L b : ℝ) :
    hurwitzRayHyperbolicPolynomial L 1 b=hurwitzRayHyperbolicPolynomial L 0 b+
      (b^2/2+2*hurwitzStieltjes 0*b+(hurwitzStieltjes 0)^2-2*hurwitzStieltjes 1) := by
  simp [hurwitzRayHyperbolicPolynomial,hurwitzRayRowCoeff,hurwitzLogMomentAt,hurwitzSquareValue,Fin.sum_univ_succ]
  ring

private theorem ray_coeff_delta (β z : ℝ) (j : Fin 5) :
    hurwitzRayCoeff 0 β 1 z j-hurwitzRayCoeff 0 β 0 z j=
    ![(-2*z)^2/2+2*hurwitzStieltjes 0*(-2*z)+(hurwitzStieltjes 0)^2-2*hurwitzStieltjes 1,
      β*(-2*z+2*hurwitzStieltjes 0),β^2/2,0,0] j := by
  fin_cases j <;> simp [hurwitzRayCoeff,reconstruct,ray_polynomial_delta] <;> ring

private theorem ray_mean_delta {β g : ℝ} (j : Fin 5)
    (h : ∀ z : ℝ,hurwitzRayCoeff 0 β 1 z j-hurwitzRayCoeff 0 β 0 z j=g) :
    hurwitzRayMean 0 β 1 j-hurwitzRayMean 0 β 0 j=(6/π^2)*g := by
  let f (n : ℕ) := (ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2
  have sm : HasSum f (6/π^2) := hurwitz_moebius_density
  have e : (∑' n : ℕ,f (n+1))=6/π^2 := by simpa [f,sm.tsum_eq] using sm.summable.sum_add_tsum_nat_add 1
  unfold hurwitzRayMean
  rw [←(hurwitz_ray_coeff_summable 0 β 1 j).tsum_sub (hurwitz_ray_coeff_summable 0 β 0 j)]
  simp_rw [hurwitzRayCoeffTerm,←mul_sub,h]
  change (∑' n : ℕ,f (n+1)*g)=_
  rw [tsum_mul_right,e]

noncomputable def hurwitzRayMassLinear :=
  (hurwitzRayMean 0 (2/7) 1 1-hurwitzRayMean 0 (2/7) 0 1)*(7/2)

noncomputable def hurwitzRayMassOffset :=
  hurwitzRayMean 0 (2/7) 1 0-hurwitzRayMean 0 (2/7) 0 0

theorem hurwitz_ray_harmonic_mass_explicit :
    ∃ C : ℝ,0≤C ∧ ∀ {X : ℝ},1≤X →
      |hurwitzRayMass X-((3/π^2)*(log X)^2+hurwitzRayMassLinear*log X+hurwitzRayMassOffset)|≤
        C*(1+log X)^8*X^(-(1/4:ℝ)) := by
  let β : ℝ := 2/7
  let a (c : ℝ) := hurwitzRayMean 0 β c
  let d (j : Fin 5) := a 1 j-a 0 j
  have d2 : d 2=(6/π^2)*(β^2/2) := ray_mean_delta 2 (fun z => by simpa using ray_coeff_delta β z 2)
  have d3 : d 3=0 := by simpa [d,a] using (ray_mean_delta (β:=β) (g:=0) 3 (fun z => by simpa using ray_coeff_delta β z 3))
  have d4 : d 4=0 := by simpa [d,a] using (ray_mean_delta (β:=β) (g:=0) 4 (fun z => by simpa using ray_coeff_delta β z 4))
  obtain ⟨A,ap,H⟩ := hurwitz_ray_model_polynomial (β:=β) (by rfl) (by dsimp [β];norm_num) 0 1
  obtain ⟨B,bp,K⟩ := hurwitz_ray_model_polynomial (β:=β) (by rfl) (by dsimp [β];norm_num) 0 0
  refine ⟨(A+B)*4^8,by positivity,fun {X} x1 => ?_⟩
  let P := X^(7/2:ℝ)
  have xp := zero_lt_one.trans_le x1
  have p1 : 1≤P := one_le_rpow x1 (by norm_num)
  have cut : P^β=X := by dsimp [P,β];rw [←rpow_mul xp.le];norm_num
  have er : P^(-(1/14:ℝ))=X^(-(1/4:ℝ)) := by dsimp [P];rw [←rpow_mul xp.le];norm_num
  have l : log P=(7/2)*log X := log_rpow xp _
  have lx := log_nonneg x1
  let S c := ∑ z∈hurwitzProductRegion ⌊X⌋₊ ⌊X⌋₊,hurwitzLocalModel (log P) c z
  have mass : S 1-S 0=hurwitzRayMass X := by
    dsimp only [S,hurwitzRayMass];rw [←sum_sub_distrib];apply sum_congr rfl;intro z _
    simp [hurwitzLocalModel,div_eq_mul_inv];ring
  let Q (c : ℝ) := ∑ j : Fin 5,a c j*(log P)^j.val
  have poly : Q 1-Q 0=(3/π^2)*(log X)^2+d 1*(7/2)*log X+d 0 := by
    dsimp only [Q];rw [←sum_sub_distrib];simp_rw [←sub_mul]
    change (∑ j : Fin 5,d j*(log P)^j.val)=_
    simp [Fin.sum_univ_succ,l,d2,d3,d4,β];ring
  have h := H P p1;have k := K P p1
  rw [cut,er] at h k
  simp only [zero_add,abs_zero,abs_one,add_zero] at h k
  change |S 1-Q 1|≤A*(1+1+log P)^8*_ at h
  change |S 0-Q 0|≤B*(1+log P)^8*_ at k
  change |hurwitzRayMass X-((3/π^2)*(log X)^2+d 1*(7/2)*log X+d 0)|≤_
  rw [←mass,←poly,show S 1-S 0-(Q 1-Q 0)=(S 1-Q 1)-(S 0-Q 0) by ring]
  have e1 : (1+1+log P)^8≤(4*(1+log X))^8 := pow_le_pow_left₀ (by positivity [log_nonneg p1]) (by rw [l];linarith) 8
  have e0 : (1+log P)^8≤(4*(1+log X))^8 := pow_le_pow_left₀ (by positivity [log_nonneg p1]) (by rw [l];linarith) 8
  apply (abs_sub ..).trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 ap) (rpow_nonneg xp.le _)))
    (k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e0 bp) (rpow_nonneg xp.le _)))).trans_eq ?_)
  ring

end YoungWu
end

-- RayAbelSampling
section
open Finset Real MeasureTheory
namespace YoungWu

noncomputable def hurwitzRayArithmeticWeight (z : ℕ×ℕ) : ℝ :=
  if 0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2 then ((z.1:ℝ)*z.2)⁻¹ else 0

private theorem ray_cut_sum {p x : ℝ} (pp : 0<p) (xp : 0<x) :
    HasSum (fun z : ℕ×ℕ => if ((z.1*z.2:ℕ):ℝ)/p≤x then hurwitzRayArithmeticWeight z else 0)
      (hurwitzRayMass (p*x)) := by
  let I := hurwitzProductRegion ⌊p*x⌋₊ ⌊p*x⌋₊
  have pos := mul_pos pp xp
  have mem (z : ℕ×ℕ) : z∈I ↔
      (0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2) ∧ ((z.1*z.2:ℕ):ℝ)/p≤x := by
    have k : z.1*z.2≤⌊p*x⌋₊ ↔ ((z.1*z.2:ℕ):ℝ)/p≤x := by rw [Nat.le_floor_iff pos.le,div_le_iff₀ pp,mul_comm x]
    simp only [I,hurwitzProductRegion,mem_filter,mem_product,mem_Icc]
    constructor
    · rintro ⟨⟨⟨h,_⟩,⟨j,_⟩⟩,pr,sm⟩;exact ⟨⟨h,j,pr⟩,k.mp sm⟩
    · rintro ⟨⟨h,j,pr⟩,s⟩;have sm:=k.mpr s
      exact ⟨⟨⟨h,(Nat.le_mul_of_pos_right _ j).trans sm⟩,⟨j,(Nat.le_mul_of_pos_left _ h).trans sm⟩⟩,pr,sm⟩
  let f (z : ℕ×ℕ) := if ((z.1*z.2:ℕ):ℝ)/p≤x then hurwitzRayArithmeticWeight z else 0
  have hs : HasSum f (∑ z∈I,f z) := hasSum_sum_of_ne_finset_zero (fun z hz => by
    by_cases h : ((z.1*z.2:ℕ):ℝ)/p≤x
    · have bad : ¬(0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2) := fun good => hz ((mem z).2 ⟨good,h⟩)
      simp only [f,ite_eq_left h,hurwitzRayArithmeticWeight,ite_eq_right bad]
    · simp only [f,ite_eq_right h])
  convert hs using 1
  apply sum_congr rfl;intro z hz;obtain ⟨g,h⟩ := (mem z).mp hz
  simp only [f,ite_eq_left h,hurwitzRayArithmeticWeight,ite_eq_left g]

private theorem ray_weight_nonneg (z : ℕ×ℕ) : 0≤hurwitzRayArithmeticWeight z := by
  unfold hurwitzRayArithmeticWeight;split <;> positivity

theorem hurwitz_ray_summed_tails {p J : ℝ} (pp : 0<p) {F g : ℝ→ℝ} (gm : Measurable g)
    (Frep : ∀ x : ℝ,0<x → F x=(if x≤1 then J else 0)+
      ∫ y in Set.Ioi (0:ℝ),if x≤y then g y else 0)
    (hint : IntegrableOn (fun x => hurwitzRayMass (p*x)*|g x|) (Set.Ioi 0)) :
    HasSum (fun z : ℕ×ℕ => hurwitzRayArithmeticWeight z*F (((z.1*z.2:ℕ):ℝ)/p))
      (J*hurwitzRayMass p + ∫ x in Set.Ioi (0:ℝ),hurwitzRayMass (p*x)*g x) := by
  let ν := volume.restrict (Set.Ioi (0:ℝ))
  let t (z : ℕ×ℕ) := ((z.1*z.2:ℕ):ℝ)/p
  let w := hurwitzRayArithmeticWeight
  let d (z : ℕ×ℕ) (x : ℝ) := if t z≤x then w z else 0
  have ps : ∀ᵐ x ∂ν,0<x := ae_restrict_mem measurableSet_Ioi
  have h (x : ℝ) (xp : 0<x) : HasSum (fun z => d z x) (hurwitzRayMass (p*x)) := ray_cut_sum pp xp
  have d0 (z : ℕ×ℕ) (x : ℝ) : 0≤d z x := by dsimp [d];split;exact ray_weight_nonneg _;rfl
  have dm (z : ℕ×ℕ) : Measurable (d z) := measurable_const.ite measurableSet_Ici measurable_const
  have S := hasSum_integral_of_dominated_convergence (μ:=ν)
    (F:=fun z x => d z x*g x) (f:=fun x => hurwitzRayMass (p*x)*g x)
    (fun z x => d z x*|g x|) (fun z => ((dm z).mul gm).aestronglyMeasurable)
    (fun z => Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (d0 z x)])
    (ps.mono fun x xp => ((h x xp).mul_right |g x|).summable)
    (hint.congr (ps.mono fun x xp => ((h x xp).mul_right |g x|).tsum_eq.symm))
    (ps.mono fun x xp => (h x xp).mul_right (g x))
  have T := ((h 1 (by norm_num)).mul_right J).add S
  rw [mul_one,mul_comm _ J] at T
  apply T.congr_fun
  intro z
  by_cases good : 0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2
  · have tp : 0<t z := div_pos (Nat.cast_pos.mpr (Nat.mul_pos good.1 good.2.1)) pp
    rw [show ((z.1*z.2:ℕ):ℝ)/p=t z by rfl,Frep _ tp,mul_add,←integral_const_mul]
    change _=d z 1*J+(∫ x,d z x*g x ∂ν)
    congr 1
    · dsimp [d,w];split <;> simp_all
    · apply integral_congr_ae;filter_upwards with x;dsimp [d,w];split <;> simp
  · have wz : w z=0 := by simp [w,hurwitzRayArithmeticWeight,good]
    simp [d,wz,show hurwitzRayArithmeticWeight z=0 from wz]

end YoungWu
end

-- RayOuterModel
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzRayFullModel (u c : ℝ) (p : ℕ) : ℝ :=
  ∑ z∈hurwitzProductRegion p p,hurwitzLocalModel (u+log p) c z

end YoungWu
end

-- RayFullRadialDefinition
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzFullRadialEnergy (κ p : ℕ) : ℝ :=
  ∑' z : ℕ×ℕ,hurwitzRayArithmeticWeight z*‖hurwitzRadialIntegral κ (((z.1*z.2:ℕ):ℝ)/(p:ℝ))‖^2

theorem hurwitz_ray_baseline_hasSum (v : ℂ) {p : ℕ} (hp : 0<p) :
    HasSum (fun z : ℕ×ℕ =>
      let y := ((z.1*z.2:ℕ):ℝ)/(p:ℝ)
      hurwitzRayArithmeticWeight z*(if y≤1 then ‖v-(log y:ℂ)‖^2 else 0))
      (hurwitzRayFullModel v.re v.im p) := by
  let t (z : ℕ×ℕ) := ((z.1*z.2:ℕ):ℝ)/(p:ℝ)
  let f (z : ℕ×ℕ) := hurwitzRayArithmeticWeight z*(if t z≤1 then ‖v-(log (t z):ℂ)‖^2 else 0)
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have cut (z : ℕ×ℕ) : t z≤1 ↔ z.1*z.2≤p := by dsimp [t];rw [div_le_iff₀ pp,one_mul];exact Nat.cast_le
  have mem (z : ℕ×ℕ) : z∈hurwitzProductRegion p p ↔ (0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2) ∧ t z≤1 := by
    simp only [hurwitzProductRegion,mem_filter,mem_product,mem_Icc,cut]
    constructor
    · rintro ⟨⟨⟨h,_⟩,⟨k,_⟩⟩,pr,sm⟩;exact ⟨⟨h,k,pr⟩,sm⟩
    · rintro ⟨⟨h,k,pr⟩,sm⟩;exact ⟨⟨⟨h,(Nat.le_mul_of_pos_right _ k).trans sm⟩,⟨k,(Nat.le_mul_of_pos_left _ h).trans sm⟩⟩,pr,sm⟩
  have hs : HasSum f (∑ z∈hurwitzProductRegion p p,f z) := hasSum_sum_of_ne_finset_zero (fun z hz => by
    by_cases h : t z≤1
    · have bad : ¬(0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2) := fun good => hz ((mem z).2 ⟨good,h⟩)
      simp only [f,hurwitzRayArithmeticWeight,ite_eq_right bad,zero_mul]
    · simp only [f,ite_eq_right h,mul_zero])
  convert hs using 1
  apply sum_congr rfl;intro z hz
  obtain ⟨good,h⟩ := (mem z).mp hz
  have ln : log (t z)=log z.1+log z.2-log p := by
    dsimp only [t];rw [Nat.cast_mul,log_div (mul_pos (Nat.cast_pos.mpr good.1) (Nat.cast_pos.mpr good.2.1)).ne' pp.ne',
      log_mul (Nat.cast_pos.mpr good.1).ne' (Nat.cast_pos.mpr good.2.1).ne']
  simp only [f,hurwitzRayArithmeticWeight,ite_eq_left good,ite_eq_left h,hurwitzLocalModel,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,ln,sub_zero,div_eq_mul_inv]
  ring

end YoungWu
end

-- RayFiniteDiagonal
section
open Finset Real
namespace YoungWu

theorem hurwitz_finite_parity_diagonal (κ : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime],
      |(∑ v∈hurwitzUnitRays p (p^2),‖hurwitzSecondRadialWeight p (p^2) v κ‖^2)-
       ∑ v∈hurwitzUnitRays p (p^2),hurwitzRayArithmeticWeight v*
         ‖hurwitzRadialIntegral κ (((v.1*v.2:ℕ):ℝ)/p)‖^2|≤C/p := by
  obtain ⟨D,dp,diff⟩ := hurwitz_finite_radial_tail κ (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤7)
  obtain ⟨K,kp,est⟩ := hurwitz_second_radial_bound κ
  let C := D*(4*K+D)
  have cp : 0≤C := by dsimp [C];positivity
  refine ⟨C,cp,fun p _ => ?_⟩
  have ppos := (Fact.out : p.Prime).pos
  have P := Nat.cast_pos (α:=ℝ).mpr ppos
  have p1 : (1:ℝ)≤p := by exact_mod_cast ppos
  have p2 : (1:ℝ)≤(p:ℝ)^2 := one_le_pow₀ p1
  have pp : ⌊(p:ℝ)^(1+(1:ℝ))⌋₊=p^2 := by rw [show 1+(1:ℝ)=2 by norm_num,Real.rpow_two,←Nat.cast_pow,Nat.floor_natCast]
  let S := hurwitzUnitRays p (p^2)
  let f (v : ℕ×ℕ) := ‖hurwitzSecondRadialWeight p (p^2) v κ‖^2
  let g (v : ℕ×ℕ) := hurwitzRayArithmeticWeight v*‖hurwitzRadialIntegral κ (((v.1*v.2:ℕ):ℝ)/p)‖^2
  have point (v : ℕ×ℕ) (hv : v∈S) : |f v-g v|≤C/(p:ℝ)^5 := by
    have ray := (mem_filter.mp hv).1
    have ⟨h,k,cop,_⟩ := hurwitz_second_ray_facts ray
    let q := (v.1:ℝ)*v.2
    let a := hurwitzSecondRadialWeight p (p^2) v κ
    let I := hurwitzRadialIntegral κ (q/p)
    let b := I/(sqrt q:ℂ)
    have q1 : 1≤q := by dsimp [q];exact_mod_cast Nat.mul_pos h k
    have qp := zero_lt_one.trans_le q1
    have q2 : 1≤q^2 := one_le_pow₀ q1
    have t := diff p (v:=v)
    dsimp only at t
    rw [pp] at t
    have delta := t ray
    change ‖a-b‖≤D*(p:ℝ)^(-(7:ℝ))*(q^2)⁻¹ at delta
    simp only [rpow_neg P.le,rpow_ofNat] at delta
    have weak : ‖a-b‖≤D/(p:ℝ)^7 := delta.trans (by rw [div_eq_mul_inv];exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ q2))
    have raw := est ppos ray
    have logs : 1+log ((p^2:ℕ):ℝ)≤2*(p:ℝ)^2 := by
      rw [Nat.cast_pow]
      linarith [log_le_sub_one_of_pos (show 0<(p:ℝ)^2 by positivity)]
    have ln : 0≤log ((p^2:ℕ):ℝ) := log_nonneg (by simpa only [Nat.cast_pow] using p2)
    have az : ‖a‖≤2*K*(p:ℝ)^2 := by
      apply raw.trans
      exact (div_le_self (by positivity : 0≤K*(1+log ((p^2:ℕ):ℝ))) (one_le_sqrt.mpr q1)).trans
        ((mul_le_mul_of_nonneg_left logs kp).trans_eq (by ring))
    have ed : D/(p:ℝ)^7≤D*(p:ℝ)^2 :=
      (div_le_self dp (one_le_pow₀ p1)).trans (le_mul_of_one_le_right dp p2)
    have sz := norm_add_le (b-a) a
    rw [sub_add_cancel,norm_sub_rev] at sz
    have bz : ‖b‖≤(2*K+D)*(p:ℝ)^2 := by linarith [sz,weak.trans ed,az]
    have classId : g v=‖b‖^2 := by
      dsimp only [b,q,I,g,hurwitzRayArithmeticWeight]
      rw [ite_eq_left ⟨h,k,cop⟩,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
        div_pow,sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),Nat.cast_mul]
      ring
    rw [classId];change |‖a‖^2-‖b‖^2|≤_
    rw [show ‖a‖^2-‖b‖^2=(‖a‖-‖b‖)*(‖a‖+‖b‖) by ring,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply (mul_le_mul ((abs_norm_sub_norm_le a b).trans weak)
      (show ‖a‖+‖b‖≤(4*K+D)*(p:ℝ)^2 by linarith) (by positivity) (by positivity)).trans_eq
    dsimp only [C];field_simp
  have inclusion : S⊆(Icc 1 (p^2))×ˢ(Icc 1 (p^2)) := by
    intro v hv
    obtain ⟨h,k,_,q⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h,(Nat.le_mul_of_pos_right _ k).trans q⟩,mem_Icc.mpr ⟨k,(Nat.le_mul_of_pos_left _ h).trans q⟩⟩
  have card : (S.card:ℝ)≤(p:ℝ)^4 := by
    have l := card_le_card inclusion
    simp only [card_product,Nat.card_Icc,Nat.add_one_sub_one] at l
    exact_mod_cast (show S.card≤p^4 by nlinarith only [l])
  change |(∑ v∈S,f v)-∑ v∈S,g v|≤_
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum point).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right card (by positivity : 0≤C/(p:ℝ)^5)).trans_eq (by field_simp)

end YoungWu
end

-- RayUnitTail
section
open Finset Real
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 800000 in
noncomputable def hurwitzRayTailWeight (z : ℕ×ℕ) : ℝ := ((z.1:ℝ)^2)⁻¹*((z.2:ℝ)^2)⁻¹

set_option maxHeartbeats 800000 in
private theorem tail_pos (z : ℕ×ℕ) : 0≤hurwitzRayTailWeight z := by dsimp [hurwitzRayTailWeight];positivity

set_option maxHeartbeats 800000 in
theorem hurwitz_ray_tail_summable : Summable hurwitzRayTailWeight := by
  let w (n : ℕ) := ((n:ℝ)^2)⁻¹
  have pos (n : ℕ) : 0≤w n := by dsimp [w];positivity
  have sw : Summable w := by
    have s : Summable (fun n : ℕ => (n:ℝ)^(-(2:ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
    simpa only [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,w] using s
  change Summable (fun z : ℕ×ℕ => w z.1 * w z.2)
  exact sw.mul_of_nonneg sw pos pos

set_option maxHeartbeats 800000 in
private noncomputable def axisMajorant (p : ℕ) (z : ℕ×ℕ) :=
  if p∣z.1 then hurwitzRayTailWeight (z.1/p,z.2) else 0

set_option maxHeartbeats 800000 in
private theorem axis_nonnegative (p : ℕ) (z : ℕ×ℕ) : 0≤axisMajorant p z := by
  dsimp [axisMajorant];split;exact tail_pos _;rfl

set_option maxHeartbeats 800000 in
private theorem axis_hasSum {p : ℕ} (hp : 0<p) :
    HasSum (axisMajorant p) (∑' z,hurwitzRayTailWeight z) := by
  let g (z : ℕ×ℕ) : ℕ×ℕ := (p*z.1,z.2)
  have inj : Function.Injective g := by
    intro z w e
    change (p*z.1,z.2)=(p*w.1,w.2) at e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp e₁) e₂
  have outside (z : ℕ×ℕ) (hz : z∉Set.range g) : axisMajorant p z=0 := by
    unfold axisMajorant
    apply ite_eq_right
    rintro ⟨h,e⟩;exact hz ⟨(h,z.2),Prod.ext e.symm rfl⟩
  apply (inj.hasSum_iff outside).mp
  convert hurwitz_ray_tail_summable.hasSum using 1
  ext z
  simp [g,axisMajorant,Function.comp_apply,Nat.mul_div_cancel_left _ hp]

set_option maxHeartbeats 800000 in
private theorem tail_formula (z : ℕ×ℕ) : hurwitzRayTailWeight z=(((z.1:ℝ)*z.2)^2)⁻¹ := by
  dsimp [hurwitzRayTailWeight];rw [mul_pow,mul_inv_rev];ring

set_option maxHeartbeats 800000 in
private theorem tail_radial {C : ℝ} (_cp : 0≤C) {A : ℝ→ℂ}
    (decay : ∀ {x : ℝ},1≤x → ‖A x‖≤C*x^(-(2:ℝ))) {q p : ℝ}
    (p0 : 0<p) (qp : p≤q) :
    q⁻¹*‖A (q/p)‖^2 ≤ C^2*p^4/q^5 := by
  have q0 := p0.trans_le qp
  have y1 := (one_le_div p0).mpr qp
  have b := pow_le_pow_left₀ (norm_nonneg _) (decay y1) 2
  apply (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr q0.le)).trans_eq
  rw [rpow_neg (div_nonneg q0.le p0.le),rpow_ofNat];field_simp

set_option maxHeartbeats 800000 in
private theorem axis_bound {κ p : ℕ} {C : ℝ} (_cp : 0≤C)
    (far : ∀ {x : ℝ},1≤x → ‖hurwitzRadialIntegral κ x‖≤C*x^(-(2:ℝ))) (pp : 0<p)
    {h k : ℕ} (hp : 0<h) (kp : 0<k) (dv : p∣h) :
    ((h:ℝ)*k)⁻¹*‖hurwitzRadialIntegral κ (((h:ℝ)*k)/p)‖^2 ≤ C^2/p*axisMajorant p (h,k) := by
  obtain ⟨m,rfl⟩ := dv
  have mp : 0 < m := Nat.pos_of_mul_pos_left hp
  have P := Nat.cast_pos (α:=ℝ).mpr pp
  let t : ℝ := (m:ℝ)*k
  have t1 : 1≤t := by dsimp [t];exact_mod_cast Nat.mul_pos mp kp
  have t0 := zero_lt_one.trans_le t1
  have b := pow_le_pow_left₀ (norm_nonneg _) (far t1) 2
  rw [rpow_neg t0.le,rpow_ofNat] at b
  have eq : (((p*m:ℕ):ℝ)*k)/p=t := by dsimp [t];push_cast;field_simp
  rw [eq]
  simp only [axisMajorant,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ pp,tail_formula,Nat.cast_mul]
  change ((p:ℝ)*m*k)⁻¹*‖hurwitzRadialIntegral κ t‖^2≤ C^2/p*(t^2)⁻¹
  rw [show (p:ℝ)*m*k=p*t by dsimp [t];ring]
  apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
  have pw : t^2≤t^5 := pow_le_pow_right₀ t1 (by decide)
  calc
    _ = (C^2/p)/t^5 := by field_simp
    _ ≤ (C^2/p)/t^2 := div_le_div_of_nonneg_left (by positivity) (pow_pos t0 _) pw
    _ = _ := div_eq_mul_inv ..

set_option maxHeartbeats 800000 in
private theorem omitted_point {κ p : ℕ} [Fact p.Prime] {C : ℝ} (cp : 0≤C)
    (far : ∀ {x : ℝ},1≤x → ‖hurwitzRadialIntegral κ x‖≤C*x^(-(2:ℝ))) (z : ℕ×ℕ)
    (outside : z∉hurwitzUnitRays p (p^2)) :
    hurwitzRayArithmeticWeight z*‖hurwitzRadialIntegral κ (((z.1*z.2:ℕ):ℝ)/p)‖^2 ≤
    (C^2/p)*(hurwitzRayTailWeight z+axisMajorant p z+axisMajorant p z.swap) := by
  have pp := (Fact.out : p.Prime).pos
  have P := Nat.cast_pos (α:=ℝ).mpr pp
  have d0 : 0≤C^2/(p:ℝ) := by positivity
  unfold hurwitzRayArithmeticWeight
  by_cases good : 0<z.1 ∧ 0<z.2 ∧ z.1.Coprime z.2
  · rw [ite_eq_left good,Nat.cast_mul]
    by_cases h : p∣z.1
    · apply (axis_bound cp far pp good.1 good.2.1 h).trans
      exact mul_le_mul_of_nonneg_left (by linarith [tail_pos z,axis_nonnegative p z.swap]) d0
    by_cases k : p∣z.2
    · rw [mul_comm (z.1:ℝ) (z.2:ℝ)]
      apply (axis_bound cp far pp good.2.1 good.1 k).trans
      exact mul_le_mul_of_nonneg_left (by change axisMajorant p z.swap≤_;linarith [tail_pos z,axis_nonnegative p z]) d0
    have big : p^2<z.1*z.2 := by
      by_contra! le
      apply outside
      exact mem_filter.mpr ⟨hurwitz_second_rays_iff.mpr ⟨good.1,good.2.1,good.2.2,le⟩,
        fun e => h ((ZMod.natCast_eq_zero_iff ..).mp e),fun e => k ((ZMod.natCast_eq_zero_iff ..).mp e)⟩
    let q : ℝ := (z.1:ℝ)*z.2
    have p1 : (1:ℝ)≤p := by exact_mod_cast pp
    have p2 : (p:ℝ)^2≤q := by dsimp [q];exact_mod_cast big.le
    have pq : (p:ℝ)≤q := le_trans (by simpa only [pow_one] using pow_le_pow_right₀ p1 (by decide : 1≤2)) p2
    have q0 := P.trans_le pq
    apply (tail_radial cp far P pq).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (show hurwitzRayTailWeight z≤_ by linarith [axis_nonnegative p z,axis_nonnegative p z.swap]) d0)
    rw [tail_formula]
    change C^2*(p:ℝ)^4/q^5≤C^2/p*(q^2)⁻¹
    have pow56 := pow_le_pow_right₀ p1 (by decide : 5≤6)
    have pow6 := pow_le_pow_left₀ (sq_nonneg (p:ℝ)) p2 3
    have pw : (p:ℝ)^5≤q^3 := by nlinarith only [pow56,pow6]
    have b := mul_le_mul_of_nonneg_right pw (sq_nonneg C)
    field_simp
    nlinarith only [b]
  · rw [ite_eq_right good,zero_mul]
    exact mul_nonneg d0 (by linarith [tail_pos z,axis_nonnegative p z,axis_nonnegative p z.swap])

set_option maxHeartbeats 800000 in
theorem hurwitz_unit_ray_tail (κ : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ (p : ℕ) [Fact p.Prime],
    |hurwitzFullRadialEnergy κ p-∑ z∈hurwitzUnitRays p (p^2),
      hurwitzRayArithmeticWeight z*‖hurwitzRadialIntegral κ (((z.1*z.2:ℕ):ℝ)/p)‖^2| ≤ C/p := by
  obtain ⟨C,cp,h⟩ := hurwitz_radial_far_derivative κ 2
  let mass := ∑' z,hurwitzRayTailWeight z
  have m0 : 0 ≤ mass := tsum_nonneg tail_pos
  refine ⟨3*C^2*mass,by positivity,?_⟩
  intro p _
  have pp := (Fact.out : p.Prime).pos
  let S := hurwitzUnitRays p (p^2)
  let f (z : ℕ×ℕ) := hurwitzRayArithmeticWeight z*‖hurwitzRadialIntegral κ (((z.1*z.2:ℕ):ℝ)/p)‖^2
  let F (z : ℕ×ℕ) := if z∈S then f z else 0
  let O (z : ℕ×ℕ) := if z∈S then 0 else f z
  have f0 (z : ℕ×ℕ) : 0≤f z := by
    dsimp only [f,hurwitzRayArithmeticWeight]
    split <;> positivity
  have o0 (z : ℕ×ℕ) : 0≤O z := by dsimp only [O];split;exact le_rfl;exact f0 z
  have ax : HasSum (axisMajorant p) mass := axis_hasSum pp
  have swap : HasSum (fun z : ℕ×ℕ => axisMajorant p z.swap) mass :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ax
  let g (z : ℕ×ℕ) := (C^2/(p:ℝ))*(hurwitzRayTailWeight z+axisMajorant p z+axisMajorant p z.swap)
  have gs : HasSum g ((C^2/(p:ℝ))*(mass+mass+mass)) :=
    ((hurwitz_ray_tail_summable.hasSum.add ax).add swap).mul_left _
  have og (z : ℕ×ℕ) : O z≤g z := by
    by_cases mem : z∈S
    · simp only [O,ite_eq_left mem,g]
      exact mul_nonneg (by positivity) (by linarith [tail_pos z,axis_nonnegative p z,axis_nonnegative p z.swap])
    · simp only [O,ite_eq_right mem]
      exact omitted_point cp (fun {_} y => (h y).2.1) z mem
  have os : Summable O := Summable.of_nonneg_of_le o0 og gs.summable
  have fs : HasSum F (∑ z∈S,f z) := by
    have H : HasSum F (∑ z∈S,F z) := hasSum_sum_of_ne_finset_zero (fun z nz => ite_eq_right nz)
    convert H using 1
    exact sum_congr rfl (fun z hz => (ite_eq_left hz).symm)
  have eq : hurwitzFullRadialEnergy κ p=(∑ z∈S,f z)+∑' z,O z := by
    apply HasSum.tsum_eq
    convert fs.add os.hasSum using 1
    ext z
    by_cases m : z∈S <;> simp [F,O,m,f]
  change |hurwitzFullRadialEnergy κ p-∑ z∈S,f z|≤_
  rw [eq,add_sub_cancel_left,abs_of_nonneg (tsum_nonneg o0)]
  have bound := os.tsum_le_tsum og gs.summable
  rw [gs.tsum_eq] at bound
  exact bound.trans_eq (by ring)

end YoungWu
end

-- AllRayDiagonal
section
open Complex Finset
open scoped ComplexConjugate Classical
open private YoungWu.signed_diag YoungWu.signed_square from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
namespace YoungWu

noncomputable def hurwitzAllRayDiagonalMass (p N : ℕ) : ℝ :=
  ∑ v∈hurwitzUnitRays p N,hurwitzRayParitySquare p N v

theorem hurwitz_masked_ray_diagonal (p N : ℕ) [Fact p.Prime] (hp : 3≤p) (P : (ℕ×ℕ)→Prop) :
    hurwitzRayBucket p N ((hurwitzRayPairs p N).filter (fun z => z.1=z.2 ∧ P z.1))=
      ((∑ v∈(hurwitzUnitRays p N).filter P,hurwitzRayParitySquare p N v:ℝ):ℂ) := by
  classical
  let G := hurwitzUnitRays p N
  let w (v : ℕ×ℕ) (s : Bool) := hurwitzSignedRayWeight p N (v,s)
  let r (v : ℕ×ℕ) (s : Bool) := hurwitzSignedRayResidue p (v,s)
  let term (z : (ℕ×ℕ)×(ℕ×ℕ)) (s t : Bool) :=
    if z.1=z.2 ∧ P z.1 then
      (if r z.1 s=r z.2 t then w z.1 s*conj (w z.2 t) else 0) else 0
  have row (x : ℕ×ℕ) (hx : x∈G) (s t : Bool) :
      (∑ y∈G,term (x,y) s t)=if P x then (if s=t then w x s*conj (w x s) else 0) else 0 := by
    rw [sum_eq_single x]
    · simp only [term,true_and,eq_self,r,YoungWu.signed_diag p N hp hx]
      split_ifs <;> simp_all
    · intro y _ ne;simp [term,Ne.symm ne]
    · exact fun h => (h hx).elim
  conv_lhs => unfold hurwitzRayBucket; simp only [sum_filter,hurwitzRayPairs,sum_product]
  change (∑ s : Bool,∑ t : Bool,∑ x∈G,∑ y∈G,term (x,y) s t)=_
  have calcrow (s t : Bool) := sum_congr (s₁:=G) rfl (fun x hx => row x hx s t)
  let L := G.filter (P)
  have lift (s t : Bool) :
      (∑ x∈G,if P x then (if s=t then w x s*conj (w x s) else 0) else 0)=
      ∑ x∈L,if s=t then w x s*conj (w x s) else 0 := (sum_filter ..).symm
  simp_rw [calcrow,lift]
  change (∑ s : Bool,∑ t : Bool,∑ x∈L,if s=t then w x s*conj (w x s) else 0)=_
  calc
    _ = ∑ s : Bool,∑ x∈L,∑ t : Bool,if s=t then w x s*conj (w x s) else 0 := sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ x∈L,∑ s : Bool,w x s*conj (w x s) := by simp only [sum_ite_eq,mem_univ,ite_true];exact sum_comm
    _ = _ := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl (fun v _ => YoungWu.signed_square p N v)

end YoungWu
end

-- RayMassGlobal
section
open Finset Real MeasureTheory
namespace YoungWu

theorem hurwitz_ray_mass_nonneg (X : ℝ) : 0≤hurwitzRayMass X :=
  sum_nonneg fun _ _ => by positivity

theorem hurwitz_ray_mass_measurable : Measurable hurwitzRayMass :=
  (measurable_of_countable (f:=fun N : ℕ => ∑ z∈hurwitzProductRegion N N,((z.1:ℝ)*z.2)⁻¹)).comp Nat.measurable_floor

theorem hurwitz_ray_mass_zero {X : ℝ} (h : X<1) : hurwitzRayMass X=0 := by
  simp [hurwitzRayMass,Nat.floor_eq_zero.mpr h,hurwitzProductRegion]

theorem hurwitz_ray_mass_global_explicit :
    ∃ C : ℝ,0≤C ∧ ∀ {X : ℝ},0<X →
      |hurwitzRayMass X-((3/π^2)*(log X)^2+hurwitzRayMassLinear*log X+hurwitzRayMassOffset)|≤C*X^(-(1/14:ℝ)) := by
  let b := hurwitzRayMassLinear
  let c := hurwitzRayMassOffset
  obtain ⟨B,b0,h⟩ := hurwitz_ray_harmonic_mass_explicit
  let a := 3/π^2
  let G := |a| *28^2+|b| *28+|c|
  let D := B*57^8
  have g0 : 0≤G := by dsimp [G];positivity
  have d0 : 0≤D := by dsimp [D];positivity
  refine ⟨D+G,add_nonneg d0 g0,fun {X} xp => ?_⟩
  by_cases x1 : 1≤X
  · have R := one_le_rpow x1 (by norm_num : 0≤(1/56:ℝ))
    have l := log_le_rpow_div xp.le (by norm_num : 0<(1/56:ℝ))
    have q : 1+log X≤57*X^(1/56:ℝ) := by linarith only [R,l]
    have ex : (X^(1/56:ℝ))^8*X^(-(1/4:ℝ))≤X^(-(1/14:ℝ)) := by
      rw [←rpow_mul_natCast xp.le,←rpow_add xp];apply rpow_le_rpow_of_exponent_le x1;norm_num
    apply (h x1).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [log_nonneg x1]) q 8) b0) (rpow_nonneg xp.le _)).trans ?_)
    rw [mul_pow]
    calc
      _ = D*((X^(1/56:ℝ))^8*X^(-(1/4:ℝ))) := by dsimp [D];ring
      _ ≤ D*X^(-(1/14:ℝ)) := mul_le_mul_of_nonneg_left ex d0
      _ ≤ _ := by gcongr;linarith
  · have sm : X<1 := lt_of_not_ge x1
    let Z := X⁻¹
    have zp : 0<Z := inv_pos.mpr xp
    have z1 : 1≤Z := (one_le_inv₀ xp).mpr sm.le
    let R := Z^(1/28:ℝ)
    have r1 : 1≤R := one_le_rpow z1 (by norm_num)
    have l : |log X|≤28*R := by
      rw [abs_of_nonpos (log_nonpos xp.le sm.le),←log_inv];exact (log_le_rpow_div zp.le (by norm_num : 0<(1/28:ℝ))).trans_eq (by dsimp [R];ring)
    have r2 : R^2=X^(-(1/14:ℝ)) := by dsimp [R,Z];rw [inv_rpow xp.le,inv_pow,←rpow_mul_natCast xp.le,rpow_neg xp.le];norm_num
    have l2 := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs,mul_pow] at l2
    have rr : R≤R^2 := by nlinarith
    have l1 : |log X|≤28*R^2 := l.trans (by linarith)
    rw [hurwitz_ray_mass_zero sm,zero_sub,abs_neg,←r2]
    change |a*(log X)^2+b*log X+c|≤_
    have k := abs_add_le (a*(log X)^2+b*log X) c
    have m := abs_add_le (a*(log X)^2) (b*log X)
    rw [abs_mul a,abs_of_nonneg (sq_nonneg (log X)),abs_mul b] at m
    have aa := mul_le_mul_of_nonneg_left l2 (abs_nonneg a)
    have bb := mul_le_mul_of_nonneg_left l1 (abs_nonneg b)
    have cc := le_mul_of_one_le_right (abs_nonneg c) (r1.trans rr)
    have dd := mul_nonneg d0 (sq_nonneg R)
    dsimp only [G];linarith only [k,m,aa,bb,cc,dd]

end YoungWu
end

-- RayAbel
section
open Finset Real MeasureTheory
namespace YoungWu

noncomputable def hurwitzRayTransitionLinear (g : ℝ→ℝ) :=
  2*(3/π^2)*(∫ x in Set.Ioi (0:ℝ),log x*g x)

noncomputable def hurwitzRayTransitionOffset (g : ℝ→ℝ) :=
  hurwitzRayMassLinear*(∫ x in Set.Ioi (0:ℝ),log x*g x)+
    (3/π^2)*(∫ x in Set.Ioi (0:ℝ),(log x)^2*g x)

theorem hurwitz_ray_abel_transition_explicit (F g : ℝ→ℝ) (J : ℝ) (gm : Measurable g)
    (Frep : ∀ x : ℝ,0<x → F x=(if x≤1 then J else 0)+
      ∫ y in Set.Ioi (0:ℝ),if x≤y then g y else 0)
    (center : J+(∫ x in Set.Ioi (0:ℝ),g x)=0)
    (h₀ : IntegrableOn g (Set.Ioi 0))
    (h₁ : IntegrableOn (fun x => log x*g x) (Set.Ioi 0))
    (h₂ : IntegrableOn (fun x => (log x)^2*g x) (Set.Ioi 0))
    (hd : IntegrableOn (fun x => x^(-(1/14:ℝ))*|g x|) (Set.Ioi 0)) :
    ∃ C : ℝ,0≤C ∧ ∀ {p : ℝ},0<p →
      Summable (fun z : ℕ×ℕ => hurwitzRayArithmeticWeight z*F (((z.1*z.2:ℕ):ℝ)/p)) ∧
      |(∑' z : ℕ×ℕ,hurwitzRayArithmeticWeight z*F (((z.1*z.2:ℕ):ℝ)/p))-(hurwitzRayTransitionLinear g*log p+hurwitzRayTransitionOffset g)|≤C*p^(-(1/14:ℝ)) := by
  let b := hurwitzRayMassLinear
  let c := hurwitzRayMassOffset
  obtain ⟨B,b0,H⟩ := hurwitz_ray_mass_global_explicit
  let a := 3/π^2
  let Q (t : ℝ) := a*t^2+b*t+c
  let ν := volume.restrict (Set.Ioi (0:ℝ))
  let m1 := ∫ x,log x*g x ∂ν
  let m2 := ∫ x,(log x)^2*g x ∂ν
  let D := ∫ x,x^(-(1/14:ℝ))*|g x| ∂ν
  have ps : ∀ᵐ x ∂ν,0<x := ae_restrict_mem measurableSet_Ioi
  have d0 : 0≤D := integral_nonneg_of_ae (ps.mono fun x xp => mul_nonneg (rpow_nonneg xp.le _) (abs_nonneg _))
  refine ⟨B*(|J|+D),by positivity,fun {p} pp => ?_⟩
  let R := p^(-(1/14:ℝ))
  let E (x : ℝ) := hurwitzRayMass (p*x)-Q (log (p*x))
  let U (x : ℝ) := Q (log (p*x))*g x
  have rn : 0≤R := rpow_nonneg pp.le _
  have em : Measurable E := (hurwitz_ray_mass_measurable.comp (measurable_const.mul measurable_id)).sub (by dsimp [Q];fun_prop)
  have eb (x : ℝ) (xp : 0<x) : |E x|≤B*R*x^(-(1/14:ℝ)) := by
    have h := H (mul_pos pp xp)
    rw [mul_rpow pp.le xp.le] at h
    exact h.trans_eq (by dsimp [R];ring)
  have bound : ∀ᵐ x ∂ν,‖E x*g x‖≤(B*R)*(x^(-(1/14:ℝ))*|g x|) := ps.mono fun x xp => by
    rw [Real.norm_eq_abs,abs_mul,←mul_assoc];exact mul_le_mul_of_nonneg_right (eb x xp) (abs_nonneg _)
  have ei : Integrable (fun x => E x*g x) ν :=
    (hd.const_mul (B*R)).mono' ((em.mul gm).aestronglyMeasurable) bound
  let V (x : ℝ) := Q (log p)*g x+(2*a*log p+b)*(log x*g x)+a*((log x)^2*g x)
  have vi : Integrable V ν := ((h₀.const_mul _).add (h₁.const_mul _)).add (h₂.const_mul _)
  have uv : U=ᵐ[ν]V := ps.mono fun x xp => by dsimp [U,V,Q];rw [log_mul pp.ne' xp.ne'];ring
  have ui : Integrable U ν := vi.congr uv.symm
  let A (x : ℝ) := hurwitzRayMass (p*x)*g x
  have eq (x : ℝ) : A x=U x+E x*g x := by dsimp [A,U,E];ring
  have ai : Integrable A ν := (ui.add ei).congr (Filter.Eventually.of_forall (fun x => (eq x).symm))
  have hint : IntegrableOn (fun x => hurwitzRayMass (p*x)*|g x|) (Set.Ioi 0) :=
    ai.norm.congr (Filter.Eventually.of_forall fun x => by dsimp [A];rw [abs_mul,abs_of_nonneg (hurwitz_ray_mass_nonneg _)])
  have S := hurwitz_ray_summed_tails pp gm Frep hint
  refine ⟨S.summable,?_⟩
  rw [S.tsum_eq]
  have eval : (∫ x,U x ∂ν)=Q (log p)*(∫ x,g x ∂ν)+(2*a*log p+b)*m1+a*m2 := by
    rw [integral_congr_ae uv]
    dsimp only [V,m1,m2]
    have h01 : Integrable (fun x => Q (log p)*g x+(2*a*log p+b)*(log x*g x)) ν := (h₀.const_mul _).add (h₁.const_mul _)
    rw [integral_add h01 (h₂.const_mul a),integral_add (μ:=ν) (h₀.const_mul (Q (log p))) (h₁.const_mul (2*a*log p+b))]
    simp only [integral_const_mul]
  have main : J*hurwitzRayMass p+(∫ x,A x ∂ν)-(2*a*m1*log p+(b*m1+a*m2))=
      J*(hurwitzRayMass p-Q (log p))+(∫ x,E x*g x ∂ν) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eq),integral_add ui ei,eval]
    change J+(∫ x,g x ∂ν)=0 at center
    linear_combination (Q (log p))*center
  change |J*hurwitzRayMass p+(∫ x,A x ∂ν)-(2*a*m1*log p+(b*m1+a*m2))|≤_
  rw [main]
  have ie : |∫ x,E x*g x ∂ν|≤(B*R)*D := by
    apply (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    exact (integral_mono_ae ei.norm (hd.const_mul (B*R)) bound).trans_eq (integral_const_mul ..)
  have je := mul_le_mul_of_nonneg_left (H pp) (abs_nonneg J)
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact (add_le_add je ie).trans_eq (by dsimp [R];ring)

end YoungWu
end

-- RayAbelEnvelope
section
open Real MeasureTheory Set intervalIntegral
namespace YoungWu

private theorem weighted_moment {g w : ℝ→ℝ} (gm : Measurable g) (wm : Measurable w)
    {B : ℝ} (_b0 : 0≤B)
    (small : ∀ x ∈ Ioc (0:ℝ) 1, |g x|≤B*x^(-(6/7:ℝ)))
    (large : ∀ x ∈ Ioi (1:ℝ), |g x|≤B*x^(-(2:ℝ)))
    (s : ∀ x ∈ Ioc (0:ℝ) 1, |w x|≤784*x^(-(1/14:ℝ)))
    (l : ∀ x ∈ Ioi (1:ℝ), |w x|≤16*x^(1/2:ℝ)) :
    IntegrableOn (fun x => w x*g x) (Ioi 0) := by
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun x : ℝ => x^(-(13/14:ℝ))) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,integrableOn_Ioo_rpow_iff zero_lt_one];norm_num
    apply (hi.const_mul (784*B)).mono' (wm.mul gm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    change |w x*g x|≤_
    rw [abs_mul]
    apply (mul_le_mul (s x hx) (small x hx) (abs_nonneg _) (by positivity [rpow_nonneg hx.1.le (-(1/14:ℝ))])).trans_eq
    rw [show -(13/14:ℝ)= -(1/14:ℝ)+(-(6/7:ℝ)) by norm_num,rpow_add hx.1];ring
  · have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) zero_lt_one
    apply (hi.const_mul (16*B)).mono' (wm.mul gm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have xp := (zero_lt_one : (0:ℝ)<1).trans (show 1<x from hx)
    change |w x*g x|≤_
    rw [abs_mul]
    apply (mul_le_mul (l x hx) (large x hx) (abs_nonneg _) (by positivity [rpow_nonneg xp.le (1/2:ℝ)])).trans_eq
    rw [show -(3/2:ℝ)= (1/2:ℝ)+(-(2:ℝ)) by norm_num,rpow_add xp];ring

theorem hurwitz_ray_derivative_moments {g : ℝ→ℝ} (gm : Measurable g) {B : ℝ} (b0 : 0≤B)
    (small : ∀ x ∈ Ioc (0:ℝ) 1, |g x|≤B*x^(-(6/7:ℝ)))
    (large : ∀ x ∈ Ioi (1:ℝ), |g x|≤B*x^(-(2:ℝ))) :
    IntegrableOn g (Ioi 0) ∧ IntegrableOn (fun x => log x*g x) (Ioi 0) ∧
    IntegrableOn (fun x => (log x)^2*g x) (Ioi 0) ∧
    IntegrableOn (fun x => x^(-(1/14:ℝ))*|g x|) (Ioi 0) := by
  have s (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) :
      1≤x^(-(1/14:ℝ)) ∧ |log x|≤28*x^(-(1/14:ℝ)) ∧ (log x)^2≤784*x^(-(1/14:ℝ)) := by
    let R := x⁻¹^(1/28:ℝ)
    have hp := inv_pos.mpr hx.1
    have h1 := (one_le_inv₀ hx.1).mpr hx.2
    have r1 : 1≤R := one_le_rpow h1 (by norm_num)
    have e : R^2=x^(-(1/14:ℝ)) := by dsimp [R];rw [inv_rpow hx.1.le,inv_pow,←rpow_mul_natCast hx.1.le,rpow_neg hx.1.le];norm_num
    have a : |log x|≤28*R := by
      rw [abs_of_nonpos (log_nonpos hx.1.le hx.2),←log_inv];exact (log_le_rpow_div hp.le (by norm_num : 0<(1/28:ℝ))).trans_eq (by dsimp [R];ring)
    have z := pow_le_pow_left₀ (abs_nonneg _) a 2;rw [sq_abs,mul_pow] at z
    rw [←e];refine ⟨?_,?_,?_⟩ <;> nlinarith
  have l (x : ℝ) (hx : x∈Ioi (1:ℝ)) :
      1≤x^(1/2:ℝ) ∧ |log x|≤4*x^(1/2:ℝ) ∧ (log x)^2≤16*x^(1/2:ℝ) := by
    have hp := (zero_lt_one : (0:ℝ)<1).trans (show 1<x from hx)
    let R := x^(1/4:ℝ)
    have r1 : 1≤R := one_le_rpow hx.le (by norm_num)
    have e : R^2=x^(1/2:ℝ) := by dsimp [R];rw [←rpow_mul_natCast hp.le];norm_num
    have a : |log x|≤4*R := by rw [abs_of_nonneg (log_nonneg hx.le)];exact (log_le_rpow_div hp.le (by norm_num : 0<(1/4:ℝ))).trans_eq (by dsimp [R];ring)
    have z := pow_le_pow_left₀ (abs_nonneg _) a 2;rw [sq_abs,mul_pow] at z
    rw [←e];refine ⟨?_,?_,?_⟩ <;> nlinarith
  have h₀ := weighted_moment (w:=fun _ => 1) gm measurable_const b0 small large
    (fun x hx => by rw [abs_one];linarith [(s x hx).1]) (fun x hx => by rw [abs_one];linarith [(l x hx).1])
  have h₁ := weighted_moment gm measurable_log b0 small large
    (fun x hx => by linarith [(s x hx).1,(s x hx).2.1]) (fun x hx => by linarith [(l x hx).1,(l x hx).2.1])
  have h₂ := weighted_moment (w:=fun x => (log x)^2) gm (measurable_log.pow_const _) b0 small large
    (fun x hx => by simpa only [abs_of_nonneg (sq_nonneg (log x))] using (s x hx).2.2)
    (fun x hx => by simpa only [abs_of_nonneg (sq_nonneg (log x))] using (l x hx).2.2)
  have hd := weighted_moment (w:=fun x => x^(-(1/14:ℝ))) gm.abs (by fun_prop) b0
    (fun x hx => by simpa only [abs_abs] using small x hx) (fun x hx => by simpa only [abs_abs] using large x hx)
    (fun x hx => by rw [abs_of_nonneg (rpow_nonneg hx.1.le _)];linarith [(s x hx).1])
    (fun x hx => by
      have xp := (zero_lt_one : (0:ℝ)<1).trans (show 1<x from hx)
      rw [abs_of_nonneg (rpow_nonneg xp.le _)]
      have ss := rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num : -(1/14:ℝ)≤0)
      linarith [(l x hx).1])
  exact ⟨by simpa only [one_mul] using h₀,h₁,h₂,hd⟩

end YoungWu
end

-- RayAbelFTC
section
open Real Set Filter MeasureTheory
open scoped Topology
namespace YoungWu

private theorem tail_after {x : ℝ} (xp : 0<x) (g : ℝ→ℝ) :
    (∫ y in Ioi (0:ℝ),if x≤y then g y else 0)=∫ y in Ioi x,g y := by
  change (∫ y in Ioi (0:ℝ),(Ici x).indicator g y)=_
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (show Ici x⊆Ioi 0 from fun y hy => xp.trans_le hy),integral_Ici_eq_integral_Ioi]

private theorem branch_tails (lo hi g : ℝ→ℝ)
    (dl : ∀ x∈Ioc (0:ℝ) 1,HasDerivAt lo (-g x) x)
    (dh : ∀ x∈Ioi (1:ℝ),HasDerivAt hi (-g x) x)
    (h1 : ContinuousAt hi 1)
    (h0 : Tendsto lo (𝓝[>] 0) (𝓝 0)) (hInf : Tendsto hi atTop (𝓝 0))
    (gi : IntegrableOn g (Ioi 0)) :
    (∀ x : ℝ,0<x → (if x≤1 then lo x else hi x)=
      (if x≤1 then lo 1-hi 1 else 0)+(∫ y in Ioi (0:ℝ),if x≤y then g y else 0)) ∧
    lo 1-hi 1+(∫ x in Ioi (0:ℝ),g x)=0 := by
  have high (x : ℝ) (h : 1≤x) : (∫ t in Ioi x,g t)=hi x := by
    have co : ContinuousAt hi x := by rcases h.eq_or_lt with e|e;exact e ▸ h1;exact (dh x e).continuousAt
    have H := integral_Ioi_of_hasDerivAt_of_tendsto co.continuousWithinAt
      (fun t (ht : x<t) => dh t (h.trans_lt ht)) ((gi.mono_set (Ioi_subset_Ioi (zero_le_one.trans h))).neg) hInf
    rw [integral_neg,zero_sub] at H;linarith only [H]
  have low (x : ℝ) (xx : 0<x) (h : x≤1) : (∫ t in Ioc x 1,g t)=lo x-lo 1 := by
    have ii : IntervalIntegrable (fun t=> -g t) volume x 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr ((gi.mono_set (fun t (ht : t∈Ioc x 1) => xx.trans ht.1)).neg)
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (ht : t∈uIcc x 1) => dl t ⟨xx.trans_le ((uIcc_of_le h ▸ ht).1),(uIcc_of_le h ▸ ht).2⟩) ii
    rw [intervalIntegral.integral_of_le h,integral_neg] at H;linarith only [H]
  have split (x : ℝ) (x0 : 0≤x) (h : x≤1) : (∫ t in Ioi x,g t)=(∫ t in Ioc x 1,g t)+(∫ t in Ioi 1,g t) := by
    rw [←Ioc_union_Ioi_eq_Ioi h]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (gi.mono_set (fun t (ht : t∈Ioc x 1) => x0.trans_lt ht.1)) (gi.mono_set (Ioi_subset_Ioi zero_le_one))
  constructor
  · intro x xp;rw [tail_after xp]
    by_cases h : x≤1
    · rw [ite_eq_left h,ite_eq_left h,split x xp.le h,low x xp h,high 1 le_rfl];ring
    · rw [ite_eq_right h,ite_eq_right h,high x (le_of_not_ge h),zero_add]
  · have ii : IntervalIntegrable (fun t=> -g t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((gi.mono_set Ioc_subset_Ioi_self).neg)
    have M := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one : (0:ℝ)<1)
      (fun x hx => dl x ⟨hx.1,hx.2.le⟩) ii h0
      ((dl 1 ⟨zero_lt_one,le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_of_le zero_le_one,integral_neg,sub_zero] at M
    rw [split 0 le_rfl zero_le_one,high 1 le_rfl];linarith only [M]

noncomputable def hurwitzRayBranchDerivative (lo hi : ℝ→ℝ) (x : ℝ) :=
  if x≤1 then -deriv lo x else -deriv hi x

theorem hurwitz_ray_abel_of_branches_explicit (lo hi : ℝ→ℝ) {B : ℝ} (b0 : 0≤B)
    (dl : ∀ x∈Ioc (0:ℝ) 1,DifferentiableAt ℝ lo x)
    (dh : ∀ x∈Ici (1:ℝ),DifferentiableAt ℝ hi x)
    (sl : ∀ x∈Ioc (0:ℝ) 1, |lo x|≤B*x^(1/7:ℝ) ∧ |x*deriv lo x|≤B*x^(1/7:ℝ))
    (sh : ∀ x∈Ici (1:ℝ), |hi x|≤B/x ∧ |x*deriv hi x|≤B/x) :
    let F (x : ℝ) := if x≤1 then lo x else hi x
    ∃ C : ℝ,0≤C ∧ ∀ {p : ℝ},0<p →
      Summable (fun z : ℕ×ℕ => hurwitzRayArithmeticWeight z*F (((z.1*z.2:ℕ):ℝ)/p)) ∧
      |(∑' z : ℕ×ℕ,hurwitzRayArithmeticWeight z*F (((z.1*z.2:ℕ):ℝ)/p))-(hurwitzRayTransitionLinear (hurwitzRayBranchDerivative lo hi)*log p+hurwitzRayTransitionOffset (hurwitzRayBranchDerivative lo hi))|≤C*p^(-(1/14:ℝ)) := by
  intro F
  let g (x : ℝ) := if x≤1 then -deriv lo x else -deriv hi x
  have gm : Measurable g := (measurable_deriv lo).neg.ite measurableSet_Iic (measurable_deriv hi).neg
  have low (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) : |g x|≤B*x^(-(6/7:ℝ)) := by
    have h := (sl x hx).2;rw [abs_mul,abs_of_pos hx.1] at h
    dsimp only [g];rw [ite_eq_left hx.2,abs_neg,←mul_le_mul_iff_right₀ hx.1]
    apply h.trans_eq;rw [mul_comm x, mul_assoc,←rpow_add_one hx.1.ne'];norm_num
  have high (x : ℝ) (hx : x∈Ioi (1:ℝ)) : |g x|≤B*x^(-(2:ℝ)) := by
    have h1 : 1<x := hx
    have hp := zero_lt_one.trans h1;have h := (sh x h1.le).2
    rw [abs_mul,abs_of_pos hp] at h
    dsimp only [g];rw [ite_eq_right (not_le.mpr h1),abs_neg,←mul_le_mul_iff_right₀ hp]
    apply h.trans_eq;rw [mul_comm x,mul_assoc,←rpow_add_one hp.ne'];norm_num [div_eq_mul_inv,Real.rpow_neg_one]
  obtain ⟨i0,i1,i2,id⟩ := hurwitz_ray_derivative_moments gm b0 low high
  have h0 : Tendsto lo (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ => x^(1/7:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have t := (Real.continuousAt_rpow_const 0 (1/7) (Or.inr (by norm_num))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
      change Tendsto _ _ (𝓝 ((0:ℝ)^(1/7:ℝ))) at t
      rwa [Real.zero_rpow (by norm_num : (1/7:ℝ)≠0)] at t
    apply squeeze_zero_norm' (a:=fun x : ℝ => B*x^(1/7:ℝ)) _ (by simpa using hr.const_mul B)
    filter_upwards [self_mem_nhdsWithin,show Iio (1:ℝ)∈𝓝[>] 0 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx h1
    exact (sl x ⟨hx,le_of_lt h1⟩).1
  have hInf : Tendsto hi atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x : ℝ => B/x) _ (by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.const_mul B))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx;exact (sh x hx).1
  obtain ⟨rep,center⟩ := branch_tails lo hi g
    (fun x hx => by simpa only [g,ite_eq_left hx.2,neg_neg] using (dl x hx).hasDerivAt)
    (fun x (hx : 1<x) => by simpa only [g,ite_eq_right (not_le.mpr hx),neg_neg] using (dh x (mem_Ici.mpr hx.le)).hasDerivAt)
    (dh 1 (mem_Ici.mpr le_rfl)).continuousAt h0 hInf i0
  exact hurwitz_ray_abel_transition_explicit F g (lo 1-hi 1) gm rep center i0 i1 i2 id

end YoungWu
end

-- RayFullRadialCombination
section
open Finset Real Set
namespace YoungWu

private theorem radial_model_add (κ : ℕ) (z : ℕ×ℕ) (y : ℝ) :
    let A := hurwitzRadialIntegral κ y
    let N := ‖hurwitzRadialConstant κ-(log y:ℂ)‖^2
    hurwitzRayArithmeticWeight z*(if y≤1 then ‖A‖^2-N else ‖A‖^2)+
      hurwitzRayArithmeticWeight z*(if y≤1 then N else 0)=hurwitzRayArithmeticWeight z*‖A‖^2 := by
  dsimp only;split <;> ring

end YoungWu
end

-- RadialSquareBranches
section
open Real Set
namespace YoungWu

noncomputable def hurwitzRadialSquareLow (κ : ℕ) (y : ℝ) :=
  ‖hurwitzRadialIntegral κ y‖^2-‖hurwitzRadialConstant κ-(Real.log y:ℂ)‖^2

noncomputable def hurwitzRadialSquareHigh (κ : ℕ) (y : ℝ) :=
  ‖hurwitzRadialIntegral κ y‖^2

private theorem real_inner_mul (y : ℝ) (u v : ℂ) : y*inner ℝ u v=inner ℝ u ((y:ℂ)*v) := by
  rw [←real_inner_smul_right,Complex.real_smul]

private theorem square_norm_gap (a b : ℂ) :
    |‖a‖^2-‖b‖^2|≤‖a-b‖*(‖a‖+‖b‖) := by
  rw [show ‖a‖^2-‖b‖^2=(‖a‖-‖b‖)*(‖a‖+‖b‖) by ring,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (add_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem square_low_local (κ : ℕ) :
    ∃ L : ℝ,0≤L ∧ ∀ y∈Ioc (0:ℝ) 1,DifferentiableAt ℝ (hurwitzRadialSquareLow κ) y ∧
      |hurwitzRadialSquareLow κ y|≤L*y^(1/7:ℝ) ∧ |y*deriv (hurwitzRadialSquareLow κ) y|≤L*y^(1/7:ℝ) := by
  obtain ⟨C,cp,est⟩ := hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  let u := hurwitzRadialConstant κ
  let A := hurwitzRadialIntegral κ
  let P (y : ℝ) := u-(Real.log y:ℂ)
  let K := ‖u‖+28/3+C+1
  have ku : ‖u‖+28/3≤K := by dsimp [K];linarith
  have k1 : 1≤K := by dsimp [K];linarith [norm_nonneg u]
  have kp := zero_le_one.trans k1
  refine ⟨2*C*(K+1),by positivity,?_⟩
  intro y hy
  obtain ⟨yp,y1⟩ := hy
  obtain ⟨D,e,g⟩ := est yp
  change ‖A y-P y‖≤_ at e
  change ‖(y:ℂ)*deriv A y+1‖≤_ at g
  have DP : HasDerivAt P (-((y:ℂ)⁻¹)) y := by
    simpa only [P,Complex.ofReal_inv] using ((Real.hasDerivAt_log yp.ne').ofReal_comp).const_sub u
  have df := (D.hasDerivAt.norm_sq).sub DP.norm_sq
  change HasDerivAt (hurwitzRadialSquareLow κ) (2*inner ℝ (A y) (deriv A y)-2*inner ℝ (P y) (-((y:ℂ)⁻¹))) y at df
  have large : 1≤y^(-(3/28:ℝ)) := one_le_rpow_of_pos_of_le_one_of_nonpos yp y1 (by norm_num)
  have yy : y^(1/4:ℝ)≤1 := rpow_le_one yp.le y1 (by norm_num)
  have prod : y^(1/4:ℝ)*y^(-(3/28:ℝ))=y^(1/7:ℝ) := by rw [←rpow_add yp];norm_num
  have val : y^(1/4:ℝ)≤y^(1/7:ℝ) := rpow_le_rpow_of_exponent_ge yp y1 (by norm_num)
  have logb : |log y|≤(28/3)*y^(-(3/28:ℝ)) := by
    rw [abs_of_nonpos (log_nonpos yp.le y1)]
    have h := neg_rpow_div_le_log yp.le (by norm_num : (0:ℝ)<3/28)
    linarith
  have pv : ‖P y‖≤(‖u‖+28/3)*y^(-(3/28:ℝ)) := by
    apply (norm_sub_le u (Real.log y:ℂ)).trans
    rw [Complex.norm_real,Real.norm_eq_abs,add_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) large) logb
  have av : ‖A y‖≤K*y^(-(3/28:ℝ)) := by
    have a := norm_add_le (A y-P y) (P y)
    rw [sub_add_cancel] at a
    apply a.trans ((add_le_add e pv).trans ?_)
    have bc := (mul_le_of_le_one_right cp yy).trans (le_mul_of_one_le_right cp large)
    apply (add_le_add bc le_rfl).trans
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [K];linarith) (rpow_nonneg yp.le _)
  have pK := pv.trans (mul_le_mul_of_nonneg_right ku (rpow_nonneg yp.le _))
  have ac : ‖A y‖*(C*y^(1/4:ℝ))≤K*C*y^(1/7:ℝ) := by
    apply (mul_le_mul_of_nonneg_right av (by positivity : 0≤C*y^(1/4:ℝ))).trans_eq
    rw [←prod];ring
  have pc : ‖P y‖*(C*y^(1/4:ℝ))≤K*C*y^(1/7:ℝ) := by
    apply (mul_le_mul_of_nonneg_right pK (by positivity : 0≤C*y^(1/4:ℝ))).trans_eq
    rw [←prod];ring
  refine ⟨df.differentiableAt,?_,?_⟩
  · apply (square_norm_gap (A y) (P y)).trans
    apply (mul_le_mul_of_nonneg_right e (by positivity)).trans
    rw [mul_add,mul_comm (C*y^(1/4:ℝ)) ‖A y‖,mul_comm (C*y^(1/4:ℝ)) ‖P y‖]
    nlinarith only [ac,pc,mul_nonneg cp (rpow_nonneg yp.le (1/7:ℝ))]
  · rw [df.deriv]
    have id : y*(2*inner ℝ (A y) (deriv A y)-2*inner ℝ (P y) (-((y:ℂ)⁻¹)))=
        2*(inner ℝ (A y) ((y:ℂ)*deriv A y+1)-inner ℝ (A y-P y) 1) := by
      have l : inner ℝ (A y) ((y:ℂ)*deriv A y+1)=y*inner ℝ (A y) (deriv A y)+inner ℝ (A y) 1 := by
        rw [inner_add_right,real_inner_mul]
      have r : inner ℝ (A y-P y) 1=inner ℝ (A y) 1-inner ℝ (P y) 1 := inner_sub_left ..
      have c : y*inner ℝ (P y) (-((y:ℂ)⁻¹))= -inner ℝ (P y) 1 := by
        rw [real_inner_mul,mul_neg,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr yp.ne')]
        exact inner_neg_right ..
      rw [l,r]
      linarith only [c]
    rw [id,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have i1 := (abs_real_inner_le_norm (A y) ((y:ℂ)*deriv A y+1)).trans
      ((mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans ac)
    have i2 := abs_real_inner_le_norm (A y-P y) (1:ℂ)
    rw [norm_one,mul_one] at i2
    have t := (abs_sub _ _).trans (add_le_add i1 (i2.trans (e.trans (mul_le_mul_of_nonneg_left val cp))))
    linarith

private theorem square_high_local (κ : ℕ) :
    ∃ L : ℝ,0≤L ∧ ∀ y∈Ici (1:ℝ),DifferentiableAt ℝ (hurwitzRadialSquareHigh κ) y ∧
      |hurwitzRadialSquareHigh κ y|≤L/y ∧ |y*deriv (hurwitzRadialSquareHigh κ) y|≤L/y := by
  obtain ⟨C,cp,est⟩ := hurwitz_radial_far_derivative κ (1/2)
  refine ⟨2*C^2,by positivity,?_⟩
  intro y y1
  change 1≤y at y1
  have yp := zero_lt_one.trans_le y1
  obtain ⟨D,A,B⟩ := est y1
  have df := D.hasDerivAt.norm_sq
  change HasDerivAt (hurwitzRadialSquareHigh κ) _ y at df
  have sq : (C*y^(-(1/2:ℝ)))^2=C^2/y := by
    rw [mul_pow,←rpow_mul_natCast yp.le];norm_num [div_eq_mul_inv,Real.rpow_neg yp.le]
  refine ⟨df.differentiableAt,?_,?_⟩
  · rw [hurwitzRadialSquareHigh,abs_of_nonneg (sq_nonneg _)]
    exact ((pow_le_pow_left₀ (norm_nonneg _) A 2).trans_eq sq).trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) yp.le)
  · rw [df.deriv,mul_left_comm,real_inner_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have l := (abs_real_inner_le_norm _ _).trans (mul_le_mul A B (norm_nonneg _) (by positivity))
    rw [←pow_two] at l
    have e := l.trans_eq sq
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left e (by norm_num)

theorem hurwitz_radial_square_branches (κ : ℕ) :
    ∃ B : ℝ,0≤B ∧
      (∀ x∈Ioc (0:ℝ) 1,DifferentiableAt ℝ (hurwitzRadialSquareLow κ) x) ∧
      (∀ x∈Ici (1:ℝ),DifferentiableAt ℝ (hurwitzRadialSquareHigh κ) x) ∧
      (∀ x∈Ioc (0:ℝ) 1,|hurwitzRadialSquareLow κ x|≤B*x^(1/7:ℝ) ∧ |x*deriv (hurwitzRadialSquareLow κ) x|≤B*x^(1/7:ℝ)) ∧
      (∀ x∈Ici (1:ℝ),|hurwitzRadialSquareHigh κ x|≤B/x ∧ |x*deriv (hurwitzRadialSquareHigh κ) x|≤B/x) := by
  obtain ⟨L,lp,l⟩ := square_low_local κ
  obtain ⟨H,hp,h⟩ := square_high_local κ
  refine ⟨L+H,by positivity,fun x hx => (l x hx).1,fun x hx => (h x hx).1,?_,?_⟩
  · intro x hx
    have e := mul_le_mul_of_nonneg_right (show L≤L+H from le_add_of_nonneg_right hp) (rpow_nonneg hx.1.le (1/7:ℝ))
    exact ⟨(l x hx).2.1.trans e,(l x hx).2.2.trans e⟩
  · intro x hx
    have e := div_le_div_of_nonneg_right (show H≤L+H from le_add_of_nonneg_left lp) (show 0≤x from zero_le_one.trans hx)
    exact ⟨(h x hx).2.1.trans e,(h x hx).2.2.trans e⟩

end YoungWu
end

-- AllRayQuartic
section
open Finset Real
namespace YoungWu

private noncomputable def paritySquareMass (κ p : ℕ) :=
  ∑ v∈hurwitzUnitRays p (p^2),‖hurwitzSecondRadialWeight p (p^2) v κ‖^2

theorem hurwitz_all_ray_parity_comparison (κ : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime],|paritySquareMass κ p-hurwitzFullRadialEnergy κ p|≤C/p := by
  obtain ⟨A,a0,fin⟩ := hurwitz_finite_parity_diagonal κ
  obtain ⟨B,b0,tail⟩ := hurwitz_unit_ray_tail κ
  refine ⟨A+B,by positivity,fun p _ => ?_⟩
  have s := fin p
  have t := tail p
  let m := ∑ z∈hurwitzUnitRays p (p^2),hurwitzRayArithmeticWeight z*‖hurwitzRadialIntegral κ (((z.1*z.2:ℕ):ℝ)/p)‖^2
  change |paritySquareMass κ p-m|≤_ at s
  change |hurwitzFullRadialEnergy κ p-m|≤_ at t
  rw [abs_sub_comm] at t
  exact (abs_sub_le _ m _).trans ((add_le_add s t).trans_eq (add_div ..).symm)

end YoungWu
end

-- FkmMellinMode
section
open Real Finset Complex
namespace YoungWu

theorem hurwitz_power_window_variation {H B : ℕ} (hp : 0<H) (hb : H≤B) (bl : B≤3*H)
    {s : ℂ} (sr : s.re<0) :
    hurwitzWindowVariation H B (fun n=>(n:ℂ)^s)≤(1+2*‖s‖)*(H:ℝ)^s.re := by
  have sn : s≠0 := fun z => by simp [z] at sr
  have hr := Nat.cast_pos (α:=ℝ).mpr hp
  have pn : 0<(B:ℝ) := Nat.cast_pos.mpr (hp.trans_le hb)
  have endb : ‖(B:ℂ)^s‖≤(H:ℝ)^s.re := by
    rw [show (B:ℂ)=((B:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos pn]
    exact rpow_le_rpow_of_nonpos hr (Nat.cast_le.mpr hb) sr.le
  have step (i : ℕ) (hi : i∈Ioc H (B-1)) : ‖((i+1:ℕ):ℂ)^s-(i:ℂ)^s‖≤‖s‖*(H:ℝ)^(s.re-1) := by
    have ih: H ≤ i := (mem_Ioc.mp hi).1.le
    let f (x : ℝ):=(x:ℂ)^s
    have h:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (a:=(i:ℝ)) (b:=(i:ℝ)+1)
      (f':=fun x:ℝ=>s*(x:ℂ)^(s-1)) (fun x hx=>(hasDerivAt_ofReal_cpow_const
        (hr.trans_le ((Nat.cast_le.mpr ih).trans hx.1)).ne' sn).hasDerivWithinAt)
      (C:=‖s‖*(H:ℝ)^(s.re-1)) (fun x hx=>?_ ) ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
    · dsimp only [f] at h
      simpa using h
    · have hx': (H:ℝ)≤x := (Nat.cast_le.mpr ih).trans hx.1
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (hr.trans_le hx'),sub_re,one_re]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hx' (by linarith)) (norm_nonneg s)
  have card : ((Ioc H (B-1)).card:ℝ)≤2*(H:ℝ) := by simp;exact_mod_cast (show B-1-H≤2*H by omega)
  have mass := (sum_le_sum step).trans_eq (by simp only [sum_const,nsmul_eq_mul] : _=((Ioc H (B-1)).card:ℝ)*(‖s‖*(H:ℝ)^(s.re-1)))
  have powe : (H:ℝ)^(s.re-1)*(H:ℝ)=(H:ℝ)^s.re := by
    rw [←rpow_add_one hr.ne'];congr 1;ring
  unfold hurwitzWindowVariation
  calc
    _ ≤ (H:ℝ)^s.re+2*(H:ℝ)*(‖s‖*(H:ℝ)^(s.re-1)) := add_le_add endb (mass.trans (mul_le_mul_of_nonneg_right card (by positivity)))
    _ = _ := by linear_combination 2*‖s‖*powe

end YoungWu
end
