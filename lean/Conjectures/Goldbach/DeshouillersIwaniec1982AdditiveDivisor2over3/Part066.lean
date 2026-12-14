import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part065

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
noncomputable section
open Classical

set_option maxHeartbeats 800000 in
theorem edge_card (S : Finset ℕ) {c Δ : ℝ} (hc : 0≤c) (hd : 0≤Δ) :
    ((S.filter (fun (n : ℕ) => c < (n:ℝ) ∧ (n:ℝ) ≤ c+Δ)).card:ℝ) ≤ Δ+1 := by
  let A : Finset ℕ := S.filter (fun (n : ℕ) => c < (n:ℝ) ∧ (n:ℝ) ≤ c+Δ)
  have sub : A ⊆ Finset.Ioc ⌊c⌋₊ ⌊c+Δ⌋₊ := by
    intro n hn;obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hn).2
    exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast (Nat.floor_le hc).trans_lt h1,Nat.le_floor h2⟩
  have cnt := Finset.card_le_card sub
  rw [Nat.card_Ioc] at cnt
  have ce : ⌊c⌋₊ ≤ ⌊c+Δ⌋₊ := Nat.floor_mono (by linarith)
  have a : (A.card:ℝ) ≤ ((⌊c+Δ⌋₊-⌊c⌋₊:ℕ):ℝ) := by exact_mod_cast cnt
  rw [Nat.cast_sub ce] at a
  linarith only [a,Nat.floor_le (add_nonneg hc hd),Nat.lt_floor_add_one c]

set_option maxHeartbeats 800000 in
def dyadicIndicator (M x : ℝ) : ℂ := if M<x ∧ x≤2*M then 1 else 0

set_option maxHeartbeats 800000 in
theorem discrete_boundary {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0<C ∧ ∀ {M Δ : ℝ} (h : ℕ),1≤M → (h:ℝ) ≤ M → 1≤Δ → Δ≤M →
      let S := Finset.Icc 1 ⌊4*M⌋₊
      let d (n : ℕ) := ((n.divisors.card*(n+h).divisors.card:ℕ):ℂ)
      ‖(∑ n∈S, d n*sharpWindow M Δ n)-(∑ n∈S,d n*dyadicIndicator M n)‖ ≤ C*Δ*M^δ := by
  obtain ⟨D,hD,bd⟩ := InverseCompletion.farey_divisors_card_le_rpow (δ/2) (by linarith)
  let K := D^2*(5:ℝ)^δ
  have hK : 0<K := by dsimp only [K];positivity
  refine ⟨8*K,by positivity,?_⟩
  intro M Δ h hm hh hd hΔ
  let S := Finset.Icc 1 ⌊4*M⌋₊
  let d (n : ℕ) := ((n.divisors.card*(n+h).divisors.card:ℕ):ℂ)
  let V := 2*K*M^δ
  let edge (c : ℝ) (n : ℕ) : Prop := c < (n:ℝ) ∧ (n:ℝ) ≤ c+Δ
  have hm0 := zero_lt_one.trans_le hm
  have hd0 := zero_lt_one.trans_le hd
  have hV : 0≤V := by dsimp only [V];positivity
  have db (n : ℕ) (hn : n∈S) : ‖d n‖ ≤ K*M^δ := by
    obtain ⟨np,nu⟩ := Finset.mem_Icc.mp hn
    have n4 := (Nat.le_floor_iff (by positivity : 0≤4*M)).mp nu
    have b (a : ℕ) (ap : 1≤a) (le : (a:ℝ)≤5*M) : (a.divisors.card:ℝ) ≤ D*(5*M)^(δ/2) :=
      (bd a ap).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) le (by linarith)) (by linarith))
    dsimp only [d];rw [Complex.norm_natCast,Nat.cast_mul]
    apply (mul_le_mul (b n np (by linarith)) (b (n+h) (by omega) (by push_cast;linarith)) (Nat.cast_nonneg _) (by positivity)).trans_eq
    calc _ = D^2*((5*M)^(δ/2)*(5*M)^(δ/2)) := by ring
         _ = _ := by rw [←Real.rpow_add (by positivity),show δ/2+δ/2=δ by ring,Real.mul_rpow (by norm_num : (0:ℝ)≤5) hm0.le];dsimp only [K];ring
  have wi := (sharpWindow_data hm0 hd0 hΔ).2.1
  obtain ⟨below,mid,above⟩ := sharpWindow_flat hm0 hd0
  have term (n : ℕ) (hn : n∈S) :
      ‖d n*sharpWindow M Δ n-d n*dyadicIndicator M n‖ ≤
      (if edge M n then V else 0)+(if edge (2*M) n then V else 0) := by
    have ub : ‖d n*sharpWindow M Δ n-d n*dyadicIndicator M n‖ ≤ V := by
      rw [←mul_sub,norm_mul]
      have iv : ‖dyadicIndicator M n‖ ≤ 1 := by unfold dyadicIndicator;split <;> simp
      exact (mul_le_mul (db n hn) ((norm_sub_le ..).trans (by linarith [wi n,iv] : ‖sharpWindow M Δ n‖+‖dyadicIndicator M n‖ ≤ 2)) (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [V];ring)
    by_cases e1 : edge M n <;> by_cases e2 : edge (2*M) n <;> simp only [e1,e2,ite_true,ite_false,zero_add,add_zero]
    · exact ub.trans (by linarith)
    · exact ub
    · exact ub
    · have same : sharpWindow M Δ n = dyadicIndicator M n := by
        by_cases a : (n:ℝ) ≤ M
        · rw [below _ a];simp [dyadicIndicator,not_lt_of_ge a]
        · have m : M+Δ ≤ (n:ℝ) := le_of_lt (lt_of_not_ge (fun z => e1 ⟨lt_of_not_ge a,z⟩))
          by_cases t : (n:ℝ) ≤ 2*M
          · rw [mid _ m t];simp [dyadicIndicator,lt_of_not_ge a,t]
          · have v : 2*M+Δ ≤ (n:ℝ) := le_of_lt (lt_of_not_ge (fun z => e2 ⟨lt_of_not_ge t,z⟩))
            rw [above _ v];simp [dyadicIndicator,t]
      simp [same]
  have cost (c : ℝ) (hc : 0≤c) : (∑ n∈S,if edge c n then V else 0) ≤ (Δ+1)*V := by
    rw [←Finset.sum_filter];simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (edge_card S hc hd0.le) hV
  change ‖(∑ n∈S,_)-(∑ n∈S,_)‖ ≤ _
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans ((Finset.sum_le_sum term).trans _)
  rw [Finset.sum_add_distrib]
  apply (add_le_add (cost M hm0.le) (cost (2*M) (by positivity))).trans
  dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hK.le (Real.rpow_nonneg hm0.le δ))]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

theorem density_power_bound (h : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ M:ℝ,2≤M → ∀ x∈Icc (M/2) (4*M), |sharpDensity h x| ≤ C*M^δ := by
  let G := (4:ℝ)^(δ/2)/(δ/2)
  have g0 : 0≤G := by dsimp only [G];positivity
  refine ⟨|estermannC2 h| *G^2+|estermannC1 h| *G+|estermannC0 h|,by positivity,?_⟩
  intro M hm x hx
  have hm1 : 1≤M := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hx1 : 1≤x := by linarith [hx.1]
  have hp : 0 < δ/2 := by linarith
  have log := (Real.log_le_rpow_div (zero_le_one.trans hx1) hp).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans hx1) hx.2 hp.le) hp.le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hm0.le] at log
  have lb : |Real.log x| ≤ G*M^(δ/2) := by rw [abs_of_nonneg (Real.log_nonneg hx1)];exact log.trans_eq (by dsimp only [G];ring)
  have sq : (M^(δ/2))^2=M^δ := by rw [sq,←Real.rpow_add hm0];congr 1;ring
  have ub := pow_le_pow_left₀ (abs_nonneg _) lb 2
  rw [mul_pow,sq] at ub
  have ls := lb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : δ/2≤δ)) g0)
  have p1 := Real.one_le_rpow hm1 hδ.le
  unfold sharpDensity
  apply (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (le_refl _)).trans _)
  rw [abs_mul,abs_pow,abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left ub (abs_nonneg (estermannC2 h)),mul_le_mul_of_nonneg_left ls (abs_nonneg (estermannC1 h)),
    mul_le_mul_of_nonneg_left p1 (abs_nonneg (estermannC0 h))]

theorem continuous_boundary (h : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ {M Δ : ℝ},2≤M → 0<Δ → Δ≤M →
      ‖(∫ x in (M/2)..(4*M),sharpWindow M Δ x*(sharpDensity h x:ℂ))-
        (∫ x in M..(2*M),(sharpDensity h x:ℂ))‖ ≤ C*Δ*M^δ := by
  obtain ⟨D,hD,bd⟩ := density_power_bound h hδ
  refine ⟨3*D,by positivity,?_⟩
  intro M Δ hm hd hΔ
  have hm0 : 0<M := by linarith
  let V := D*M^δ
  let f (x : ℝ) : ℂ := sharpDensity h x
  let F (x : ℝ) := sharpWindow M Δ x*f x
  have hw := sharpWindow_data hm0 hd hΔ
  obtain ⟨z1,mid,z2⟩ := sharpWindow_flat hm0 hd
  have hfc (x : ℝ) (xp : 0<x) : ContinuousAt f x := by
    have lg := Real.continuousAt_log xp.ne'
    exact Complex.continuous_ofReal.continuousAt.comp (((continuousAt_const.mul (lg.pow 2)).add (continuousAt_const.mul lg)).add continuousAt_const)
  have fint (a b : ℝ) (ha : 0<a) (hab : a≤b) : IntervalIntegrable f volume a b :=
    (continuousOn_of_forall_continuousAt (fun x (hx : x∈Icc a b) => hfc x (ha.trans_le hx.1))).intervalIntegrable_of_Icc hab
  have Fint (a b : ℝ) (ha : 0<a) (hab : a≤b) : IntervalIntegrable F volume a b :=
    (continuousOn_of_forall_continuousAt (fun x (hx : x∈Icc a b) => hw.1.continuous.continuousAt.mul (hfc x (ha.trans_le hx.1)))).intervalIntegrable_of_Icc hab
  let I (t : ℝ → ℂ) (a b : ℝ) := ∫ x in a..b,t x
  have edge (t : ℝ → ℂ) (a : ℝ) (hlo : M/2≤a) (hhi : a+Δ ≤ 4*M) (ti : IntervalIntegrable t volume a (a+Δ))
      (bt : ∀ x∈Icc (M/2) (4*M),‖t x‖≤V) : ‖I t a (a+Δ)‖ ≤ Δ*V := by
    apply (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
    calc _ ≤ ∫ _ in a..(a+Δ),V := intervalIntegral.integral_mono_on (by linarith) ti.norm intervalIntegrable_const
           (fun x hx => bt x ⟨hlo.trans hx.1,hx.2.trans hhi⟩)
         _ = _ := by simp [smul_eq_mul]
  have bf (x : ℝ) (hx : x∈Icc (M/2) (4*M)) : ‖f x‖≤V := by simpa only [f,Complex.norm_real,Real.norm_eq_abs] using bd M hm x hx
  have bF (x : ℝ) (hx : x∈Icc (M/2) (4*M)) : ‖F x‖≤V := by
    dsimp only [F];rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hw.2.1 _) (norm_nonneg _)).trans (by simpa using bf x hx)
  have zero (a b : ℝ) (hab : a≤b) (z : ∀ x∈Icc a b,sharpWindow M Δ x=0) : I F a b=0 := by
    calc _ = ∫ _ in a..b,(0:ℂ) := intervalIntegral.integral_congr (fun x hx => by rw [uIcc_of_le hab] at hx;change sharpWindow M Δ x*f x=0;rw [z x hx,zero_mul])
         _ = _ := by simp
  have hi1 := zero (M/2) M (by linarith) (fun x hx => z1 x hx.2)
  have hi2 := zero (2*M+Δ) (4*M) (by linarith) (fun x hx => z2 x hx.1)
  have same : I F (M+Δ) (2*M)=I f (M+Δ) (2*M) := intervalIntegral.integral_congr (fun x hx => by
    rw [uIcc_of_le (by linarith : M+Δ≤2*M)] at hx;change sharpWindow M Δ x*f x=f x;rw [mid x hx.1 hx.2,one_mul])
  have spl (a b c : ℝ) (ap : 0<a) (ab : a≤b) (bc : b≤c) : I F a b+I F b c=I F a c :=
    intervalIntegral.integral_add_adjacent_intervals (Fint a b ap ab) (Fint b c (ap.trans_le ab) bc)
  have splf : I f M (M+Δ)+I f (M+Δ) (2*M)=I f M (2*M) :=
    intervalIntegral.integral_add_adjacent_intervals (fint M (M+Δ) hm0 (by linarith)) (fint (M+Δ) (2*M) (by linarith) (by linarith))
  have eq : I F (M/2) (4*M)-I f M (2*M)=I F M (M+Δ)+I F (2*M) (2*M+Δ)-I f M (M+Δ) := by
    linear_combination hi1+hi2+same + spl (M/2) M (M+Δ) (by linarith) (by linarith) (by linarith) * (-1) - spl (M/2) (M+Δ) (2*M) (by linarith) (by linarith) (by linarith) - spl (M/2) (2*M) (2*M+Δ) (by linarith) (by linarith) (by linarith) - spl (M/2) (2*M+Δ) (4*M) (by linarith) (by linarith) (by linarith) +splf
  change ‖I F _ _-I f _ _‖ ≤ _
  rw [eq];apply (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) (le_refl _)).trans _)
  have e1 := edge F M (by linarith) (by linarith) (Fint _ _ hm0 (by linarith)) bF
  have e2 := edge F (2*M) (by linarith) (by linarith) (Fint _ _ (by linarith) (by linarith)) bF
  have e3 := edge f M (by linarith) (by linarith) (fint _ _ hm0 (by linarith)) bf
  dsimp only [V] at e1 e2 e3;linarith
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 MeasureTheory Filter
noncomputable section
open Classical

set_option maxHeartbeats 600000 in
def sharpCount (h : ℕ) (x : ℝ) : ℝ :=
  ∑ n∈Finset.Icc 1 ⌊x⌋₊,(n.divisors.card:ℝ)*(n+h).divisors.card
set_option maxHeartbeats 600000 in
def sharpError (h : ℕ) (x : ℝ) := sharpCount h x-sharpMain h x

set_option maxHeartbeats 600000 in
theorem indicator_counts (h : ℕ) {M : ℝ} (hm : 0<M) :
    (∑ n∈Finset.Icc 1 ⌊4*M⌋₊,((n.divisors.card*(n+h).divisors.card:ℕ):ℂ)*dyadicIndicator M n) =
      ((sharpCount h (2*M)-sharpCount h M:ℝ):ℂ) := by
  let S := Finset.Icc 1 ⌊4*M⌋₊
  let P (n : ℕ) := M < (n:ℝ) ∧ (n:ℝ) ≤ 2*M
  let d (n : ℕ) : ℂ := ((n.divisors.card*(n+h).divisors.card:ℕ):ℂ)
  have fs : S.filter P = Finset.Ioc ⌊M⌋₊ ⌊2*M⌋₊ := by
    ext n;rw [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨_,ln,hn⟩
      exact ⟨by exact_mod_cast (Nat.floor_le hm.le).trans_lt ln,Nat.le_floor hn⟩
    · rintro ⟨ln,hn⟩
      have up := (Nat.le_floor_iff (by positivity : 0≤2*M)).mp hn
      have lo : M < (n:ℝ) := (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast ln)
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor (by linarith)⟩,lo,up⟩
  have e : (∑ n∈S,d n*dyadicIndicator M n) = ∑ n∈Finset.Ioc ⌊M⌋₊ ⌊2*M⌋₊,d n := by
    rw [←fs,Finset.sum_filter];apply Finset.sum_congr rfl;intro n _
    by_cases pn : P n <;> simp [dyadicIndicator,P] at pn ⊢ <;> simp_all [P]
  have le : ⌊M⌋₊ ≤ ⌊2*M⌋₊ := Nat.floor_mono (by linarith)
  have parts : Finset.Icc 1 ⌊2*M⌋₊ = Finset.Icc 1 ⌊M⌋₊ ∪ Finset.Ioc ⌊M⌋₊ ⌊2*M⌋₊ := by ext n;simp only [Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union];omega
  have dis : Disjoint (Finset.Icc 1 ⌊M⌋₊) (Finset.Ioc ⌊M⌋₊ ⌊2*M⌋₊) := Finset.disjoint_left.mpr (fun n a b => (not_lt_of_ge (Finset.mem_Icc.mp a).2) (Finset.mem_Ioc.mp b).1)
  change (∑ n∈S,d n*dyadicIndicator M n) = _
  rw [e];simp only [sharpCount,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,parts,Finset.sum_union dis]
  dsimp only [d];push_cast;ring

set_option maxHeartbeats 600000 in
theorem sharpError_local (h : ℕ) (R : ℝ) : ∃ B : ℝ,∀ x∈Icc (1:ℝ) R,|sharpError h x| ≤ B := by
  have con : ContinuousOn (sharpMain h) (Icc 1 R) := continuousOn_of_forall_continuousAt (fun x hx => (sharpMain_derivative h (zero_lt_one.trans_le hx.1)).continuousAt)
  obtain ⟨B,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn con
  refine ⟨sharpCount h R+B,fun x hx => ?_⟩
  have n : 0 ≤ sharpCount h x := Finset.sum_nonneg fun i _ => by positivity
  have le : sharpCount h x ≤ sharpCount h R := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hx.2)) (fun i _ _ => by positivity)
  apply (abs_sub ..).trans
  rw [abs_of_nonneg n];exact add_le_add le (by simpa only [Real.norm_eq_abs] using bd x hx)
end
end DiAdditiveResearch.Arithmetic
end
