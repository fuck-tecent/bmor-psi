import Conjectures.Erdos.P389.Part016


                    
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_floor_twice {T p : ℕ} (hp : 0 < p) (h : p ≤ T) :
    (T:ℝ) / p ≤ 2 * ((T/p:ℕ):ℝ) := by
  have hone : 1 ≤ T / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h)
  have he := Nat.mul_le_mul_right p (show T / p + 1 ≤ 2 * (T / p) by omega)
  rw [add_mul,one_mul] at he
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_div_mul_add hp).le.trans he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_theta_bound {T : ℕ} (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ p ≤ T) :
    ∑ p ∈ S, Real.log p ≤ Real.log 4 * T := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (T:ℝ)))
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun p h => Nat.mem_primesLE.mpr (hp p h).symm
  · intro p h _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.pos)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_window {T L : ℕ} (hT : 0 < T) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≤ T ∧ T / p ≤ L) :
    (∑ p ∈ S, Real.log p / p) ≤ 2 * Real.log 4 * (1 + Real.log L) := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have ht : (0:ℝ) < T := by positivity
  have hs : ∀ p ∈ S, (((T/p:ℕ):ℝ) * Real.log p) =
      ∑ m ∈ Icc 1 L, if m ≤ T/p then Real.log p else 0 := by
    intro p h
    rw [← sum_filter]
    have he : (Icc 1 L).filter (fun m => m ≤ T/p) = Icc 1 (T/p) := by
      ext m
      have := (hp p h).2.2
      simp only [mem_filter,mem_Icc]
      omega
    rw [he,sum_const,nsmul_eq_mul,Nat.card_Icc]
    simp
  have hm : (∑ m ∈ Icc 1 L, (m:ℝ)⁻¹) ≤ 1 + Real.log L := by
    have := harmonic_le_one_add_log L
    rw [harmonic_eq_sum_Icc] at this
    simpa only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using this
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ ≤ 2 * ∑ p ∈ S, ∑ m ∈ Icc 1 L, if m ≤ T/p then Real.log p else 0 := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum ?_
      intro p h
      rw [← hs p h,←mul_assoc]
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hp p h).1.pos)
      rw [show (T:ℝ) * (Real.log p / p) = (T:ℝ) / p * Real.log p by ring]
      exact mul_le_mul_of_nonneg_right (e396_floor_twice (hp p h).1.pos (hp p h).2.1) hlog
    _ ≤ 2 * ∑ m ∈ Icc 1 L, Real.log 4 * T * (m:ℝ)⁻¹ := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro m h
      rw [←sum_filter]
      refine le_trans (e396_theta_bound (T := T/m) _ ?_) ?_
      · intro p h'
        obtain ⟨hp',hm'⟩ := mem_filter.mp h'
        exact ⟨(hp p hp').1, (Nat.le_div_iff_mul_le (mem_Icc.mp h).1).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (hp p hp').1.pos).mp hm')⟩
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le h4
    _ ≤ 2 * (Real.log 4 * T * (1 + Real.log L)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by norm_num)
    _ = _ := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_prime_window {u X T L : ℕ} (hX : 1 < X) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ X < p^u ∧ p ≤ T ∧ T / p ≤ L) :
    (∑ p ∈ S, (p:ℝ)⁻¹) * Real.log X ≤
      (u:ℝ) * (2 * Real.log 4 * (1 + Real.log L)) := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ Real.log L := by
    rcases Nat.eq_zero_or_pos L with rfl|hL
    · simp
    exact Real.log_nonneg (by exact_mod_cast hL)
  rcases Nat.eq_zero_or_pos T with rfl|ht
  · have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
      (hp p h).1.pos.not_ge (hp p h).2.2.1
    rw [hs,sum_empty,zero_mul]
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e396_prime_window ht S
    (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩)) (Nat.cast_nonneg u))
  rw [sum_mul,mul_sum]
  refine sum_le_sum ?_
  intro p h
  have hh := Real.log_le_log (by exact_mod_cast (show 0 < X by omega) : (0:ℝ) < X)
    (show (X:ℝ) ≤ (p:ℝ)^u by exact_mod_cast (hp p h).2.1.le)
  rw [Real.log_pow] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (p:ℝ)⁻¹)).trans_eq (by ring)
end

               
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_roughC (u : ℕ) : ℝ := u * (6 * Real.log 4)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_roughC_nonneg (u : ℕ) : 0 ≤ e396_roughC u := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold e396_roughC
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_prime_mass {u X T L k : ℕ} (hX : 1 < X) (hk : 0 < k)
    (hlog : (k : ℝ) ≤ Real.log X) (hL0 : 0 < L) (hL : L^k ≤ X^2) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ X < p^u ∧ p ≤ T ∧ T / p ≤ L) :
    (∑ p ∈ S, (p:ℝ)⁻¹) ≤ e396_roughC u / k := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hk0 : (0:ℝ) < k := by positivity
  have he := Real.log_le_log (by positivity : 0 < (L:ℝ)^k)
    (show (L:ℝ)^k ≤ (X:ℝ)^2 by exact_mod_cast hL)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at he
  rw [le_div_iff₀ hk0]
  apply (mul_le_mul_iff_left₀ (hk0.trans_le hlog)).mp
  calc
    _ = ((∑ p ∈ S, (p:ℝ)⁻¹) * Real.log X) * k := by ring
    _ ≤ (u:ℝ) * (2 * Real.log 4 * (1 + Real.log L)) * k :=
      mul_le_mul_of_nonneg_right (e396_rough_prime_window hX S hp) hk0.le
    _ = ((u:ℝ) * (2 * Real.log 4)) * (k * (1 + Real.log L)) := by ring
    _ ≤ ((u:ℝ) * (2 * Real.log 4)) * (3 * Real.log X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold e396_roughC; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_mass {u X Y : ℕ} (hX : 1 < X) (hlog : 1 ≤ Real.log X)
    (hY : 0 < Y) (hYX : Y ≤ X^2) :
    (∑ d ∈ e396_roughSet u X Y, (d:ℝ)⁻¹) ≤ Real.exp (e396_roughC u) := by
  let S := Y.primesLE.filter (fun p => X < p^u)
  have hs : ∀ p ∈ S, p.Prime ∧ X < p^u ∧ p ≤ Y ∧ Y/p ≤ Y := by
    intro p hp
    obtain ⟨hl,hh⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hl).2,hh,(Nat.mem_primesLE.mp hl).1,Nat.div_le_self _ _⟩
  have hm := e396_rough_prime_mass (k:=1) hX (by decide)
    (by simpa using hlog) hY (by simpa using hYX) S hs
  rw [Nat.cast_one,div_one] at hm
  have he : (e396_roughSet u X Y).image Nat.primeFactors ⊆ S.powerset := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    obtain ⟨hd0,hle,_,hp⟩ := e396_rough_mem.mp hd
    refine mem_powerset.mpr ?_
    intro p h
    obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hd0 hdiv).trans hle,hpp⟩,hp p h⟩
  calc
    _ ≤ ∑ t ∈ S.powerset, ∏ p ∈ t, (p:ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn Nat.primeFactors (e396_rough_inj u X Y) he ?_
        (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
      intro d hd
      rw [prod_inv_distrib,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree
        (e396_rough_mem.mp hd).2.2.1]
    _ = ∏ p ∈ S, (1 + (p:ℝ)⁻¹) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ p ∈ S, (p:ℝ)⁻¹) := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => by positivity)
        (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ _ := Real.exp_le_exp.mpr hm
end

               
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_tail {u X H R k : ℕ} (hX : 1 < X) (hk : 0 < k)
    (hlog : (k : ℝ) ≤ Real.log X) (hR : 0 < R) (hRk : R^k ≤ X)
    (hH : 0 < H) (hHk : H^k ≤ X) :
    (∑ d ∈ (e396_roughSet u X (X*H) \ e396_roughSet u X (X/R)), (d:ℝ)⁻¹) ≤
      Real.exp (e396_roughC u) * (e396_roughC u / k) := by
  let Y := X * H
  let D := e396_roughSet u X Y
  let S := D \ e396_roughSet u X (X/R)
  let P := fun b : ℕ => (Y/b).primesLE.filter (fun p => X < p^u ∧ Y/b/p ≤ R*H)
  have hRH : (R*H)^k ≤ X^2 := by rw [mul_pow,sq]; exact Nat.mul_le_mul hRk hHk
  have hp : ∀ b, (∑ p ∈ P b, (p:ℝ)⁻¹) ≤ e396_roughC u / k := by
    intro b
    refine e396_rough_prime_mass (T := Y/b) hX hk hlog (by positivity) hRH _ ?_
    intro p h
    obtain ⟨hl,hh,hu⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primesLE.mp hl).2,hh,(Nat.mem_primesLE.mp hl).1,hu⟩
  let f : ℕ → Σ _ : ℕ, ℕ := fun d => ⟨d/d.minFac,d.minFac⟩
  have he : ∀ d, (f d).1 * (f d).2 = d := fun d => Nat.div_mul_cancel (Nat.minFac_dvd d)
  have hf : Set.InjOn f (↑S : Set ℕ) := by
    intro d _ e _ h
    exact (he d).symm.trans ((congrArg (fun z : Σ _ : ℕ, ℕ => z.1 * z.2) h).trans (he e))
  have hs : S.image f ⊆ D.sigma P := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    obtain ⟨hd,hnot⟩ := mem_sdiff.mp hd
    obtain ⟨hd0,hle,hsq,hpr⟩ := e396_rough_mem.mp hd
    change 0 < d at hd0
    have hu : X/R < d := lt_of_not_ge (fun h => hnot (e396_rough_mem.mpr ⟨hd0,h,hsq,hpr⟩))
    have hrx : R ≤ X := (le_self_pow₀ (show 1 ≤ R from hR) hk.ne').trans hRk
    have hd1 : 1 < d := lt_of_le_of_lt ((Nat.one_le_div_iff hR).mpr hrx) hu
    have hprime := Nat.minFac_prime hd1.ne'
    have hdiv := Nat.minFac_dvd d
    have hbd := Nat.div_dvd_of_dvd hdiv
    have hb : 0 < d / d.minFac :=
      Nat.div_pos (Nat.le_of_dvd hd0 hdiv) hprime.pos
    have hbn : d / d.minFac ∈ D := e396_rough_mem.mpr
      ⟨hb,(Nat.div_le_self _ _).trans hle,hsq.squarefree_of_dvd hbd,
        fun p hh => hpr _ (Nat.primeFactors_mono hbd hd0.ne' hh)⟩
    refine mem_sigma.mpr ⟨hbn,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hprime⟩,
      hpr d.minFac (Nat.mem_primeFactors.mpr ⟨hprime,hdiv,hd0.ne'⟩),?_⟩⟩
    · exact (Nat.le_div_iff_mul_le hb).mpr ((Nat.mul_div_cancel' hdiv).trans_le hle)
    change Y/(d/d.minFac)/d.minFac ≤ R*H
    rw [Nat.div_div_eq_div_mul,Nat.div_mul_cancel hdiv]
    refine le_of_lt ((Nat.div_lt_iff_lt_mul hd0).mpr ?_)
    change X*H < R*H*d
    rw [mul_right_comm R H d,mul_comm R d]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.div_lt_iff_lt_mul hR).mp hu) hH
  have hYX : Y ≤ X^2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ ((le_self_pow₀ (show 1 ≤ H from hH) hk.ne').trans hHk)
  calc
    _ ≤ ∑ t ∈ D.sigma P, (t.1:ℝ)⁻¹ * (t.2:ℝ)⁻¹ := by
        refine sum_le_sum_of_injOn f hf hs ?_ (fun _ _ _ => by positivity)
        intro d _
        rw [← mul_inv, ← Nat.cast_mul,he]
    _ ≤ ∑ b ∈ D, (b:ℝ)⁻¹ * (e396_roughC u / k) := by
        rw [sum_sigma]
        refine sum_le_sum fun b _ => ?_
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hp b) (by positivity)
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (e396_rough_mass hX ((show 1 ≤ (k:ℝ) by exact_mod_cast hk).trans hlog) (show 0<Y by unfold Y; positivity) hYX) (div_nonneg (e396_roughC_nonneg _) (by positivity))
end

               
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mult_harm_double {X d : ℕ} (hX : 0 < X) (hd : 0 < d) :
    (∑ n ∈ Ico X (X*2), if d ∣ n then (n:ℝ)⁻¹ else 0) ≤ 2 * (d:ℝ)⁻¹ := by
  let S := (Ico X (X*2)).filter (fun n => d ∣ n)
  have hc : S.card ≤ X*2/d := by
    refine le_trans (card_le_card_of_injOn (fun n : ℕ => n/d)
      (t := Icc 1 (X*2/d)) ?_ ?_) ?_
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨(Nat.one_le_div_iff hd).mpr
        (Nat.le_of_dvd (hX.trans_le hl) (mem_filter.mp hn).2),Nat.div_le_div_right hu.le⟩
    · intro n hn m hm h
      exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
        ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
    simp
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ ((X:ℝ)⁻¹) ?_).trans ?_
  · intro n hn
    exact inv_anti₀ (by positivity) (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1)
  rw [nsmul_eq_mul]
  have hcard : (S.card:ℝ) ≤ (((X*2:ℕ):ℝ) / d) :=
    (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (X:ℝ)⁻¹)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mult_harm_dyadic {X d : ℕ} (hX : 0 < X) (hd : 0 < d) (t : ℕ) :
    (∑ n ∈ Ico X (X*2^t), if d ∣ n then (n:ℝ)⁻¹ else 0) ≤ (t:ℝ) * (2 * (d:ℝ)⁻¹) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hl : X ≤ X * 2 ^ t := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : X * 2 ^ t ≤ X * 2 ^ t * 2 := Nat.le_mul_of_pos_right _ (by decide)
    rw [pow_succ,← Nat.mul_assoc,← sum_Ico_consecutive _ hl hu,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (e396_mult_harm_double (by positivity) hd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mult_harm {X d : ℕ} (hX : 0 < X) (hd : 0 < d) (t : ℕ) :
    lowDigitRAvg X (X*2^t) (fun n => if d ∣ n then 1 else 0) ≤ 4 * (d:ℝ)⁻¹ := by
  have he : lowDigitRAvg X (X*2^t) (fun n => if d ∣ n then 1 else 0) =
      (∑ n ∈ Ico X (X*2^t), if d ∣ n then (n:ℝ)⁻¹ else 0) / lowDigitHarm X (X*2^t) := by
    rw [lowDigitRAvg,sum_div]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp [lowDigitWeightAB]
  rw [he]
  rcases (lowDigitHarm_nonneg X (X*2^t)).eq_or_lt with heq|hp
  · rw [← heq,div_zero]; positivity
  rw [div_le_iff₀ hp]
  exact (e396_mult_harm_dyadic hX hd t).trans
    ((show (t:ℝ) * (2 * (d:ℝ)⁻¹) = 4 * (d:ℝ)⁻¹ * (t/2) by ring).trans_le
      (mul_le_mul_of_nonneg_left (e396_harm_dyadic hX t).1 (by positivity)))
end

                 
section
open Filter Topology Finset

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_point {u X D Y n : ℕ} (hn : 0 < n) (hnY : n ≤ Y) (hD : D ≤ Y) :
    |e396_roughApprox u X D n - (if e396_SmoothAt u X n then 1 else 0)| ≤
      ∑ d ∈ e396_roughSet u X Y \ e396_roughSet u X D, if d ∣ n then 1 else 0 := by
  rw [← e396_rough_full hn hnY,abs_sub_comm,e396_roughApprox,e396_roughApprox,
    ← sum_sdiff_eq_sub (e396_rough_mono u X hD)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d _ => ?_
  split <;> simp [e396_roughCoeff_abs]

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_error {u X t D : ℕ} (hX : 0 < X) (hD : D ≤ X*2^t) :
    lowDigitRAvg X (X*2^t) (fun n => |e396_roughApprox u X D n -
      (if e396_SmoothAt u X n then 1 else 0)|) ≤
      4 * (∑ d ∈ e396_roughSet u X (X*2^t) \ e396_roughSet u X D, (d:ℝ)⁻¹) := by
  let S := e396_roughSet u X (X*2^t) \ e396_roughSet u X D
  calc
    _ ≤ lowDigitRAvg X (X*2^t) (fun n => ∑ d ∈ S, if d ∣ n then 1 else 0) := by
        unfold lowDigitRAvg
        refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (lowDigitWeightAB_nonneg _ _ _)
        obtain ⟨hl,hu⟩ := mem_Ico.mp hn
        exact e396_rough_point (hX.trans_le hl) hu.le hD
    _ = ∑ d ∈ S, lowDigitRAvg X (X*2^t) (fun n => if d ∣ n then 1 else 0) := by
        simp only [lowDigitRAvg,mul_sum]
        rw [sum_comm]
    _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun d hd =>
          e396_mult_harm hX (e396_rough_mem.mp (mem_sdiff.mp hd).1).1 _

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_window (u k : ℕ) (hk : 0 < k) : ∀ᶠ X in atTop, ∀ R : ℕ, 0 < R → R^k ≤ X →
   (∀ n ∈ Ico X (e396_B X), |e396_roughApprox u X (X/R) n| ≤ (2:ℝ)^(2*u)) ∧
   (∑ d ∈ e396_roughSet u X (X/R), |e396_roughCoeff d| / d) ≤ Real.exp (e396_roughC u) ∧
   lowDigitRAvg X (e396_B X) (fun n => |e396_roughApprox u X (X/R) n -
       (if e396_SmoothAt u X n then 1 else 0)|) ≤ 4 * (Real.exp (e396_roughC u) * (e396_roughC u / k)) := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,ht.eventually_ge_atTop k,
    e396_B_factor_pow_le 1 k,e396_B_pow_le 1 1] with X hX hlog hHk hBx
  intro R hR hRk
  rw [one_mul] at hHk
  rw [one_mul,pow_one] at hBx
  have hX0 : 0 < X := by omega
  have hD : X/R ≤ e396_B X := (Nat.div_le_self _ _).trans (e396_B_ge X)
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact e396_rough_sup u X (X/R) n hX0 (hX0.trans_le hl) (hu.le.trans hBx)
  · simp only [e396_roughCoeff_abs,one_div]
    refine e396_rough_mass hX ((show 1 ≤ (k:ℝ) by exact_mod_cast hk).trans hlog) ?_ (hD.trans hBx)
    exact Nat.div_pos ((le_self_pow₀ (show 1 ≤ R from hR) hk.ne').trans hRk) hR
  · refine (e396_rough_error (u:=u) (t:=Nat.sqrt (Nat.log 2 X)) hX0 hD).trans ?_
    exact mul_le_mul_of_nonneg_left (e396_rough_tail hX hk hlog hR hRk (by positivity) hHk)
      (by norm_num)
end

                    
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_telescope {X Y : ℕ} (hX : 0 < X) (hY : X ≤ Y)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ n ∈ Ico X Y, (n:ℝ)⁻¹ * (g n - g (n+1)) ≤ (X:ℝ)⁻¹ * g X := by
  induction hY using Nat.decreasingInduction with
  | self =>
    rw [Ico_self,sum_empty]
    exact mul_nonneg (by positivity) (hg _)
  | of_succ n hn ih =>
    rw [sum_eq_sum_Ico_succ_bot hn,mul_sub]
    have hb := mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity : 0 < (n:ℝ)) (by exact_mod_cast n.le_succ : (n:ℝ) ≤ ((n+1:ℕ):ℝ)))
      (hg (n+1))
    linarith [ih (by omega)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_primitive {d : ℕ} (hd : 0 < d) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n ∧ g n ≤ 1) ∧
      ∀ n, 0 < n → (if d ∣ n then (1:ℝ) else 0) - (d:ℝ)⁻¹ = g n - g (n+1) := by
  refine ⟨fun n => (((n-1) % d:ℕ):ℝ) / d,?_,?_⟩
  · intro n
    exact ⟨by positivity, (div_le_one (by positivity)).mpr
      (by exact_mod_cast (Nat.mod_lt (n-1) hd).le)⟩
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  have h := Nat.mod_lt m hd
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [← Nat.mod_add_mod]
  rcases (show m % d + 1 ≤ d from h).eq_or_lt with he|hl
  · rw [he,Nat.mod_self,ite_eq_left rfl,Nat.cast_zero,zero_div,sub_zero]
    have hm : ((m % d:ℕ):ℝ) + 1 = d := by exact_mod_cast he
    field_simp
    linarith
  rw [Nat.mod_eq_of_lt hl,ite_eq_right (by omega),Nat.cast_add,Nat.cast_one]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_mult_error {X Y d : ℕ} (hX : 0 < X) (hY : X ≤ Y)
    (hH : 0 < lowDigitHarm X Y) (hd : 0 < d) :
    |lowDigitRAvg X Y (fun n => if d ∣ n then 1 else 0) - (d:ℝ)⁻¹| ≤
      (X:ℝ)⁻¹ / lowDigitHarm X Y := by
  obtain ⟨g,hg,h⟩ := e396_rough_primitive hd
  have he : lowDigitRAvg X Y (fun n => if d ∣ n then 1 else 0) - (d:ℝ)⁻¹ =
      (∑ n ∈ Ico X Y, (n:ℝ)⁻¹ * (g n - g (n+1))) / lowDigitHarm X Y := by
    rw [lowDigitRAvg,sum_div]
    conv_lhs => rhs; rw [← one_mul (d:ℝ)⁻¹,← lowDigitWeightAB_sum hH,sum_mul]
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_sub,h n (hX.trans_le (mem_Ico.mp hn).1),lowDigitWeightAB,div_mul_eq_mul_div]
  rw [he,abs_div,abs_of_pos hH]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) hH.le
  · have hs := e396_rough_telescope hX hY (fun n => 1 - g n) (fun n => sub_nonneg.mpr (hg n).2)
    simp only [sub_sub_sub_cancel_left,←neg_sub (g _) (g (_+1)),mul_neg,sum_neg_distrib] at hs
    have hu := mul_le_mul_of_nonneg_left (hg X).1 (by positivity : 0 ≤ (X:ℝ)⁻¹)
    linarith
  exact (e396_rough_telescope hX hY g (fun n => (hg n).1)).trans
    (mul_le_of_le_one_right (by positivity) (hg X).2)
end

                
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_roughAlpha (u X D : ℕ) : ℝ :=
  ∑ d ∈ e396_roughSet u X D, e396_roughCoeff d / d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_approx_mean {u X Y D : ℕ} (hX : 0 < X) (hY : X ≤ Y)
    (hH : 0 < lowDigitHarm X Y) :
    |lowDigitRAvg X Y (e396_roughApprox u X D) - e396_roughAlpha u X D| ≤
      (D:ℝ) * ((X:ℝ)⁻¹ / lowDigitHarm X Y) := by
  let S := e396_roughSet u X D
  have hc : S.card ≤ D := by
    refine le_trans (card_le_card (show S ⊆ Icc 1 D from ?_)) (by simp)
    exact fun d hd => mem_Icc.mpr ⟨(e396_rough_mem.mp hd).1,(e396_rough_mem.mp hd).2.1⟩
  have he : lowDigitRAvg X Y (e396_roughApprox u X D) - e396_roughAlpha u X D =
      ∑ d ∈ S, e396_roughCoeff d * (lowDigitRAvg X Y (fun n => if d ∣ n then 1 else 0) -
        (d:ℝ)⁻¹) := by
    simp only [lowDigitRAvg,e396_roughApprox,mul_sum]
    rw [sum_comm,e396_roughAlpha,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sub,← div_eq_mul_inv,mul_sum]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    split <;> simp [mul_comm]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    ((X:ℝ)⁻¹ / lowDigitHarm X Y) ?_).trans ?_)
  · intro d hd
    rw [abs_mul,e396_roughCoeff_abs,one_mul]
    exact e396_rough_mult_error hX hY hH (e396_rough_mem.mp hd).1
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_alpha (u k : ℕ) (hk : 0 < k) : ∀ᶠ X in atTop, ∀ R : ℕ, 0 < R → R^k ≤ X →
    |lowDigitRAvg X (e396_B X) (fun n => if e396_SmoothAt u X n then 1 else 0) -
     e396_roughAlpha u X (X/R)| ≤
      4 * (Real.exp (e396_roughC u) * (e396_roughC u / k)) + 1 / lowDigitHarm X (e396_B X) := by
  filter_upwards [e396_rough_window u k hk,e396_B_long.pos,eventually_gt_atTop 0] with X hw hh hx
  intro R hr hrk
  change 0 < lowDigitHarm X (e396_B X) at hh
  refine (abs_sub_le _ (lowDigitRAvg X (e396_B X) (e396_roughApprox u X (X/R))) _).trans
    (add_le_add ?_ ((e396_rough_approx_mean hx (e396_B_ge X) hh).trans ?_))
  · refine le_trans ?_ (hw R hr hrk).2.2
    rw [abs_sub_comm,lowDigitRAvg,lowDigitRAvg,←sum_sub_distrib,lowDigitRAvg]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (lowDigitWeightAB_nonneg _ _ _)]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hh.le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self X R))
    (by positivity : 0 ≤ (X:ℝ)⁻¹)).trans mul_inv_le_one
end

                 
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_coprime {u X M d D : ℕ} (hd : d ∈ e396_roughSet u X M)
    (hD : 0 < D) (hDX : D^u ≤ X) : D.Coprime d := by
  refine Nat.coprime_of_dvd fun p hp hpD hpd => ?_
  have hd0 : 0 < d := (e396_rough_mem.mp hd).1
  exact ((e396_rough_mem.mp hd).2.2.2 p
    (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd0.ne'⟩)).not_ge
      ((Nat.pow_le_pow_left (Nat.le_of_dvd hD hpD) _).trans hDX)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_twist_expand (u X Y M : ℕ) (g : ℕ → ℂ) :
    lowDigitAvg X Y (fun n =>
      ((e396_roughApprox u X M n - e396_roughAlpha u X M : ℝ):ℂ) * g n) =
    ∑ d ∈ e396_roughSet u X M, (e396_roughCoeff d : ℂ) *
      (lowDigitAvg X Y (fun n => if d ∣ n then g n else 0) -
        (d:ℂ)⁻¹ * lowDigitAvg X Y g) := by
  let f := fun d n : ℕ => (e396_roughCoeff d : ℂ) *
    ((if d ∣ n then g n else 0) - (d:ℂ)⁻¹ * g n)
  have he (n : ℕ) : ((e396_roughApprox u X M n - e396_roughAlpha u X M : ℝ):ℂ) * g n =
      ∑ d ∈ e396_roughSet u X M, f d n := by
    rw [e396_roughApprox,e396_roughAlpha,← sum_sub_distrib,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    unfold f
    split <;> simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_zero,div_eq_mul_inv] <;> ring
  simp_rw [he]
  rw [lowDigitAvg_sum X Y _ f]
  refine sum_congr rfl fun d _ => ?_
  unfold f
  rw [lowDigitAvg_mul,lowDigitAvg_sub,lowDigitAvg_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_twist_bound {u X Y M : ℕ} {E : ℝ} (g : ℕ → ℂ) (hE : 0 ≤ E)
    (hmass : (∑ d ∈ e396_roughSet u X M, (d:ℝ)⁻¹) ≤ Real.exp (e396_roughC u))
    (h : ∀ d ∈ e396_roughSet u X M,
      ‖lowDigitAvg X Y (fun n => if d ∣ n then g n else 0) -
        (d:ℂ)⁻¹ * lowDigitAvg X Y g‖ ≤ (d:ℝ)⁻¹ * E) :
    ‖lowDigitAvg X Y (fun n =>
      ((e396_roughApprox u X M n - e396_roughAlpha u X M : ℝ):ℂ) * g n)‖ ≤
      Real.exp (e396_roughC u) * E := by
  rw [e396_rough_twist_expand]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hmass hE))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,e396_roughCoeff_abs,one_mul]
  exact h d hd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_twist_pair {X Y D d : ℕ} {E : ℝ} (f g h : ℕ → ℂ)
    (hg : ‖lowDigitAvg X Y g - (D:ℂ)⁻¹ * lowDigitAvg X Y f‖ ≤ (D:ℝ)⁻¹ * E)
    (hh : ‖lowDigitAvg X Y h - ((D*d:ℕ):ℂ)⁻¹ * lowDigitAvg X Y f‖ ≤
      ((D*d:ℕ):ℝ)⁻¹ * E) :
    ‖lowDigitAvg X Y h - (d:ℂ)⁻¹ * lowDigitAvg X Y g‖ ≤
      (d:ℝ)⁻¹ * (2 * ((D:ℝ)⁻¹ * E)) := by
  rw [Nat.cast_mul,mul_inv,Nat.cast_mul,mul_inv] at hh
  have he : lowDigitAvg X Y h - (d:ℂ)⁻¹ * lowDigitAvg X Y g =
      (lowDigitAvg X Y h - ((D:ℂ)⁻¹ * (d:ℂ)⁻¹) * lowDigitAvg X Y f) -
      (d:ℂ)⁻¹ * (lowDigitAvg X Y g - (D:ℂ)⁻¹ * lowDigitAvg X Y f) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact (add_le_add hh (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ (d:ℝ)⁻¹))).trans_eq (by ring)
end

                
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_scale {u X R D : ℕ} {κ ε : ℝ} (hX : 0 < X)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / ((u:ℝ) + 1)) (hε₂ : ε ≤ κ/2)
    (hR : (X:ℝ)^κ ≤ R) (hD : (D:ℝ) ≤ (X:ℝ)^ε) :
    D^u ≤ X ∧ ∀ d : ℕ, d ≤ X/R → ((D*d:ℕ):ℝ) ≤ (X:ℝ)^(1-κ/2) := by
  have hx : (0:ℝ) < X := by positivity
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hr : (0:ℝ) < R := lt_of_lt_of_le (by positivity) hR
  constructor
  · have he : ε * u ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hε₁
      linarith
    have hu : (D:ℝ)^u ≤ X := by
      refine (pow_le_pow_left₀ (by positivity) hD u).trans ?_
      rw [← Real.rpow_mul_natCast hx.le]
      exact (Real.rpow_le_rpow_of_exponent_le hx' he).trans_eq (Real.rpow_one _)
    exact_mod_cast hu
  intro d hd
  have hd' : (d:ℝ) ≤ (X:ℝ)^(1-κ) := by
    rw [Real.rpow_sub hx,Real.rpow_one]
    exact ((Nat.cast_le.mpr hd).trans Nat.cast_div_le).trans
      (div_le_div_of_nonneg_left hx.le (by positivity) hR)
  rw [Nat.cast_mul]
  refine (mul_le_mul hD hd' (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le hx' (by linarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_absorb {X D u : ℕ} {ε η : ℝ} (hX : 0 < X)
    (hh : Real.exp (e396_roughC u) * 2 ≤ (X:ℝ)^(η-ε)) :
    Real.exp (e396_roughC u) * (2 * ((D:ℝ)⁻¹ * (X:ℝ)^(-η))) ≤
      (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  rw [← mul_assoc, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (X:ℝ)^(-η))).trans_eq ?_
  rw [← Real.rpow_add (by positivity : 0 < (X:ℝ)),show η-ε + -η = -ε by ring]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_roughR (k X : ℕ) := Nat.findGreatest (fun x => x^k ≤ X) X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_roughR_scale {k : ℕ} (hk : 0 < k) : ∀ᶠ X in atTop,
    0 < e396_roughR k X ∧ (e396_roughR k X)^k ≤ X ∧
    (X:ℝ)^(1/(2*(k:ℝ))) ≤ e396_roughR k X ∧ e396_roughR k X ≤ X := by
  filter_upwards [eventually_ge_atTop (2^k : ℕ),eventually_ge_atTop (2:ℕ)] with X hX hX'
  let R := e396_roughR k X
  have hr : 2 ≤ R := Nat.le_findGreatest (P := fun x => x^k ≤ X) hX' hX
  have hrk : R ^ k ≤ X := Nat.findGreatest_spec (P := fun x => x^k ≤ X) hX' hX
  have hRX : R ≤ X := (le_self_pow₀ (by omega : 1 ≤ R) hk.ne').trans hrk
  refine ⟨by change 0 < R; omega,hrk,?_,hRX⟩
  have hXR : X ≤ R^(2*k) := by
    rcases hRX.eq_or_lt with he|hl
    · exact he.symm.trans_le (le_self_pow₀ (by omega : 1 ≤ R) (by positivity))
    have hg : X < (R+1)^k := Nat.lt_of_not_ge <|
      Nat.findGreatest_is_greatest (P := fun x => x ^ k ≤ X) (Nat.lt_succ_self R) hl
    rw [pow_mul]
    exact hg.le.trans (Nat.pow_le_pow_left (by nlinarith) _)
  have he : (X:ℝ) ≤ (R:ℝ)^((2:ℝ)*k) := by
    rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,Real.rpow_natCast]
    exact_mod_cast hXR
  refine (Real.rpow_le_rpow (by positivity) he
    (by positivity : 0 ≤ 1/(2*(k:ℝ)))).trans_eq ?_
  rw [← Real.rpow_mul (by positivity : 0 ≤ (R:ℝ)),mul_one_div,
    div_self (by positivity : (2:ℝ)*k ≠ 0),Real.rpow_one]
end

               
section
open Filter Topology Finset

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_vdc_ladder (L u v k : ℕ) (f : ℕ → ℝ → ℝ) (T c C : ℝ) : Prop :=
  ∀ j ≤ k, ∀ x ∈ Set.Icc (u:ℝ) (v:ℝ),
    HasDerivAt (f j) (f (j+1) x) x ∧
    c*T/(L:ℝ)^(j+1) ≤ |f (j+1) x| ∧ |f (j+1) x| ≤ C*T/(L:ℝ)^(j+1)

section

variable {L u v k : ℕ} {f : ℕ → ℝ → ℝ} {T c C : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_ladder.gap (hf : e396_vdc_ladder L u v k f T c C)
    (j : ℕ) (hj : j ≤ k) (x h : ℝ) (hh : 0 < h)
    (hu : (u:ℝ) ≤ x) (hv : x+h ≤ (v:ℝ)) :
    c*T*h/(L:ℝ)^(j+1) ≤ |f j (x+h) - f j x| ∧
      |f j (x+h) - f j x| ≤ C*T*h/(L:ℝ)^(j+1) := by
  have hd (y : ℝ) (hy : y ∈ Set.Icc x (x+h)) :=
    (hf j hj y ⟨hu.trans hy.1,hy.2.trans hv⟩).1
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (f j) (f (j+1))
    (show x < x+h by linarith)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz))
  rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
  rw [← he,abs_mul,abs_of_pos hh,mul_div_right_comm (c*T),mul_div_right_comm (C*T)]
  have hb := (hf j hj y ⟨hu.trans hy.1.le,hy.2.le.trans hv⟩).2
  exact ⟨mul_le_mul_of_nonneg_right hb.1 hh.le,mul_le_mul_of_nonneg_right hb.2 hh.le⟩

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_ladder.diff (hf : e396_vdc_ladder L u v (k+1) f T c C)
    {h : ℕ} (hh : 0 < h) (hle : h ≤ v) :
    e396_vdc_ladder L u (v-h) k (fun j x => f j (x+h) - f j x) (T*h/L) c C := by
  intro j hj x hx
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hv : x + h ≤ (v:ℝ) := by
    have hu := hx.2
    rw [Nat.cast_sub hle] at hu
    linarith
  have hd := (hf j (by omega) (x+h) ⟨hx.1.trans (le_add_of_nonneg_right hh'.le),hv⟩).1
  have hd' := (hf j (by omega) x ⟨hx.1, by linarith⟩).1
  refine ⟨(hd.comp_add_const x (h:ℝ)).sub hd',?_⟩
  have he := hf.gap (j+1) (by omega) x h hh' hx.1 hv
  rw [pow_succ (L:ℝ) (j+1)] at he
  have eq (a : ℝ) : a*(T*h/L)/(L:ℝ)^(j+1) = a*T*h/((L:ℝ)^(j+1)*L) := by
    rw [← mul_div_assoc,div_div, mul_comm (L:ℝ) ((L:ℝ)^(j+1))]
    ring
  rw [eq,eq]
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_ladder.step (hf : e396_vdc_ladder L u v k f T c C)
    {m : ℕ} (hm : m ∈ Ico u v) :
    c*T/(L:ℝ) ≤ |f 0 (↑(m+1:ℕ)) - f 0 m| ∧
      |f 0 (↑(m+1:ℕ)) - f 0 m| ≤ C*T/L := by
  obtain ⟨hu,hv⟩ := mem_Ico.mp hm
  have hv' : (m:ℝ)+1 ≤ v := by exact_mod_cast (show m+1 ≤ v from hv)
  simpa only [zero_add,pow_one,mul_one,Nat.cast_succ] using
    hf.gap 0 (Nat.zero_le _) m 1 zero_lt_one (by exact_mod_cast hu) hv'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_ladder.step2 (hf : e396_vdc_ladder L u v (k+1) f T c C)
    (hL : 0 < L) {m : ℕ} (hm : m ∈ Ico u v) (hm' : m+1 < v) :
    |(f 0 (↑(m+2:ℕ)) - f 0 (↑(m+1:ℕ))) - (f 0 (↑(m+1:ℕ)) - f 0 (m:ℝ))| * L ≤ C*T/L := by
  have hm'' : m ∈ Ico u (v-1) := mem_Ico.mpr ⟨(mem_Ico.mp hm).1,by omega⟩
  have he := ((hf.diff (by decide : 0 < 1) (by omega)).step hm'').2
  simp only [Nat.cast_zero,zero_add, Nat.cast_succ, mul_one] at he ⊢
  rw [← mul_div_assoc] at he
  exact (le_div_iff₀ (by positivity : 0 < (L:ℝ))).mp he

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_log_ladder (t θ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => t * Real.log (x+θ)
  | j+1 => fun x => t * (-1:ℝ)^j * j.factorial / (x+θ)^(j+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_deriv (t θ : ℝ) (j : ℕ) (x : ℝ) (hx : 0 < x+θ) :
    HasDerivAt (e396_log_ladder t θ j) (e396_log_ladder t θ (j+1) x) x := by
  have hd : HasDerivAt (fun y : ℝ => y+θ) 1 x := (hasDerivAt_id' x).add_const θ
  cases j with
  | zero =>
    simpa [e396_log_ladder,div_eq_mul_inv] using (hd.log hx.ne').const_mul t
  | succ j =>
    have he := (hasDerivAt_const x (t * (-1:ℝ)^j * j.factorial)).div (hd.pow (j+1))
      (pow_ne_zero _ hx.ne')
    rw [e396_log_ladder,e396_log_ladder]
    convert he using 1
    rw [Nat.factorial_succ]
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_ladder_bound {L u v : ℕ} (hL : 0 < L) (hu : L ≤ u) (hv : v ≤ 2*L)
    (t θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (k : ℕ) :
    e396_vdc_ladder L u v k (e396_log_ladder t θ) |t| ((3:ℝ)^(k+1))⁻¹ (k.factorial:ℝ) := by
  intro j hj x hx
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hlo : (L:ℝ) ≤ x+θ := by
    have h := hx.1
    linarith [show (L:ℝ) ≤ u by exact_mod_cast hu]
  have hhi : x+θ ≤ 3*(L:ℝ) := by
    have h := hx.2
    linarith [show (v:ℝ) ≤ 2*L by exact_mod_cast hv]
  have hx' : 0 < x+θ := by linarith
  refine ⟨e396_log_deriv t θ j x hx',?_⟩
  rw [e396_log_ladder,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one, one_pow,
    mul_one,abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ j.factorial),abs_of_pos (pow_pos hx' _)]
  constructor
  · have hp : (x+θ)^(j+1) ≤ (3:ℝ)^(k+1) * (L:ℝ)^(j+1) := by
      apply (pow_le_pow_left₀ hx'.le hhi (j+1)).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((3:ℝ)^(k+1))⁻¹ * |t| * ((3:ℝ)^(k+1)*(L:ℝ)^(j+1)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = |t| * (L:ℝ)^(j+1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos j))
        (by positivity)
  · rw [mul_comm |t|]
    refine (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ (x+θ)^(j+1))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlo _))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) (abs_nonneg _)
end

         
section
open Finset

section

                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_vdc_shift (u v p : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  if p ≤ n ∧ n-p ∈ Ico u v then lowDigitChar (f (n-p)) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_translate (u v b T p : ℕ) (hb : b ≤ v) (hp : p ≤ T) (g : ℕ → ℂ) :
    (∑ n ∈ Ico u (v+T), if p ≤ n ∧ n-p ∈ Ico u b then g (n-p) else 0) =
      ∑ n ∈ Ico u b, g n := by
  rw [← sum_filter]
  refine sum_bij' (fun n _ => n-p) (fun n _ => n+p) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact (mem_filter.mp hn).2.2
  · intro n hn
    simp only [mem_filter,mem_Ico] at hn ⊢
    omega
  · intro n hn
    exact Nat.sub_add_cancel (mem_filter.mp hn).2.1
  · intro n _
    omega
  · intro n _
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_pair (u v T p q : ℕ) (hle : p ≤ q) (hq : q ≤ T) (f : ℕ → ℝ) :
    (∑ n ∈ Ico u (v+T), e396_vdc_shift u v p f n *
        (starRingEnd ℂ) (e396_vdc_shift u v q f n)) =
      ∑ m ∈ Ico u (v-(q-p)), lowDigitChar (f (m+(q-p)) - f m) := by
  rw [← e396_vdc_translate u v (v-(q-p)) T q (Nat.sub_le _ _) hq
    (fun m => lowDigitChar (f (m+(q-p)) - f m))]
  apply sum_congr rfl
  intro n _
  unfold e396_vdc_shift
  simp only [mem_Ico]
  split_ifs with hp' hq' hv'
  all_goals try omega
  all_goals try simp
  all_goals rw [lowDigitChar_conj,← lowDigitChar_add,← sub_eq_add_neg,
    show n-p = n-q + (q-p) by omega]

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_energy (S J : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ S, ‖∑ j ∈ J, F j n‖ ^ 2) =
      ∑ j ∈ J, ∑ k ∈ J, (∑ n ∈ S, F j n * (starRingEnd ℂ) (F k n)).re := by
  have he (z : ℂ) : ‖z‖^2 = (z * (starRingEnd ℂ) z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [he,map_sum,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

                                                                          
                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_sum_est (S : Finset ℕ) (H : ℕ) (F : ℕ → ℕ → ℂ) (z : ℂ)
    (hz : ∀ j ∈ range H, ∑ n ∈ S, F j n = z)
    (L B : ℝ)
    (hpair : ∀ j ∈ range H, ∀ k ∈ range H,
      (∑ n ∈ S, F j n * (starRingEnd ℂ) (F k n)).re ≤ (if k = j then L else 0) + B) :
    (H:ℝ)^2 * ‖z‖^2 ≤ (S.card:ℝ) * (H * (L + H * B)) := by
  have he : ∑ n ∈ S, ∑ j ∈ range H, F j n = (H:ℂ)*z := by
    rw [sum_comm,sum_congr rfl hz,sum_const,card_range,nsmul_eq_mul]
  calc
    _ = ‖∑ n ∈ S, ∑ j ∈ range H, F j n‖^2 := by
      rw [he,norm_mul,Complex.norm_natCast,mul_pow]
    _ ≤ (∑ n ∈ S, ‖∑ j ∈ range H, F j n‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (S.card:ℝ) * ∑ n ∈ S, ‖∑ j ∈ range H, F j n‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [e396_vdc_energy]
      refine (sum_le_sum (fun j hj => sum_le_sum (hpair j hj))).trans_eq ?_
      calc
        _ = ∑ _ ∈ range H, (L + H * B) := by
          apply sum_congr rfl
          intro j hj
          rw [sum_add_distrib,sum_ite_eq', ite_eq_left hj,sum_const,card_range,nsmul_eq_mul]
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

                                                                           
                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_lacunary (L H u v : ℕ) (hv : v ≤ u+L) (hH : H*H ≤ L) (hp : 0 < H)
    (f : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ h : ℕ, H ≤ h → h ≤ H*H →
      ‖∑ m ∈ Ico u (v-h), lowDigitChar (f (m+h) - f m)‖ ≤ B) :
    ‖∑ m ∈ Ico u v, lowDigitChar (f m)‖^2 ≤ 4 * (L:ℝ) * ((L:ℝ)/H + B) := by
  let S := Ico u (v+H*H)
  let F (j : ℕ) := e396_vdc_shift u v (j*H) f
  let R (j k : ℕ) := (∑ n ∈ S, F j n * (starRingEnd ℂ) (F k n)).re
  have hh (j : ℕ) (hj : j ∈ range H) : j*H ≤ H*H :=
    Nat.mul_le_mul_right _ (mem_range.mp hj).le
  have hsymm (j k : ℕ) : R j k = R k j := by
    unfold R
    rw [Complex.re_sum,Complex.re_sum]
    apply sum_congr rfl
    intro n _
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hupper (j k : ℕ) (hjk : j < k) (hk : k ∈ range H) : R j k ≤ B := by
    have hu : H ≤ k*H-j*H := by
      rw [← Nat.sub_mul]
      exact Nat.le_mul_of_pos_left H (by omega)
    have ht : k*H-j*H ≤ H*H := (Nat.sub_le _ _).trans (hh k hk)
    unfold R F S
    rw [e396_vdc_pair u v _ _ _ (Nat.mul_le_mul_right H hjk.le) (hh k hk)]
    exact (Complex.re_le_norm _).trans (hc _ hu ht)
  have hdiag (j : ℕ) (hj : j ∈ range H) : R j j ≤ L := by
    unfold R F S
    rw [e396_vdc_pair u v _ _ _ le_rfl (hh j hj)]
    have hl : (v-u:ℕ) ≤ L := by omega
    simpa [lowDigitChar,Nat.card_Ico] using
      (show ((v-u:ℕ):ℝ) ≤ L by exact_mod_cast hl)
  have he := e396_vdc_sum_est S H F (∑ m ∈ Ico u v, lowDigitChar (f m))
    (fun j hj => e396_vdc_translate u v v _ _ le_rfl (hh j hj) (fun n => lowDigitChar (f n)))
    L B (by
      intro j hj k hk
      change R j k ≤ _
      by_cases he : k = j
      · subst k
        simpa using (hdiag j hj).trans (le_add_of_nonneg_right hb)
      · rw [ite_eq_right he,zero_add]
        rcases lt_or_gt_of_ne he with hlt | hgt
        · rw [hsymm]
          exact hupper k j hlt hj
        · exact hupper j k hgt hk)
  have hs : (S.card:ℝ) ≤ 4 * (L:ℝ) := by
    unfold S
    rw [Nat.card_Ico]
    exact_mod_cast (show v+H*H-u ≤ 4*L by omega)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ)^2)
  refine he.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_)
  field_simp

end
end

               
section
open Finset Real

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_char_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    4 * |x| ≤ ‖lowDigitChar x - 1‖ := by
  have hp : |π * x| ≤ π / 2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hp
  rw [abs_mul,abs_of_pos pi_pos,←mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hs
  unfold lowDigitChar
  rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * x / 2 = π * x by ring,Real.norm_eq_abs,abs_mul,Nat.abs_ofNat]
  linarith only [hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_char_lipschitz (x y : ℝ) :
    ‖lowDigitChar x - lowDigitChar y‖ ≤ 8 * |x-y| := by
  have he : lowDigitChar x - lowDigitChar y =
      (lowDigitChar (x-y) - 1) * lowDigitChar y := by
    rw [sub_mul,one_mul,←lowDigitChar_add,sub_add_cancel]
  rw [he,norm_mul,lowDigitChar_norm,mul_one]
  unfold lowDigitChar
  rw [mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_char_reciprocal {x y a b : ℝ} {L : ℕ} (hL : 0 < L)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hx : a ≤ ‖lowDigitChar x - 1‖) (hy : a ≤ ‖lowDigitChar y - 1‖)
    (hxy : |y-x| * L ≤ b) :
    ‖(lowDigitChar x - 1)⁻¹ - (lowDigitChar y - 1)⁻¹‖ ≤ 8 * (b/a^2) / L := by
  have hx0 := norm_pos_iff.mp (ha.trans_le hx)
  have hy0 := norm_pos_iff.mp (ha.trans_le hy)
  rw [inv_sub_inv hx0 hy0,sub_sub_sub_cancel_right,norm_div,norm_mul]
  have ht := (le_div_iff₀ (by positivity : (0:ℝ) < L)).mpr hxy
  refine (div_le_div₀ (by positivity) ((e396_char_lipschitz _ _).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))) (by positivity)
    (mul_le_mul hx hy ha.le (norm_nonneg _))).trans_eq ?_
  ring

                                                                            
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_first_diff (L u v : ℕ) (hv : v ≤ u+L) (f : ℕ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hΔ : ∀ m ∈ Ico u v, a ≤ |f (m+1)-f m| ∧ |f (m+1)-f m| ≤ b)
    (hΔ₂ : ∀ m ∈ Ico u v, m+1 < v →
      |(f (m+2) - f (m+1)) - (f (m+1) - f m)| * L ≤ b) :
    ‖∑ m ∈ Ico u v, lowDigitChar (f m)‖ ≤ 10 * (1/a + b / a^2) := by
  by_cases huv : u < v
  swap
  · rw [Ico_eq_empty_of_le (le_of_not_gt huv),sum_empty,norm_zero]
    positivity
  have hL : 0 < L := by omega
  let e (m : ℕ) := lowDigitChar (f m)
  let d (m : ℕ) := f (m+1) - f m
  let w (m : ℕ) := (lowDigitChar (d (min m (v-1))) - 1)⁻¹
  have hd (m : ℕ) (hm : m ∈ Ico u v) : a ≤ ‖lowDigitChar (d m) - 1‖ := by
    have hh := hΔ m hm
    exact (by linarith only [hh.1,ha] : a ≤ 4 * |d m|).trans
      (e396_char_lower (hh.2.trans hb'))
  have hW (m : ℕ) (hm : u ≤ m) : ‖e m * w m‖ ≤ 1/a := by
    unfold e w
    rw [norm_mul,lowDigitChar_norm,one_mul,norm_inv,one_div]
    exact inv_anti₀ ha (hd _ (mem_Ico.mpr (by omega)))
  have hj (m : ℕ) (hm : m ∈ Ico u v) :
      ‖e (m+1) * (w m - w (m+1))‖ ≤ 8 * (b/a^2) / L := by
    have hm' := mem_Ico.mp hm
    unfold e w
    rw [norm_mul,lowDigitChar_norm,one_mul,min_eq_left (by omega : m ≤ v-1)]
    by_cases h : m+1 < v
    · rw [min_eq_left (by omega : m+1 ≤ v-1)]
      exact e396_char_reciprocal hL ha hb (hd m hm) (hd _ (mem_Ico.mpr (by omega))) (hΔ₂ m hm h)
    · rw [show min (m+1) (v-1) = m by omega,sub_self,norm_zero]
      positivity
  have he : (∑ m ∈ Ico u v, lowDigitChar (f m)) =
      e v*w v - e u*w u + ∑ m ∈ Ico u v, e (m+1) * (w m - w (m+1)) := by
    rw [← sum_Ico_sub (fun m => e m*w m) huv.le,← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have hm' := mem_Ico.mp hm
    have hne := norm_pos_iff.mp (ha.trans_le (hd m hm))
    have hjump : e (m+1) - e m = lowDigitChar (f m) * (lowDigitChar (d m) - 1) := by
      unfold e d
      rw [mul_sub,mul_one,← lowDigitChar_add,add_sub_cancel]
    rw [show e (m+1)*w (m+1) - e m*w m + e (m+1)*(w m - w (m+1)) =
      (e (m+1) - e m) * w m by ring,hjump,mul_assoc]
    unfold w
    rw [min_eq_left (by omega : m ≤ v-1),mul_inv_cancel₀ hne,mul_one]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hW v huv.le) (hW u le_rfl)))
    ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ hj)) |>.trans ?_)
  rw [nsmul_eq_mul,Nat.card_Ico]
  have hlen : ((v-u:ℕ):ℝ) ≤ L := by exact_mod_cast (show v-u ≤ L by omega)
  have hcost : ((v-u:ℕ):ℝ) * (8*(b/a^2)/L) ≤ 8*(b/a^2) :=
    (mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  linarith only [hcost,show 0 ≤ 1/a by positivity,show 0 ≤ b/a^2 by positivity]
end

              
section
open Filter Topology Finset

section

variable {L H u v k : ℕ} {f : ℕ → ℝ → ℝ} {T c C D δ : ℝ}

                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_ladder.low (hf : e396_vdc_ladder L u v (k+1) f T c C)
    (hL : 0 < L) (hv : v ≤ u+L) (hc : 0 < c) (hC : 0 < C) (hT : 0 < T)
    (hlo : C*T/(L:ℝ) ≤ 1/2) :
    ‖∑ m ∈ Ico u v, lowDigitChar (f 0 m)‖ ≤ 10 * (1/c + C/c^2) * (L/T) := by
  refine (e396_first_diff L u v hv (fun m => f 0 m) (a := c*T/L) (by positivity)
    (by positivity : 0 ≤ C*T/(L:ℝ)) hlo (fun _ hm => hf.step hm)
    (fun _ hm hm' => hf.step2 hL hm hm')).trans_eq ?_
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_sqrt (hL : 0 < L) (hD : 8 ≤ D)
    (hH : (L:ℝ)^δ ≤ H) (hδ : 0 ≤ δ) (k : ℕ) :
    4 * (L:ℝ) * ((L:ℝ)/H + D*(L:ℝ)^(1 - δ/2^k)) ≤
      (D*(L:ℝ)^(1 - δ/2^(k+1)))^2 := by
  have hp : (0:ℝ) < L := by positivity
  have hp' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd : δ/(2:ℝ)^k ≤ δ := div_le_self hδ (one_le_pow₀ (by norm_num))
  have hq : (L:ℝ)/H ≤ (L:ℝ)^(1 - δ/2^k) := by
    rw [Real.rpow_sub hp,Real.rpow_one]
    exact div_le_div_of_nonneg_left hp.le (by positivity)
      ((Real.rpow_le_rpow_of_exponent_le hp' hd).trans hH)
  have he : ((L:ℝ)^(1 - δ/2^(k+1)))^2 = (L:ℝ)*(L:ℝ)^(1 - δ/2^k) := by
    rw [← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat, pow_succ,
      show (1 - δ/(2^k*2))*2 = 1 + (1 - δ/2^k) by ring,Real.rpow_add hp,Real.rpow_one]
  rw [mul_pow,he]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hq _) (by positivity : (0:ℝ) ≤ 4*L)).trans ?_
  have hd' : 4*(1+D) ≤ D^2 := by nlinarith
  convert mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (L:ℝ)*(L:ℝ)^(1 - δ/2^k)) using 1
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_frequency_lo (hL : 0 < L) (hC : 0 < C)
    (ht : 1/2 < C*T/(L:ℝ)) (hH : 2*C*(L:ℝ)^δ ≤ H) {h : ℕ} (hh : H ≤ h) :
    (L:ℝ)^δ ≤ T*h/L := by
  have hLp : (0:ℝ) < L := by positivity
  have hT : 0 < T := pos_of_mul_pos_right
    (by linarith [(lt_div_iff₀ hLp).mp ht] : 0 < C*T) hC.le
  rw [le_div_iff₀ hLp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hH.trans (Nat.cast_le.mpr hh)) hT.le)
  calc
    _ ≤ (L:ℝ)^δ * (2*(C*T)) := mul_le_mul_of_nonneg_left
      (by linarith [(lt_div_iff₀ hLp).mp ht]) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_frequency_hi (hL : 0 < L)
    (ht : T ≤ (L:ℝ)^(((k+1:ℕ):ℝ)/2)) (hH : (H:ℝ)*H ≤ (L:ℝ)^((1:ℝ)/2))
    {h : ℕ} (hh : h ≤ H*H) : T*h/L ≤ (L:ℝ)^((k:ℝ)/2) := by
  have hp : (0:ℝ) < L := by positivity
  rw [div_le_iff₀ hp]
  refine (mul_le_mul ht (le_trans (by exact_mod_cast hh : (h:ℝ) ≤ (H:ℝ)*H) hH)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp,Nat.cast_succ, show ((k:ℝ)+1)/2+1/2 = k/2+1 by ring,
    Real.rpow_add hp,Real.rpow_one]

                                                                         
                                                                          
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_vdc_ladder.sum_bound (hL' : 1 < L)
    (hδ : 0 < δ) (hc : 0 < c) (hC : 0 < C) (hD : 8 ≤ D)
    (hD' : 10 * (1/c + C/c^2) ≤ D)
    (hH : (L:ℝ)^δ ≤ H) (hH' : 2*C*(L:ℝ)^δ ≤ H)
    (hH'' : (H:ℝ)*H ≤ (L:ℝ)^((1:ℝ)/2))
    (hv : v ≤ u+L) (hT : (L:ℝ)^δ ≤ T) (hT' : T ≤ (L:ℝ)^((k:ℝ)/2))
    (hf : e396_vdc_ladder L u v (k+1) f T c C) :
    ‖∑ m ∈ Ico u v, lowDigitChar (f 0 m)‖ ≤ D*(L:ℝ)^(1 - δ/2^k) := by
  have hL : 0 < L := by omega
  have hp : (0:ℝ) < L := by positivity
  have hp' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < D := by linarith
  have hHl : 0 < H := by exact_mod_cast (show (0:ℝ) < H from (by positivity : 0 < (L:ℝ)^δ).trans_le hH)
  have hHu : H*H ≤ L := by
    have hu := hH''.trans (Real.rpow_le_rpow_of_exponent_le hp' (by norm_num : (1:ℝ)/2 ≤ 1))
    rw [Real.rpow_one] at hu
    exact_mod_cast hu
  induction k generalizing f T v with
  | zero =>
    simp only [Nat.cast_zero,zero_div,Real.rpow_zero] at hT'
    exact False.elim ((Real.one_lt_rpow (by exact_mod_cast hL' : 1 < (L:ℝ)) hδ).not_ge (hT.trans hT'))
  | succ k ih =>
    have htp : 0 < T := lt_of_lt_of_le (by positivity) hT
    by_cases hsmall : C*T/(L:ℝ) ≤ 1/2
    · refine (hf.low hL hv hc hC htp hsmall).trans (mul_le_mul hD' ?_ (by positivity) hd.le)
      rw [Real.rpow_sub hp,Real.rpow_one]
      exact div_le_div_of_nonneg_left hp.le (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le hp' (div_le_self hδ.le
          (one_le_pow₀ (by norm_num)))).trans hT)
    · apply le_of_sq_le_sq _ (by positivity)
      refine le_trans (e396_vdc_lacunary L H u v hv hHu hHl (fun m => f 0 m)
        (B := D*(L:ℝ)^(1 - δ/2^k)) (by positivity) ?_) (e396_vdc_sqrt hL hD hH hδ.le k)
      intro h h₁ h₂
      by_cases h3 : h ≤ v
      · have hb := ih (f := fun j x => f j (x+h) - f j x)
          (T := T*h/L) (v := v-h) (by omega)
          (e396_vdc_frequency_lo hL hC (lt_of_not_ge hsmall) hH' h₁)
          (e396_vdc_frequency_hi hL hT' hH'' h₂) (hf.diff (hHl.trans_le h₁) h3)
        simpa only [Nat.cast_add] using hb
      · rw [Ico_eq_empty_of_le (by omega : v-h ≤ u),sum_empty,norm_zero]
        positivity

end
end

            
section
open Filter Topology Finset

                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_logsum_cost (k : ℕ) : ℝ :=
  8 + 10 * ((3:ℝ)^(k+2) + (k+1).factorial * ((3:ℝ)^(k+2))^2)

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logsum_finite (δ : ℝ) (hδ : 0 < δ) (k L : ℕ) (hL : 1 < L)
    (hlarge : 2*((k+1).factorial : ℝ) + 2 ≤ (L:ℝ)^((1:ℝ)/4 - δ))
    (t θ : ℝ) (ht : (L:ℝ)^δ ≤ |t|) (ht' : |t| ≤ (L:ℝ)^((k:ℝ)/2))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (u v : ℕ) (hu : L ≤ u) (hv : v ≤ 2*L) :
    ‖∑ m ∈ Ico u v, lowDigitChar (t * Real.log (m+θ))‖ ≤
      e396_logsum_cost k * (L:ℝ)^(1 - δ/2^k) := by
  let C := ((k+1).factorial : ℝ)
  let c := ((3:ℝ)^(k+2))⁻¹
  let H := ⌊(L:ℝ)^((1:ℝ)/4)⌋₊
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  have hD : 10 * (1/c + C/c^2) ≤ e396_logsum_cost k := by
    simp only [e396_logsum_cost,c,C,inv_pow,div_inv_eq_mul,one_mul]
    exact le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8)
  have hD' : 8 ≤ e396_logsum_cost k := by unfold e396_logsum_cost; exact le_add_of_nonneg_right (by positivity)
  have hh : (2*C+2)*(L:ℝ)^δ ≤ (L:ℝ)^((1:ℝ)/4) := by
    rw [Real.rpow_sub hp] at hlarge
    exact (le_div_iff₀ (by positivity : 0 < (L:ℝ)^δ)).mp hlarge
  have hx : (L:ℝ)^((1:ℝ)/4) < (H:ℝ) + 1 := Nat.lt_floor_add_one _
  have hx' := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ L by omega) : 1 ≤ (L:ℝ)) hδ.le
  have hH : (L:ℝ)^δ ≤ H := by linarith only [hh,hx,hx', show 0 ≤ C*(L:ℝ)^δ by positivity]
  have hH' : 2*C*(L:ℝ)^δ ≤ H := by linarith
  have hH'' : (H:ℝ)*H ≤ (L:ℝ)^((1:ℝ)/2) := by
    have hu : (H:ℝ) ≤ (L:ℝ)^((1:ℝ)/4) := Nat.floor_le (by positivity)
    refine (mul_self_le_mul_self (by positivity) hu).trans_eq ?_
    rw [← Real.rpow_add hp]
    norm_num
  have hf := e396_log_ladder_bound (by omega : 0 < L) hu hv t θ hθ hθ' (k+1)
  exact e396_vdc_ladder.sum_bound (u:=u) (v:=v) (k:=k) (f:=e396_log_ladder t θ) hL hδ hc hC hD' hD hH hH' hH'' (by omega) ht ht' hf

                                                                        
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logsum_saving (δ A : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop, ∀ t θ : ℝ,
      (L:ℝ)^δ ≤ |t| → |t| ≤ (L:ℝ)^A → 0 ≤ θ → θ ≤ 1 →
      ∀ u v : ℕ, L ≤ u → v ≤ 2*L →
        ‖∑ m ∈ Ico u v, lowDigitChar (t * Real.log (m+θ))‖ ≤ (L:ℝ)^(1-ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*A)
  let η := min δ (1/8:ℝ)
  let ε := η / 2^(k+1)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hη' : 0 < (1:ℝ)/4 - η := by linarith [show η ≤ 1/8 from min_le_right _ _]
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  have htend (a : ℝ) (ha : 0 < a) : Tendsto (fun L : ℕ => (L:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,
    (htend _ hη').eventually (eventually_ge_atTop (2*((k+1).factorial : ℝ) + 2)),
    (htend _ hε).eventually (eventually_ge_atTop (e396_logsum_cost k))]
    with L hL hh hD t θ ht ht' hθ hθ' u v hu hv
  have hp : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hp' : (0:ℝ) < L := zero_lt_one.trans_le hp
  have ht₁ := (Real.rpow_le_rpow_of_exponent_le hp (show η ≤ δ from min_le_left _ _)).trans ht
  have ht₂ := ht'.trans (Real.rpow_le_rpow_of_exponent_le hp
    (by linarith : A ≤ (k:ℝ)/2))
  refine (e396_logsum_finite η hη k L hL hh t θ ht₁ ht₂ hθ hθ' u v hu hv).trans ?_
  refine (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (L:ℝ)^(1 - η/2^k))).trans_eq ?_
  rw [← Real.rpow_add hp']
  congr 1
  unfold ε
  rw [pow_succ]
  ring
end

                 
section
open Filter Topology Finset

                                                                       
                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_abel_subinterval (g : ℕ → ℂ) (w : ℕ → ℝ) (u v : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k ≤ v, ‖∑ m ∈ Ico u k, g m‖ ≤ C)
    (hw : ∀ n ≥ u, 0 ≤ w n) (hw' : ∀ m n, u ≤ m → m ≤ n → w n ≤ w m) :
    ‖∑ m ∈ Ico u v, (w m:ℂ) * g m‖ ≤ w u * C := by
  by_cases huv : u ≤ v
  swap
  · rw [Ico_eq_empty_of_le (le_of_not_ge huv),sum_empty,norm_zero]
    exact mul_nonneg (hw u le_rfl) hC
  let f (n : ℕ) := if n ∈ range (v-u) then g (u+n) else 0
  have hf (k : ℕ) : ‖∑ n ∈ range k, f n‖ ≤ C := by
    have hu := hg (u + min k (v-u)) (by omega)
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hu
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,range_inter_range]
    exact hu
  have hh := lowDigitAbel f (fun n => w (u+n)) hf
    (fun n => hw _ (Nat.le_add_right _ _))
    (fun m n h => hw' _ _ (by omega) (by omega)) (v-u)
  rw [Nat.add_zero] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [sum_Ico_eq_sum_range]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  simp only [f,ite_eq_left hn]

                                                                  
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logsum_weighted (δ A : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop, ∀ t θ : ℝ,
      (L:ℝ)^δ ≤ |t| → |t| ≤ (L:ℝ)^A → 0 ≤ θ → θ ≤ 1 →
      ∀ u v : ℕ, L ≤ u → v ≤ 2*L →
        ‖∑ m ∈ Ico u v, (((m:ℝ)+θ:ℝ):ℂ)⁻¹ * lowDigitChar (t * Real.log (m+θ))‖ ≤
          (L:ℝ)^(-ε) := by
  obtain ⟨ε,hε,he⟩ := e396_logsum_saving δ A hδ
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with L hh hL t θ ht ht' hθ hθ' u v hu hv
  let g (m : ℕ) := lowDigitChar (t * Real.log (m+θ))
  let w (m : ℕ) := ((m:ℝ)+θ)⁻¹
  have hp : (0:ℝ) < L := by positivity
  have hm (n : ℕ) (hn : u ≤ n) : (L:ℝ) ≤ n+θ :=
    le_add_of_le_of_nonneg (by exact_mod_cast hu.trans hn) hθ
  have hw (m n : ℕ) (hm' : u ≤ m) (hmn : m ≤ n) : w n ≤ w m :=
    inv_anti₀ (hp.trans_le (hm m hm')) (add_le_add_left (Nat.cast_le.mpr hmn) θ)
  have he' := e396_abel_subinterval g w u v (C := (L:ℝ)^(1-ε)) (by positivity)
    (fun k hk => hh t θ ht ht' hθ hθ' u k hu (hk.trans hv)) (fun _ _ => by unfold w; positivity) hw
  have hb : w u ≤ (L:ℝ)⁻¹ := inv_anti₀ hp (hm u le_rfl)
  have hu' := he'.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [Real.rpow_sub hp,Real.rpow_one,←mul_div_assoc,inv_mul_cancel₀ hp.ne',one_div,
    ← Real.rpow_neg hp.le] at hu'
  simpa only [w,g,Complex.ofReal_inv] using hu'
end

               
section
open Filter Topology Finset

                                                                       
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_geometric_dyadic (g : ℕ → ℂ) {ε : ℝ} (hε : 0 < ε) (u v : ℕ)
    (hu : 0 < u) (hh : ∀ L : ℕ, u ≤ L → L < v → ∀ w : ℕ, w ≤ 2*L →
      ‖∑ m ∈ Ico L w, g m‖ ≤ (L:ℝ)^(-ε)) :
    ‖∑ m ∈ Ico u v, g m‖ ≤ (1-(2:ℝ)^(-ε))⁻¹ * (u:ℝ)^(-ε) := by
  let r := (2:ℝ)^(-ε)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr' : 0 < 1-r := sub_pos.mpr hr
  have hc : 1 ≤ (1-r)⁻¹ := one_le_inv₀ hr' |>.mpr (by
    linarith only [show 0 ≤ r by unfold r; positivity])
  change _ ≤ (1-r)⁻¹ * (u:ℝ)^(-ε)
  induction H : v-u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases hlt : u < v
    swap
    · rw [Ico_eq_empty_of_le (le_of_not_gt hlt),sum_empty,norm_zero]
      exact mul_nonneg (by positivity) (by positivity)
    by_cases hv : v ≤ 2*u
    · exact (hh u le_rfl hlt v hv).trans (le_mul_of_one_le_left (by positivity) hc)
    have ht := ih (v-2*u) (by omega) (2*u) (by omega)
      (fun L hL => hh L (by omega)) rfl
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (by positivity : 0 ≤ (u:ℝ))] at ht
    rw [← sum_Ico_consecutive g (by omega : u ≤ 2*u) (by omega : 2*u ≤ v)]
    refine (norm_add_le _ _).trans ((add_le_add (hh u le_rfl hlt _ le_rfl) ht).trans_eq ?_)
    change (u:ℝ)^(-ε) + (1-r)⁻¹ * (r * (u:ℝ)^(-ε)) = _
    field_simp
    ring

                                                                  
                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logsum_window (δ κ A : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ t θ : ℝ,
      (X:ℝ)^δ ≤ |t| → |t| ≤ (X:ℝ)^A → 0 ≤ θ → θ ≤ 1 →
      ∀ u v : ℕ, (X:ℝ)^κ ≤ u → v ≤ X^2 →
        ‖∑ m ∈ Ico u v, (((m:ℝ)+θ:ℝ):ℂ)⁻¹ * lowDigitChar (t * Real.log (m+θ))‖ ≤
          (X:ℝ)^(-ε) := by
  obtain ⟨η,hη,he⟩ := e396_logsum_weighted (δ/2) (|A|/κ) (by positivity)
  obtain ⟨L₀,h₀⟩ := eventually_atTop.1 he
  let ε := κ*η/2
  have hε : 0 < ε := by unfold ε; positivity
  have htend (a : ℝ) (ha : 0 < a) : Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (htend _ hκ).eventually (eventually_ge_atTop (L₀:ℝ)),
    (htend _ hε).eventually (eventually_ge_atTop (1-(2:ℝ)^(-η))⁻¹)]
    with X hX hL hD t θ ht ht' hθ hθ' u v hu hv
  have hxp : 0 < (X:ℝ) := by positivity
  have hxp' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hup : 0 < u := by exact_mod_cast (show (0:ℝ) < u from
    (by positivity : 0 < (X:ℝ)^κ).trans_le hu)
  refine (e396_geometric_dyadic _ hη u v hup ?_).trans ?_
  · intro L huL hLv w hw
    have hl : (X:ℝ)^κ ≤ L := hu.trans (Nat.cast_le.mpr huL)
    have hl' : L₀ ≤ L := by exact_mod_cast hL.trans hl
    have hb : (L:ℝ)^(δ/2) ≤ (X:ℝ)^δ := by
      have hh : (L:ℝ) ≤ (X:ℝ)^(2:ℝ) := by
        rw [Real.rpow_two]
        exact_mod_cast hLv.le.trans hv
      refine (Real.rpow_le_rpow (by positivity) hh (by positivity : (0:ℝ) ≤ δ/2)).trans_eq ?_
      rw [← Real.rpow_mul hxp.le, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hb' : (X:ℝ)^A ≤ (L:ℝ)^(|A|/κ) := by
      refine (Real.rpow_le_rpow_of_exponent_le hxp' (le_abs_self A)).trans ?_
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ |A|/κ))
      rw [← Real.rpow_mul hxp.le,mul_div_cancel₀ _ hκ.ne']
    exact h₀ L hl' t θ (hb.trans ht) (ht'.trans hb') hθ hθ' L w le_rfl hw
  · have hm := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (X:ℝ)^κ) hu
      (neg_nonpos.mpr hη.le)
    refine (mul_le_mul hD hm (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul hxp.le,← Real.rpow_add hxp]
    congr 1
    unfold ε
    ring
end

                    
section
open Filter Topology Finset

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logsum_progression (δ κ A : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      (X:ℝ)^δ ≤ |t| → |t| ≤ (X:ℝ)^A →
      ∀ D r : ℕ, 0 < D → r < D → ∀ u v : ℕ, (X:ℝ)^κ ≤ u → v ≤ X^2 →
        ‖∑ m ∈ Ico u v, ((D*m+r:ℕ):ℂ)⁻¹ *
          lowDigitChar (t * Real.log (D*m+r:ℕ))‖ ≤
          (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  obtain ⟨ε,hε,he⟩ := e396_logsum_window δ κ A hδ hκ
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with X hh hX t ht ht' D r hD hr u v hu hv
  let θ := (r:ℝ)/D
  have hd : (0:ℝ) < D := by positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : θ ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast hr.le)
  have he' := hh t θ ht ht' hθ hθ' u v hu hv
  let c := (D:ℂ)⁻¹ * lowDigitChar (t * Real.log D)
  have hc : ‖c‖ = (D:ℝ)⁻¹ := by simp [c,lowDigitChar_norm]
  calc
    _ = ‖c * ∑ m ∈ Ico u v, (((m:ℝ)+θ:ℝ):ℂ)⁻¹ * lowDigitChar (t * Real.log (m+θ))‖ := by
      rw [mul_sum]
      congr 1
      refine sum_congr rfl ?_
      intro m hm
      have hp : (0:ℝ) < m := lt_of_lt_of_le (by positivity : 0 < (X:ℝ)^κ)
        (hu.trans (Nat.cast_le.mpr (mem_Ico.mp hm).1))
      have heq : ((D*m+r:ℕ):ℝ) = (D:ℝ)*(m+θ) := by
        rw [Nat.cast_add,Nat.cast_mul,mul_add,mul_div_cancel₀ _ hd.ne']
      have heq' : ((D*m+r:ℕ):ℂ) = (D:ℂ)*((m:ℝ)+θ:ℝ) := by
        rw [← Complex.ofReal_natCast,heq,Complex.ofReal_mul,Complex.ofReal_natCast]
      rw [heq',heq,mul_inv,Real.log_mul hd.ne' (by positivity : (m:ℝ)+θ ≠ 0),
        mul_add,lowDigitChar_add]
      unfold c
      ring
    _ ≤ _ := by
      rw [norm_mul,hc]
      exact mul_le_mul_of_nonneg_left he' (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_progression_start (D r X m : ℕ) (hD : 0 < D) :
    (X+D-1-r)/D ≤ m ↔ X ≤ D*m+r := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hD, Nat.succ_mul, Nat.mul_comm m D]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_progression_sum (X Y D r : ℕ) (hD : 0 < D) (hr : r < D) (g : ℕ → ℂ) :
    (∑ n ∈ Ico X Y, if n ≡ r [MOD D] then g n else 0) =
      ∑ m ∈ Ico ((X+D-1-r)/D) ((Y+D-1-r)/D), g (D*m+r) := by
  have he (m : ℕ) :
      m ∈ Ico ((X+D-1-r)/D) ((Y+D-1-r)/D) ↔ D*m+r ∈ Ico X Y := by
    rw [mem_Ico,mem_Ico,e396_progression_start _ _ _ _ hD,← not_le,
      e396_progression_start _ _ _ _ hD, not_le]
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => D*m+r) ?_ ?_ ?_ ?_
  · intro m hm
    refine mem_filter.mpr ⟨(he m).mp hm,?_⟩
    rw [Nat.ModEq,Nat.mul_add_mod]
  · intro m _ n _ hh
    exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_right_cancel hh)
  · intro n hn
    obtain ⟨hh,he'⟩ := mem_filter.mp hn
    rw [Nat.ModEq,Nat.mod_eq_of_lt hr] at he'
    have hq : D*(n/D)+r = n := by rw [← he', Nat.div_add_mod]
    exact ⟨n/D,(he _).mpr (hq.symm ▸ hh),hq⟩
  · exact fun _ _ => rfl

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logsum_residue (δ κ A : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      (X:ℝ)^δ ≤ |t| → |t| ≤ (X:ℝ)^A →
      ∀ D r Y : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^(1-κ) → Y ≤ X^2 →
        ‖lowDigitRaw X Y (fun n => if n ≡ r [MOD D] then
            lowDigitChar (t * Real.log n) else 0)‖ ≤ (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  obtain ⟨ε,hε,he⟩ := e396_logsum_progression δ (κ/2) A hδ (by positivity)
  have htend : Tendsto (fun X : ℕ => (X:ℝ)^(κ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < κ/2)).comp tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,htend.eventually (eventually_ge_atTop 2)]
    with X hh hX hp t ht ht' D r Y hD hr hmod hY
  let u := (X+D-1-r)/D
  let v := (Y+D-1-r)/D
  have hx : (0:ℝ) < X := by positivity
  have hd : (0:ℝ) < D := by positivity
  have hu : (X:ℝ)^(κ/2) ≤ u := by
    have hu' : X ≤ D*u+r := (e396_progression_start _ _ _ _ hD).mp le_rfl
    have ha : (D:ℝ)*(X:ℝ)^κ ≤ X := by
      rwa [Real.rpow_sub hx,Real.rpow_one,le_div_iff₀ (by positivity)] at hmod
    have hb : (X:ℝ)^(κ/2) + 1 ≤ (X:ℝ)^κ := by
      have ht₀ : (X:ℝ)^(κ/2) * (X:ℝ)^(κ/2) = (X:ℝ)^κ := by
        rw [← Real.rpow_add hx,add_halves]
      nlinarith only [hp,ht₀]
    have hc : (D:ℝ)*((X:ℝ)^(κ/2)+1) ≤ D*(u:ℝ)+r :=
      (mul_le_mul_of_nonneg_left hb hd.le).trans (ha.trans (by exact_mod_cast hu'))
    apply le_of_mul_le_mul_left _ hd
    linarith only [hc,show (r:ℝ) < D by exact_mod_cast hr]
  have hv : v ≤ X^2 := by
    apply le_trans _ hY
    exact (e396_progression_start _ _ _ _ hD).mpr
      ((Nat.le_mul_of_pos_left _ hD).trans (Nat.le_add_right _ _))
  simp only [lowDigitRaw,mul_ite,mul_zero]
  rw [e396_progression_sum X Y D r hD hr]
  exact hh t ht ht' D r hD hr u v hu hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_residue (δ κ A : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      (X:ℝ)^δ ≤ |t| → |t| ≤ (X:ℝ)^A →
      ∀ D r Y : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^(1-κ) → Y ≤ X^2 →
        1 ≤ lowDigitHarm X Y →
        ‖lowDigitAvg X Y (fun n => if n ≡ r [MOD D] then
            lowDigitChar (t * Real.log n) else 0)‖ ≤ (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  obtain ⟨ε,hε,he⟩ := e396_logsum_residue δ κ A hδ hκ
  refine ⟨ε,hε,?_⟩
  filter_upwards [he] with X hh t ht ht' D r Y hD hr hmod hY hmass
  rw [lowDigitAvg_eq,norm_div,Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _)]
  exact (div_le_self (norm_nonneg _) hmass).trans (hh t ht ht' D r Y hD hr hmod hY)
end

               
section
open Filter Topology Finset

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_low_absorb {X D : ℕ} {δ ε t : ℝ} (hX : 0 < X) (hD : 0 < D)
    (hδ : 0 < δ) (hd : (D:ℝ) ≤ (X:ℝ)^(1-2*δ)) (ht : |t| ≤ (X:ℝ)^δ)
    (hlarge : 36 ≤ (X:ℝ)^(δ-ε)) :
    4 * (1 + 8*|t|) / X ≤ (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  have hx : (0:ℝ) < X := by positivity
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hd' : (0:ℝ) < D := by positivity
  have hc : 4 * (1 + 8*|t|) ≤ 36 * (X:ℝ)^δ := by
    linarith only [ht,Real.one_le_rpow hx' hδ.le]
  rw [← div_eq_inv_mul,div_le_div_iff₀ hx hd']
  refine (mul_le_mul (hc.trans (mul_le_mul_of_nonneg_right hlarge (by positivity)))
    hd hd'.le (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hx,← Real.rpow_add hx,
    show δ-ε+δ+(1-2*δ) = -ε+1 by ring,
    Real.rpow_add hx,Real.rpow_one]

                                                                   
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_high_absorb {X D : ℕ} {ε η : ℝ} (hX : 0 < X)
    (hlarge : 2 ≤ (X:ℝ)^(η-ε)) :
    (D:ℝ)⁻¹ * (X:ℝ)^(-η) + (D:ℝ)⁻¹ * (X:ℝ)^(-η) ≤
      (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  have hx : (0:ℝ) < X := by positivity
  rw [← mul_add,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (X:ℝ)^(-η))).trans_eq ?_
  rw [← Real.rpow_add hx, show η-ε + -η = -ε by ring]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_high (δ κ A : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      (X:ℝ)^δ ≤ |t| → |t| ≤ (X:ℝ)^A →
      ∀ D r Y : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^(1-κ) → Y ≤ X^2 →
        1 ≤ lowDigitHarm X Y →
        ‖lowDigitAvg X Y (fun n => if n ≡ r [MOD D] then lowDigitChar (t*Real.log n) else 0)
          - (D:ℂ)⁻¹ * lowDigitAvg X Y (fun n => lowDigitChar (t*Real.log n))‖ ≤
            (D:ℝ)⁻¹ * (X:ℝ)^(-η) + (D:ℝ)⁻¹ * (X:ℝ)^(-η) := by
  obtain ⟨η,hη,he⟩ := e396_logavg_residue δ κ A hδ hκ
  refine ⟨η,hη,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with X hh hX t ht ht' D r Y hD hr hmod hY hmass
  have h1 : (1:ℝ) ≤ (X:ℝ)^(1-κ) :=
    Real.one_le_rpow (by exact_mod_cast hX) (sub_nonneg.mpr hκ')
  have hf := hh t ht ht' 1 0 Y (by decide) (by decide) (by simpa using h1) hY hmass
  simp only [Nat.ModEq, Nat.mod_one, ite_true, Nat.cast_one, inv_one,one_mul] at hf
  refine (norm_sub_le _ _).trans (add_le_add (hh t ht ht' D r Y hD hr hmod hY hmass) ?_)
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hf (by positivity)
end

                  
section
                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_increment (n : ℕ) (hn : 0 < n) :
    |Real.log (n+1:ℕ) - Real.log n| ≤ (n:ℝ)⁻¹ := by
  have hp : (0:ℝ) < n := by positivity
  have hq : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast n.le_succ
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp hq)),
    ← Real.log_div (by positivity) hp.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

                                                                   
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logweight_diff (t : ℝ) (n : ℕ) (hn : 0 < n) :
    ‖((n+1:ℕ):ℂ)⁻¹ * lowDigitChar (t*Real.log (n+1:ℕ)) -
      (n:ℂ)⁻¹ * lowDigitChar (t*Real.log n)‖ ≤
      (1+8*|t|) * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) := by
  have hw : (n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹ = ((n+1:ℕ):ℝ)⁻¹ * (n:ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  have hw' : ‖((n+1:ℕ):ℂ)⁻¹ - (n:ℂ)⁻¹‖ = ((n+1:ℕ):ℝ)⁻¹ * (n:ℝ)⁻¹ := by
    rw [norm_sub_rev,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs,hw,abs_of_nonneg (by positivity)]
  have he : ‖lowDigitChar (t*Real.log (n+1:ℕ)) - lowDigitChar (t*Real.log n)‖ ≤
      8 * (|t| * (n:ℝ)⁻¹) := by
    apply (e396_char_lipschitz _ _).trans
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (e396_log_increment n hn) (abs_nonneg _)) (by norm_num)
  rw [hw]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (((n+1:ℕ):ℂ)⁻¹ * lowDigitChar (t*Real.log n)) _).trans ?_
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,hw',lowDigitChar_norm,norm_inv,
      Complex.norm_natCast]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl).trans_eq ?_
  ring
end

                 
section
open Finset

                                                                     
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_residue_prefix (n D r : ℕ) (hD : 0 < D) (hr : r < D) :
    ‖∑ m ∈ range n, ((if m ≡ r [MOD D] then (1:ℂ) else 0) - (D:ℂ)⁻¹)‖ ≤ 1 := by
  let k := (n+D-1-r)/D
  have he := e396_progression_sum 0 n D r hD hr (fun _ => 1)
  have hz : (0+D-1-r)/D = 0 := Nat.div_eq_of_lt (by omega)
  rw [hz,Nat.Ico_zero_eq_range,Nat.Ico_zero_eq_range,sum_const,card_range,nsmul_eq_mul,mul_one] at he
  rw [sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul]
  change ‖(k:ℂ) - n*(D:ℂ)⁻¹‖ ≤ 1
  have hc : (k:ℂ) - n*(D:ℂ)⁻¹ = (((k:ℝ) - n / D : ℝ):ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hd : (0:ℝ) < D := by positivity
  have hk : n ≤ D*k+r := (e396_progression_start _ _ _ _ hD).mp le_rfl
  have hk' : k*D ≤ n+D := (Nat.div_mul_le_self (n+D-1-r) D).trans (by omega)
  have hl : (n:ℝ) / D ≤ k + 1 := by
    rw [div_le_iff₀ hd]
    exact_mod_cast (show n ≤ (k+1)*D by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k D]; omega)
  have hu : (k:ℝ)-1 ≤ n / D := by
    rw [le_div_iff₀ hd,sub_mul,one_mul,sub_le_iff_le_add]
    exact_mod_cast hk'
  constructor <;> linarith

                                                                    
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_residue_abel {X Y D r : ℕ} (hX : 0 < X) (hY : X ≤ Y)
    (hD : 0 < D) (hr : r < D) (f : ℕ → ℂ) {C : ℝ} (hC : 1 ≤ C)
    (hf : ‖f Y‖ ≤ (Y:ℝ)⁻¹)
    (hΔ : ∀ n ∈ Ico X Y, ‖f (n+1) - f n‖ ≤
      C * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹)) :
    ‖(∑ n ∈ Ico X Y, if n ≡ r [MOD D] then f n else 0) -
      (D:ℂ)⁻¹ * (∑ n ∈ Ico X Y, f n)‖ ≤ 4*C / X := by
  let a := fun n => (if n ≡ r [MOD D] then (1:ℂ) else 0) - (D:ℂ)⁻¹
  let A := fun n => ∑ m ∈ range n, a m
  let B := fun n => A n - A X
  have hb (n : ℕ) : ‖B n‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (e396_residue_prefix n D r hD hr)
      (e396_residue_prefix X D r hD hr)).trans_eq (by norm_num))
  have hstep (n : ℕ) : B (n+1) = B n + a n := by
    unfold B A
    rw [sum_range_succ]
    ring
  have he : (∑ n ∈ Ico X Y, if n ≡ r [MOD D] then f n else 0) -
      (D:ℂ)⁻¹ * (∑ n ∈ Ico X Y, f n) =
      B Y * f Y + ∑ n ∈ Ico X Y, B (n+1) * (f n - f (n+1)) := by
    have hz : B X = 0 := sub_self _
    rw [← sub_zero (B Y * f Y), ← zero_mul (f X), ← hz,
      ← sum_Ico_sub (fun n => B n * f n) hY, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    rw [hstep]
    unfold a
    split <;> ring
  have hsum : ∑ n ∈ Ico X Y, ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) = (X:ℝ)⁻¹ - (Y:ℝ)⁻¹ := by
    rw [← neg_sub, ← sum_Ico_sub (fun n => (n:ℝ)⁻¹) hY, ← sum_neg_distrib]
    simp only [neg_sub]
  have hu : ‖∑ n ∈ Ico X Y, B (n+1) * (f n - f (n+1))‖ ≤
      2 * C * ((X:ℝ)⁻¹ - (Y:ℝ)⁻¹) := by
    rw [← hsum,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul,norm_sub_rev (f n) (f (n+1)),mul_assoc]
    exact mul_le_mul (hb _) (hΔ n hn) (norm_nonneg _) (by norm_num)
  rw [he]
  have hy : ‖B Y * f Y‖ ≤ 2 * (Y:ℝ)⁻¹ := by
    rw [norm_mul]
    exact mul_le_mul (hb Y) hf (norm_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans ((add_le_add hy hu).trans ?_)
  rw [div_eq_mul_inv]
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (inv_nonneg.mpr (Nat.cast_nonneg Y : (0:ℝ) ≤ Y)),
    mul_nonneg (zero_le_one.trans hC) (inv_nonneg.mpr hx.le)]
end

                
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_crt {D d r : ℕ} (hD : 0 < D) (hd : 0 < d) (hcop : D.Coprime d) :
    ∃ s : ℕ, s < D*d ∧ ∀ n : ℕ, (n ≡ s [MOD D*d] ↔ n ≡ r [MOD D] ∧ d ∣ n) := by
  let s := Nat.chineseRemainder hcop r 0
  refine ⟨s.val, Nat.chineseRemainder_lt_mul hcop r 0 hD.ne' hd.ne', ?_⟩
  intro n
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => ⟨h.1.trans s.property.1,h.2.trans s.property.2⟩,
         fun h => ⟨h.1.trans s.property.1.symm,h.2.trans s.property.2.symm⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_low {X Y D r : ℕ} (hX : 0 < X) (hD : 0 < D) (hr : r<D)
    (hmass : 1 ≤ lowDigitHarm X Y) (t : ℝ) :
    ‖lowDigitAvg X Y (fun n => if n ≡ r [MOD D] then lowDigitChar (t*Real.log n) else 0)
     - (D:ℂ)⁻¹ * lowDigitAvg X Y (fun n => lowDigitChar (t*Real.log n))‖ ≤ 4 * (1+8*|t|) / X := by
  have hY : X ≤ Y := by
    by_contra! h
    norm_num [lowDigitHarm, Ico_eq_empty_of_le h.le] at hmass
  let f (n : ℕ) := (n:ℂ)⁻¹ * lowDigitChar (t * Real.log n)
  have he := e396_residue_abel hX hY hD hr f (C:=1+8*|t|) (by linarith [abs_nonneg t])
    (by simp [f,lowDigitChar_norm]) (fun n hn => e396_logweight_diff t n (hX.trans_le (mem_Ico.mp hn).1))
  rw [lowDigitAvg_eq,lowDigitAvg_eq,← mul_div_assoc,←sub_div,norm_div,
    Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _)]
  apply (div_le_self (norm_nonneg _) hmass).trans
  simp only [lowDigitRaw,mul_ite,mul_zero]
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_uniform (κ A : ℝ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (X:ℝ)^A →
      ∀ D r Y : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^(1-κ) → Y ≤ X^2 → 1 ≤ lowDigitHarm X Y →
      ‖lowDigitAvg X Y (fun n => if n ≡ r [MOD D] then lowDigitChar (t*Real.log n) else 0)
       - (D:ℂ)⁻¹ * lowDigitAvg X Y (fun n => lowDigitChar (t*Real.log n))‖ ≤
         (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  let α := min κ 1
  let δ := α/2
  have hα : 0 < α := lt_min hκ zero_lt_one
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,he⟩ := e396_logavg_high δ α A hδ hα (min_le_right _ _)
  let ε := min δ η / 2
  have hε : 0 < ε := by unfold ε; positivity
  have hh : 0 < δ-ε := by unfold ε; linarith [min_le_left δ η]
  have hh' : 0 < η-ε := by unfold ε; linarith [min_le_right δ η]
  have htend (a : ℝ) (ha : 0 < a) : Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,
    (htend _ hh).eventually (eventually_ge_atTop 36),
    (htend _ hh').eventually (eventually_ge_atTop 2)]
    with X hx hX hl hh t ht D r Y hD hr hmod hY hmass
  have hm := hmod.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : 1 ≤ (X:ℝ))
    (sub_le_sub_left (show α ≤ κ from min_le_left _ _) 1))
  by_cases hs : (X:ℝ)^δ ≤ |t|
  · exact (hx t hs ht D r Y hD hr hm hY hmass).trans (e396_logavg_high_absorb hX hh)
  · have hm' : (D:ℝ) ≤ (X:ℝ)^(1 - 2*δ) := by rw [show 2*δ = α by unfold δ;ring]; exact hm
    exact (e396_logavg_low hX hD hr hmass t).trans
      (e396_logavg_low_absorb hX hD hδ hm' (le_of_not_ge hs) hl)
end

                
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_twist (u : ℕ) (κ A : ℝ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, (X:ℝ)^κ ≤ R → R ≤ X →
      ∀ t : ℝ, |t| ≤ (X:ℝ)^A → ∀ D r : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^ε →
        ‖lowDigitAvg X (e396_B X) (fun n => if n ≡ r [MOD D] then
          ((e396_roughApprox u X (X/R) n - e396_roughAlpha u X (X/R) : ℝ):ℂ) *
          lowDigitChar (t*Real.log n) else 0)‖ ≤ (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  obtain ⟨η,hη,hh⟩ := e396_logavg_uniform (κ/2) A (by positivity)
  let ε := min (η/2) (min (1 / ((u:ℝ)+1)) (κ/2))
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1 / ((u:ℝ)+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ κ/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε₃ : 0 < η - ε := sub_pos.mpr
    ((show ε ≤ η/2 from min_le_left _ _).trans_lt (half_lt_self hη))
  have htend : Tendsto (fun X : ℕ => (X:ℝ)^(η-ε)) atTop atTop :=
    (tendsto_rpow_atTop hε₃).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh,eventually_gt_atTop 1,hlog.eventually_ge_atTop 1,
    htend.eventually_ge_atTop (Real.exp (e396_roughC u) * 2),
    e396_B_pow_le 1 1,e396_B_long.eventually (eventually_ge_atTop 1)]
    with X huni hX hl hx hB hH R hR hRX t ht D r hD hr hmod
  rw [one_mul,pow_one] at hB
  have hX0 : 0 < X := by omega
  have hR0 : 0 < R := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (X:ℝ)^κ) hR)
  have hMR : 1 ≤ X/R := (Nat.one_le_div_iff hR0).mpr hRX
  obtain ⟨hcop,hsize⟩ := e396_rough_scale hX0 hε hε₁ hε₂ hR hmod
  have hmod' : (D:ℝ) ≤ (X:ℝ)^(1-κ/2) := by simpa using hsize 1 hMR
  have hm := e396_rough_mass (u:=u) hX hl (show 0 < X/R from hMR)
    (((Nat.div_le_self _ _).trans (e396_B_ge X)).trans hB)
  let f := fun n : ℕ => lowDigitChar (t*Real.log n)
  let g := fun n : ℕ => if n ≡ r [MOD D] then f n else 0
  have hg := huni t ht D r _ hD hr hmod' hB hH
  have he (n : ℕ) :
      (if n ≡ r [MOD D] then
        ((e396_roughApprox u X (X/R) n - e396_roughAlpha u X (X/R) : ℝ):ℂ) *
          lowDigitChar (t*Real.log n) else 0) =
      ((e396_roughApprox u X (X/R) n - e396_roughAlpha u X (X/R) : ℝ):ℂ) * g n := by
    simp [f,g,mul_ite]
  simp_rw [he]
  refine le_trans (e396_rough_twist_bound (E:=2 * ((D:ℝ)⁻¹ * (X:ℝ)^(-η)))
    g (by positivity) hm ?_) (e396_rough_absorb hX0 hx)
  intro d hd
  have hd0 : 0 < d := (e396_rough_mem.mp hd).1
  obtain ⟨s,hs,hs'⟩ := e396_logavg_crt (r:=r) hD hd0 (e396_rough_coprime hd hD hcop)
  have hh' := huni t ht (D*d) s _ (Nat.mul_pos hD hd0) hs
    (hsize d (e396_rough_mem.mp hd).2.1) hB hH
  have he' (n : ℕ) : (if d ∣ n then g n else 0) =
      (if n ≡ s [MOD D*d] then f n else 0) := by
    unfold g
    simp only [hs' n]
    split_ifs <;> first | rfl | tauto
  simp_rw [he']
  exact e396_rough_twist_pair f g _ hg hh'
end

            
section
open Filter Topology Finset

                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_MellinSmall (X : ℕ) (A δ : ℝ) (Z : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (D r : ι → ℕ) (t : ι → ℝ) (c : ι → ℂ),
    (∀ i ∈ s, 0 < D i ∧ r i < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ ∧ |t i| ≤ (X:ℝ)^A) ∧
    (∑ i ∈ s, ‖c i‖ * (D i:ℝ)⁻¹) ≤ (X:ℝ)^δ ∧
    ∀ n ∈ Ico X (e396_B X), Z n = ∑ i ∈ s, c i *
      (if n ≡ r i [MOD D i] then lowDigitChar (t i * Real.log n) else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.mellinSparse (w : E396Window) (F : w.A) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base,
    ∃ Z, e396_MellinSmall X A δ Z ∧
      lowDigitRAvg X (e396_B X) (fun n => ‖(F.val X n:ℂ)-Z n‖) ≤ η

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_MellinSmall.bound {X : ℕ} (hX : 1 ≤ X) {A ε : ℝ} (hε : 0 < ε)
    {Z : ℕ → ℂ} (hZ : e396_MellinSmall X A (ε/2) Z) (W : ℕ → ℝ)
    (ht : ∀ t : ℝ, |t| ≤ (X:ℝ)^A → ∀ D r : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^ε →
        ‖lowDigitAvg X (e396_B X) (fun n => if n ≡ r [MOD D] then
          (W n:ℂ) * lowDigitChar (t*Real.log n) else 0)‖ ≤ (D:ℝ)⁻¹ * (X:ℝ)^(-ε)) :
    ‖lowDigitAvg X (e396_B X) (fun n => (W n:ℂ) * Z n)‖ ≤ (X:ℝ)^(-(ε/2)) := by
  obtain ⟨ι,s,D,r,t,c,h1,h2,h3⟩ := hZ
  let V (i : ι) (n : ℕ) : ℂ := if n ≡ r i [MOD D i] then
      (W n:ℂ) * lowDigitChar (t i * Real.log n) else 0
  have he : lowDigitAvg X (e396_B X) (fun n => (W n:ℂ) * Z n) =
      ∑ i ∈ s, c i * lowDigitAvg X (e396_B X) (V i) := by
    rw [show (∑ i ∈ s, c i * lowDigitAvg X (e396_B X) (V i)) =
      lowDigitAvg X (e396_B X) (fun n => ∑ i ∈ s, c i * V i n) by
        rw [lowDigitAvg_sum X _ s (fun i n => c i * V i n)]
        exact sum_congr rfl fun i _ => (lowDigitAvg_mul _ _ _ _).symm]
    apply sum_congr rfl
    intro n hn
    dsimp only
    congr 1
    rw [h3 n hn,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold V
    rw [mul_left_comm]
    split <;> simp
  rw [he]
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (0:ℝ) < X := by linarith
  calc
    _ ≤ ∑ i ∈ s, ‖c i‖ * (D i:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      obtain ⟨hd,hr,hD,ha⟩ := h1 i hi
      have hh := ht (t i) ha (D i) (r i) hd hr (hD.trans
        (Real.rpow_le_rpow_of_exponent_le hx (half_le_self hε.le)))
      rw [norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ ≤ (X:ℝ)^(ε/2) * (X:ℝ)^(-ε) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← Real.rpow_add hx']; congr 1; ring


variable {w : E396Window} {F : w.A} {u k X : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_residual (u k X n : ℕ) :=
  e396_roughApprox u X (X / e396_roughR k X) n -
    e396_roughAlpha u X (X / e396_roughR k X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_residual_bound (u : ℕ) (hk : 0 < k) :
    ∀ᶠ X in atTop, ∀ n ∈ Ico X (e396_B X),
      |e396_residual u k X n| ≤ (2:ℝ)^(2*u) + Real.exp (e396_roughC u) := by
  filter_upwards [e396_rough_window u k hk,e396_roughR_scale hk] with X hw hr
  intro n hn
  obtain ⟨hb,ha,_⟩ := hw _ hr.1 hr.2.1
  refine (abs_sub _ _).trans (add_le_add (hb n hn) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_div, Nat.abs_cast] using ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_residual_compare (u k X : ℕ) (C : ℝ)
    (hc : ∀ n ∈ Ico X (e396_B X), |e396_residual u k X n| ≤ C)
    (f : ℕ → ℝ) (Z : ℕ → ℂ) :
    |lowDigitRAvg X (e396_B X) (fun n => e396_residual u k X n * f n)| ≤
      C * lowDigitRAvg X (e396_B X) (fun n => ‖(f n:ℂ)-Z n‖) +
        ‖lowDigitAvg X (e396_B X) (fun n => (e396_residual u k X n:ℂ)*Z n)‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,lowDigitAvg_real]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
  rw [← lowDigitAvg_sub]
  apply lowDigitAvg_norm_bound
  intro n hn
  rw [Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc n hn) (norm_nonneg _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mellinSparse.residual (hs : w.mellinSparse F)
    (u : ℕ) (hk : 0 < k) : Tendsto (fun X => lowDigitRAvg X (e396_B X)
      (fun n => e396_residual u k X n * F.val X n)) w.base (𝓝 0) := by
  let C := (2:ℝ)^(2*u) + Real.exp (e396_roughC u)
  have hc : 0 < C := by unfold C; positivity
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨A,hA⟩ := hs (η/2/C) (by positivity)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨ε,hε,he⟩ := e396_rough_twist u (1/(2*(k:ℝ))) A (by positivity)
  have he' : Tendsto (fun X : ℕ => (X:ℝ)^(-(ε/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hA _ (half_pos hε),w.cofinal (e396_residual_bound u hk),
      w.cofinal he,w.cofinal (e396_roughR_scale hk),
      w.cofinal (he'.eventually (gt_mem_nhds (half_pos hη))),
      w.cofinal (eventually_ge_atTop 1)] with X hz hb ht hr hx hX
  obtain ⟨Z,hZ,hz'⟩ := hz
  have ha := hZ.bound hX hε (e396_residual u k X) (ht _ hr.2.2.1 hr.2.2.2)
  rw [Real.dist_eq,sub_zero]
  refine (e396_residual_compare u k X C hb (fun n => F.val X n) Z).trans_lt ?_
  have hsmall := (mul_le_mul_of_nonneg_left hz' hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
  exact (add_lt_add_of_le_of_lt hsmall (ha.trans_lt hx)).trans_eq (add_halves η)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_residual_error {X B : ℕ} (h : 0 < lowDigitHarm X B)
    (Y L F : ℕ → ℝ) (α μ C : ℝ) (hf : ∀ n, |F n| ≤ C) :
    |lowDigitRAvg X B (fun n => (Y n-μ)*F n) - lowDigitRAvg X B (fun n => (L n-α)*F n)| ≤
      C * (lowDigitRAvg X B (fun n => |L n-Y n|) + |μ-α|) := by
  unfold lowDigitRAvg
  rw [← sum_sub_distrib, show |μ-α| = ∑ n ∈ Ico X B, lowDigitWeightAB X B n * |μ-α| by
    rw [← sum_mul,lowDigitWeightAB_sum h,one_mul],← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  dsimp only
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (lowDigitWeightAB_nonneg _ _ _),
    ← mul_add,mul_left_comm C,sub_sub_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (lowDigitWeightAB_nonneg _ _ _)
  rw [mul_comm |Y n - L n - (μ-α)|,abs_sub_comm (L n) (Y n)]
  exact mul_le_mul (hf n) (abs_sub _ _) (abs_nonneg _) ((abs_nonneg _).trans (hf n))

open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.smooth_mean (hw : w.harmonic e396_B) (u : ℕ) :
    Tendsto (fun X => lowDigitRAvg X (e396_B X)
      (fun n => if e396_SmoothAt u X n then 1 else 0)) w.base (𝓝 (w.E (w.Y u))) := by
  refine (w.limit _).congr' ?_
  filter_upwards [hw] with X he
  rw [he]
  simp only [Y,Int.toNat_natCast]


open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mellinSparse.estimate (hs : w.mellinSparse F)
    (hw : w.harmonic e396_B) (u : ℕ) (hk : 0 < k)
    (C : ℝ) (hf : ∀ X n, |F.val X n| ≤ C) :
    |w.E ((w.Y u-w.E (w.Y u) • (1:w.A))*F)| ≤
      C * (2 * (4 * (Real.exp (e396_roughC u) * (e396_roughC u / (k:ℝ))))) := by
  let μ := w.E (w.Y u)
  let Y (X n : ℕ) : ℝ := if e396_SmoothAt u X n then 1 else 0
  let V := (w.Y u - μ • (1:w.A))*F
  let J := 4 * (Real.exp (e396_roughC u) * (e396_roughC u / (k:ℝ)))
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf 0 0)
  have hl := ((w.limit V).sub (hs.residual u hk)).abs
  rw [sub_zero] at hl
  have hm : Tendsto (fun X => |μ-lowDigitRAvg X (e396_B X) (Y X)|) w.base (𝓝 0) := by
    simpa only [sub_self, abs_zero, μ, Y] using ((tendsto_const_nhds (x := μ)).sub
      (hw.smooth_mean u)).abs
  have hd : Tendsto (fun X => 1 / lowDigitHarm X (e396_B X)) w.base (𝓝 0) :=
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop e396_B_long).mono_left w.cofinal
  have hr := ((hm.add hd).const_add (2*J)).const_mul C
  rw [zero_add,add_zero] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hw,w.cofinal (e396_roughR_scale hk),
    w.cofinal (e396_rough_window u k hk),w.cofinal (e396_rough_alpha u k hk),
    w.cofinal e396_B_long.pos] with X hw' hr' hX hα hpos
  let D := X / e396_roughR k X
  have ha : |lowDigitRAvg X (e396_B X) (Y X) - e396_roughAlpha u X D| ≤
      J + 1 / lowDigitHarm X (e396_B X) := hα _ hr'.1 hr'.2.1
  have he := (hX _ hr'.1 hr'.2.1).2.2
  rw [hw']
  have hv : (fun n : ℕ => V.val X n) = fun n : ℕ => (Y X n - μ)*F.val X n := by
    funext n
    simp [V,E396Window.Y,Y]
  rw [hv]
  refine (e396_residual_error hpos (Y X) (e396_roughApprox u X D)
    (fun n => F.val X n) (e396_roughAlpha u X D) μ C (fun n => hf _ _)).trans ?_
  refine mul_le_mul_of_nonneg_left ((add_le_add he
    ((abs_sub_le μ _ _).trans (add_le_add le_rfl ha))).trans ?_) hc
  change J + (|μ - lowDigitRAvg X (e396_B X) (Y X)| + (J + 1 / _)) ≤ _
  exact le_of_eq (by ring)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mellinSparse.orth (hs : w.mellinSparse F)
    (hw : w.harmonic e396_B) (u : ℕ) (hb : w.bounded F) :
    w.E ((w.Y u-w.E (w.Y u) • (1:w.A))*F) = 0 := by
  obtain ⟨C,hC⟩ := hb
  have ht := (((tendsto_const_nhds (x := e396_roughC u)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.exp (e396_roughC u)) |>.const_mul 4
    |>.const_mul 2 |>.const_mul C)
  simp only [mul_zero] at ht
  apply abs_eq_zero.mp
  exact le_antisymm (ge_of_tendsto ht ((eventually_gt_atTop 0).mono
    fun _ hk => hs.estimate hw u hk C hC)) (abs_nonneg _)

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_stationary_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀,
  ∀ (w : E396Window), w.harmonic e396_B → ∀ (T : ℕ → ℕ) (F : w.A),
    w.SuperProjection (2^d+2) u T F →
    ∀ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ), w.StableBand F T R Q →
    ∃ B ∈ w.tests (2^d+2) w.superScale, w.mellinSparse B ∧
      w.E ((F - w.E (w.Y u) • (1:w.A))*B) ≠ 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_stationary (h : e396_stationary_input) : carryInput := by
  apply carryInput_of_super
  intro d hd u₀
  obtain ⟨u,hu,hh⟩ := h d hd u₀
  refine ⟨u,hu,fun w hw => ?_⟩
  by_contra hf
  obtain ⟨T,F,hF⟩ := hw.super_obstruction hf
  obtain ⟨R,Q,hQ⟩ := hF.stable hw
  obtain ⟨B,hB,hs,hne⟩ := hh w hw T F hF R Q hQ
  have ho := hs.orth hw u hB.1
  apply hne
  rw [show (F-w.E (w.Y u) • (1:w.A))*B =
    (w.Y u-w.E (w.Y u) • (1:w.A))*B - (w.Y u-F)*B by ring,map_sub,hF.orth B hB,ho,sub_zero]
end

                 
section
open Filter Finset Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_tuples (P : Finset ℕ) (j : ℕ) :=
  Fintype.piFinset (fun _ : Fin j => P)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mellin_sum (P : Finset ℕ) (a : ℕ → ℂ) (L : ℝ) (k : ℤ) :=
  ∑ p ∈ P, a p * lowDigitChar ((k : ℝ) * Real.log (p : ℝ) / L)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_tuples_card (P : Finset ℕ) (j : ℕ) :
    (e396_mellin_tuples P j).card = P.card ^ j := by
  simp [e396_mellin_tuples,Fintype.card_piFinset]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_tuples_prime {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {j : ℕ} {q : Fin j → ℕ} (hq : q ∈ e396_mellin_tuples P j) (i : Fin j) :
    Nat.Prime (q i) := hP _ (Fintype.mem_piFinset.mp hq i)

                                                                   
                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_tuples_fiber {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (j b : ℕ) :
    ((e396_mellin_tuples P j).filter (fun q => (∏ i, q i) = b)).card ≤ j.factorial := by
  let S := (e396_mellin_tuples P j).filter (fun q => (∏ i, q i) = b)
  have he (q : Fin j → ℕ) (hq : q ∈ S) : (List.ofFn q).Perm b.primeFactorsList := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hq
    refine Nat.primeFactorsList_unique (List.prod_ofFn.trans hb) ?_
    intro p hp'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp'
    exact e396_mellin_tuples_prime hP hp i
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  refine le_trans (card_le_card_of_injOn List.ofFn
    (t := b.primeFactorsList.permutations.toFinset) ?_ List.ofFn_injective.injOn) ?_
  · intro x hx
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (he x hx))
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_permutations,← (he q hq).length_eq,List.length_ofFn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_char_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    lowDigitChar (∑ i ∈ s, f i) = ∏ i ∈ s, lowDigitChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lowDigitChar]
  | @insert a s ha ih => rw [sum_insert ha,lowDigitChar_add,prod_insert ha,ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_sum_pow {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (a : ℕ → ℂ) (L : ℝ) (k : ℤ) (j : ℕ) :
    (e396_mellin_sum P a L k)^j = ∑ q ∈ e396_mellin_tuples P j,
      (∏ i, a (q i)) * lowDigitChar ((k : ℝ) * Real.log (↑(∏ i, q i) : ℝ) / L) := by
  have he := prod_univ_sum (fun _ : Fin j => P)
    (fun _ p => a p * lowDigitChar ((k : ℝ) * Real.log (p : ℝ) / L))
  rw [prod_const,card_univ,Fintype.card_fin] at he
  refine he.trans (sum_congr rfl ?_)
  intro q hq
  have hq' (i : Fin j) (_ : i ∈ univ) : (q i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (e396_mellin_tuples_prime hP hq i).ne_zero
  rw [prod_mul_distrib,Nat.cast_prod,Real.log_prod hq',mul_sum,sum_div,e396_mellin_char_sum]
end

                 
section
open Filter Finset Topology
open scoped ComplexConjugate

noncomputable section

variable {U : Type*} [AddCommGroup U] [Fintype U]
    {ι : Type*}

                                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_unit_coeff (f : U → ℂ) (χ : AddChar U ℂ) : ℂ :=
  ∑ x, f x * χ (-x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_unit_translate (f : U → ℂ) (χ : AddChar U ℂ) (z : ℂ) (a : U) :
    e396_mellin_unit_coeff (fun x => z * f (x + a)) χ =
      (z * χ a) * e396_mellin_unit_coeff f χ := by
  unfold e396_mellin_unit_coeff
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ ?_
  intro x
  change _ = z * χ a * (f (x+a) * χ (-(x+a)))
  rw [show -(x + a) = -a + -x by abel,AddChar.map_add_eq_mul]
  have h : χ a * χ (-a) = 1 := by rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  linear_combination -(z * f (x + a) * χ (-x)) * h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_unit_energy (f : U → ℂ) :
    ∑ χ : AddChar U ℂ, ‖e396_mellin_unit_coeff f χ‖^2 =
      (Fintype.card U : ℝ) * ∑ x, ‖f x‖^2 := by
  classical
  have he (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,he,Complex.ofReal_natCast]
  simp only [e396_mellin_unit_coeff,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have hxy (x y : U) : (∑ χ : AddChar U ℂ, f x * χ (-x) * (conj (f y) * conj (χ (-y)))) =
      (f x * conj (f y)) * (if y = x then (Fintype.card U : ℂ) else 0) := by
    rw [← sub_eq_zero (a := y) (b := x),← AddChar.sum_apply_eq_ite (y-x),mul_sum]
    apply sum_congr rfl
    intro χ _
    rw [← AddChar.map_neg_eq_conj,neg_neg,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [hxy]
  simp [mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_variance (P : Finset ι) (z : ι → ℂ) :
    (∑ p ∈ P, ∑ q ∈ P, ‖z p - z q‖^2) =
      2 * P.card * ∑ p ∈ P, ‖z p‖^2 - 2 * ‖∑ p ∈ P, z p‖^2 := by
  have he (a b : ℂ) : ‖a - b‖^2 =
      ‖a‖^2 + ‖b‖^2 - 2 * a.re * b.re - 2 * a.im * b.im := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← sum_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.re_sum,Complex.im_sum]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_unit_gap (P : Finset ι) (z : ι → ℂ)
    (hz : ∀ p ∈ P, ‖z p‖ = 1) (hs : ‖∑ p ∈ P, z p‖ ≤ P.card / (2 : ℝ)) :
    (P.card : ℝ)^2 ≤ ∑ p ∈ P, ∑ q ∈ P, ‖z p - z q‖^2 := by
  rw [e396_mellin_variance, sum_congr rfl
    (show ∀ p ∈ P, ‖z p‖^2 = (1:ℝ) from fun p hp => by simp [hz p hp])]
  rw [sum_const,nsmul_eq_mul,mul_one]
  nlinarith only [sq_nonneg (P.card : ℝ), pow_le_pow_left₀ (norm_nonneg _) hs 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_unit_difference (f : U → ℂ) (χ : AddChar U ℂ)
    (z y : ℂ) (a b : U) :
    e396_mellin_unit_coeff (fun x => z * f (x+a) - y * f (x+b)) χ =
      (z * χ a - y * χ b) * e396_mellin_unit_coeff f χ := by
  rw [sub_mul,← e396_mellin_unit_translate,← e396_mellin_unit_translate]
  simp only [e396_mellin_unit_coeff,sub_mul,sum_sub_distrib]

                                                               
                                                                       
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_unit_leak (P : Finset ι) (z : ι → ℂ) (a : ι → U)
    (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (hs : ∀ χ : AddChar U ℂ, ‖∑ p ∈ P, z p * χ (a p)‖ ≤ P.card / (2 : ℝ))
    (f : U → ℂ) :
    (P.card : ℝ)^2 * ∑ x, ‖f x‖^2 ≤
      ∑ p ∈ P, ∑ q ∈ P, ∑ x, ‖z p * f (x+a p) - z q * f (x+a q)‖^2 := by
  have hc : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_left_comm,← e396_mellin_unit_energy]
  rw [Finset.mul_sum univ]
  simp only [Finset.mul_sum P]
  conv_rhs =>
    arg 2; ext p; arg 2; ext q
    rw [← e396_mellin_unit_energy (fun x => z p * f (x+a p) - z q * f (x+a q))]
  simp only [e396_mellin_unit_difference]
  rw [show (∑ p ∈ P, ∑ q ∈ P, ∑ χ : AddChar U ℂ,
      ‖(z p * χ (a p) - z q * χ (a q)) * e396_mellin_unit_coeff f χ‖^2) =
      ∑ χ : AddChar U ℂ, ∑ p ∈ P, ∑ q ∈ P,
      ‖(z p * χ (a p) - z q * χ (a q)) * e396_mellin_unit_coeff f χ‖^2 by
    conv_lhs => arg 2; ext p; rw [sum_comm]
    rw [sum_comm]]
  apply sum_le_sum
  intro χ _
  simp only [norm_mul,mul_pow,← sum_mul]
  refine mul_le_mul_of_nonneg_right (e396_mellin_unit_gap P
    (fun p => z p * χ (a p)) ?_ (hs χ)) (sq_nonneg _)
  intro p hp
  rw [norm_mul,hz p hp,χ.norm_apply,one_mul]


                                                                     
                                                                    
                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_select_units (K : Finset ℤ) (P : Finset ℕ) (a : ℕ → U) (L : ℝ)
    {B : ℕ}
    (hB : ∀ b : ℕ → ℂ, (∀ p ∈ P, ‖b p‖ = 1) →
      ∃ S ⊆ K, S.card ≤ B ∧ ∀ k ∈ K, k ∉ S → ‖e396_mellin_sum P b L k‖ ≤ P.card / (2 : ℝ)) :
    ∃ S ⊆ K, S.card ≤ Fintype.card U * B ∧
      ∀ k ∈ K, k ∉ S → ∀ f : U → ℂ,
        (P.card : ℝ)^2 * ∑ x, ‖f x‖^2 ≤
          ∑ p ∈ P, ∑ q ∈ P, ∑ x,
          ‖lowDigitChar ((k : ℝ) * Real.log (p : ℝ) / L) * f (x+a p) -
            lowDigitChar ((k : ℝ) * Real.log (q : ℝ) / L) * f (x+a q)‖^2 := by
  classical
  choose S hs hc he using fun χ : AddChar U ℂ => hB
    (fun p => χ (a p)) (fun p _ => χ.norm_apply _)
  let T := univ.biUnion S
  refine ⟨T,biUnion_subset.mpr (fun χ _ => hs χ),?_,?_⟩
  · refine (card_biUnion_le.trans (sum_le_sum (fun χ _ => hc χ))).trans_eq ?_
    simp [AddChar.card_eq]
  intro k hk hk' f
  refine e396_mellin_unit_leak P
    (fun p => lowDigitChar ((k : ℝ) * Real.log (p : ℝ) / L)) a
    (fun p _ => lowDigitChar_norm _) (fun χ => ?_) f
  have hn : k ∉ S χ := fun h => hk' (mem_biUnion.mpr ⟨χ,mem_univ _,h⟩)
  simpa only [e396_mellin_sum,mul_comm (χ _)] using he χ k hk hn


                      
end
end
