import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.TypeII

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open Maynard2019PrimesMissingDecimalDigit

lemma Fstep {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) (x : ℝ) :
    F q m (k+1) x = (‖digitalKernel m x‖/m) * F q m k (x*q) := by
  unfold F
  rw [fourier_step hq hm hmq,norm_mul,pow_succ']
  ring

lemma F_add {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k l : ℕ) (x : ℝ) :
    F q m (k+l) x = F q m k x * F q m l (x*(q:ℝ)^k) := by
  induction k generalizing x with
  | zero => simp [F,fourier, digits_zero hq]
  | succ k ih =>
    rw [Nat.succ_add,Fstep hq hm hmq,ih,Fstep hq hm hmq k,
      pow_succ' (q:ℝ), mul_assoc x, mul_assoc]

lemma F_truncate {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    {l k : ℕ} (hl : l ≤ k) (x : ℝ) :
    F q m k x ≤ F q m l x := by
  have hh := F_add hq hm hmq l (k-l) x
  rw [Nat.add_sub_of_le hl] at hh
  rw [hh]
  exact mul_le_of_le_one_right (F_nonneg _ _ _ _) (F_le_one hq hm hmq _ _)

lemma F_bin {q m k : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    F q m k x ≤ G q m k ⌊(q:ℝ)^k*x⌋₊ := by
  let z := (q:ℝ)^k*x
  have hz : 0 ≤ z := by unfold z; positivity
  have ha : ⌊z⌋₊ < q^k := (Nat.floor_lt hz).mpr (by
    rw [Nat.cast_pow]; exact mul_lt_of_lt_one_right (by positivity) h1)
  have ht := Nat.floor_le hz
  have ht' := Nat.lt_floor_add_one z
  have hh := F_cell hq hm hmq k _ ha (t:=z-⌊z⌋₊) (by linarith) (by linarith)
  rwa [add_sub_cancel,show z / (q:ℝ)^k = x by unfold z; field_simp] at hh

lemma point_multiplicity {ι : Type} (T : Finset ι) (x : ι → ℝ) {D Y : ℝ}
    (hd : 0 < D) (hy : 0 < Y)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ D*|x i-x j|)
    (h0 : ∀ i ∈ T, 0 ≤ x i) (a : ℕ) :
    (((T.filter (fun i => ⌊Y*x i⌋₊ = a)).card:ℝ)) ≤ D/Y+1 := by
  let S := T.filter (fun i => ⌊Y*x i⌋₊ = a)
  let slot := fun i => ⌊D*(x i - (a:ℝ)/Y)⌋₊
  have hb (i) (hi : i ∈ S) : 0 ≤ D*(x i-(a:ℝ)/Y) ∧ D*(x i-(a:ℝ)/Y) < D/Y := by
    obtain ⟨hit,he⟩ := mem_filter.mp hi
    have hh := Nat.floor_le (mul_nonneg hy.le (h0 i hit))
    have hh' := Nat.lt_floor_add_one (Y*x i)
    rw [he] at hh hh'
    constructor
    · exact mul_nonneg hd.le (sub_nonneg.mpr ((div_le_iff₀ hy).mpr (by linarith)))
    · rw [← mul_one_div D, mul_lt_mul_iff_right₀ hd, sub_lt_iff_lt_add, ← add_div,
        lt_div_iff₀ hy]
      linarith
  have hi : Set.InjOn slot (S : Set ι) := by
    intro i hi j hj he
    by_contra hne
    have h := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
    have h1 := Nat.floor_le (hb i hi).1
    have h2 := Nat.floor_le (hb j hj).1
    have h3 := Nat.lt_floor_add_one (D*(x i-(a:ℝ)/Y))
    have h4 := Nat.lt_floor_add_one (D*(x j-(a:ℝ)/Y))
    unfold slot at he
    rw [he] at h1 h3
    rw [← abs_of_pos hd,← abs_mul] at h
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hsub : S.image slot ⊆ range (⌊D/Y⌋₊+1) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hb i hi).2.le))
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi,card_range] at hc
  have hr := (Nat.cast_le (α:=ℝ)).mpr hc
  rw [Nat.cast_add,Nat.cast_one] at hr
  exact hr.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

lemma cell_aggregate {ι : Type} (T : Finset ι) (x : ι → ℝ) {D : ℝ}
    (hd : 0 < D) (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ D*|x i-x j|)
    (h0 : ∀ i ∈ T, 0 ≤ x i) (h1 : ∀ i ∈ T, x i < 1)
    {q m : ℕ} {s : ℝ} (hb : MassBound q m s) (hm : 0 < m) (hmq : m ≤ q)
    {k l : ℕ} (hl : l ≤ k) :
    ∑ i ∈ T, F q m k (x i) ≤
      (D/(q:ℝ)^l+1)*((q:ℝ)^l)^s := by
  have hq := lt_trans Nat.zero_lt_one hb.base
  let f := fun i => ⌊(q:ℝ)^l*x i⌋₊
  have hf (i) (hi : i ∈ T) : f i ∈ range (q^l) := by
    apply mem_range.mpr
    rw [show f i = ⌊(q:ℝ)^l*x i⌋₊ by rfl, Nat.floor_lt (mul_nonneg (by positivity) (h0 _ hi))]
    rw [Nat.cast_pow]; exact mul_lt_of_lt_one_right (by positivity) (h1 _ hi)
  calc
    _ ≤ ∑ i ∈ T, G q m l (f i) := by
      exact sum_le_sum fun i hi => (F_truncate hq hm hmq hl (x i)).trans
        (F_bin hq hm hmq (h0 i hi) (h1 i hi))
    _ ≤ ∑ a ∈ range (q^l), (D/(q:ℝ)^l+1) * G q m l a := by
      rw [← sum_fiberwise_of_maps_to hf (fun i => G q m l (f i))]
      refine sum_le_sum fun a _ => ?_
      calc
        _ = ∑ _i ∈ T.filter (fun i => f i = a), G q m l a :=
          sum_congr rfl fun i hi => congrArg _ (mem_filter.mp hi).2
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (point_multiplicity T x hd (by positivity)
            hsep h0 a) (G_nonneg _ _ _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mass_all hb _ (Subset.refl _)) (by positivity)

def reduced (d : ℕ) := (Ioo 0 d).filter (fun a => Nat.Coprime a d)
def farey (D : ℕ) := (Icc 1 D).sigma reduced
def coord (p : Σ _d : ℕ, ℕ) : ℝ := (p.2:ℝ)/p.1

lemma coord_mem {D : ℕ} {p : Σ _d : ℕ, ℕ} (hp : p ∈ farey D) :
    1 ≤ p.1 ∧ p.1 ≤ D ∧ 0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
  obtain ⟨ha,hb⟩ := mem_Icc.mp h₁
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₂
  exact ⟨ha,hb,(mem_Ioo.mp h₃).1,(mem_Ioo.mp h₃).2,h₄⟩

lemma coord_sep {D : ℕ} {a b : Σ _d : ℕ, ℕ} (ha : a ∈ farey D) (hb : b ∈ farey D)
    (hne : a ≠ b) : 1 ≤ (D:ℝ)^2 * |coord a - coord b| := by
  obtain ⟨ha1,haD,_,_,hac⟩ := coord_mem ha
  obtain ⟨hb1,hbD,_,_,hbc⟩ := coord_mem hb
  have hz : (a.2:ℤ)*b.1 - (b.2:ℤ)*a.1 ≠ 0 := by
    intro h
    have hnat : a.2*b.1 = b.2*a.1 := by exact_mod_cast sub_eq_zero.mp h
    have hab : a.1 ∣ b.1 := hac.symm.dvd_of_dvd_mul_left (by rw [hnat]; exact dvd_mul_left _ _)
    have hba : b.1 ∣ a.1 := hbc.symm.dvd_of_dvd_mul_left (by rw [← hnat]; exact dvd_mul_left _ _)
    have hd := Nat.dvd_antisymm hab hba
    rw [hd] at hnat
    have hh := Nat.eq_of_mul_eq_mul_right hb1 hnat
    exact hne (by cases a; cases b; dsimp at *; congr)
  have hr : (1:ℝ) ≤ |(a.2:ℝ)*b.1 - (b.2:ℝ)*a.1| := by exact_mod_cast Int.one_le_abs hz
  have hh : (a.2:ℝ)*b.1 - (b.2:ℝ)*a.1 =
      ((a.1:ℝ)*b.1) * (coord a-coord b) := by
    unfold coord
    field_simp
  rw [hh, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ a.1 * b.1)] at hr
  apply hr.trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)

def fareyMass (q m k d : ℕ) :=
  ∑ a ∈ reduced d, F q m k ((a:ℝ)/d)

theorem farey_aggregate {q m k D l : ℕ} {s : ℝ} (hb : MassBound q m s)
    (hm : 0 < m) (hmq : m ≤ q) (hd : 0 < D) (hl : l ≤ k) :
    ∑ d ∈ Icc 1 D, fareyMass q m k d ≤
      ((D:ℝ)^2/(q:ℝ)^l+1)*((q:ℝ)^l)^s := by
  have hh (p) (hp : p ∈ farey D) : 0 ≤ coord p ∧ coord p < 1 := by
    obtain ⟨h1,_,_,h₂,_⟩ := coord_mem hp
    unfold coord
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr h₂)⟩
  have h := cell_aggregate (farey D) coord (by positivity : 0 < (D:ℝ)^2)
    (fun _ ha _ hb' hne => coord_sep ha hb' hne) (fun p hp => (hh p hp).1)
    (fun p hp => (hh p hp).2) hb hm hmq hl
  simpa only [farey, coord, Finset.sum_sigma, fareyMass] using h

lemma coarse_point {q m : ℕ} (hb : MassBound q m (36/125)) : MassBound q m (3/10) :=
  ⟨hb.base,by norm_num,hb.growth.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hb.base.le : (1:ℝ) ≤ q) (by norm_num))⟩

lemma farey_power {q m k D : ℕ} (hb : MassBound q m (36/125))
    (hm : 0 < m) (hmq : m ≤ q) (hd : 1 ≤ D)
    (hdx : (D:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3)) :
    ∑ d ∈ Icc 1 (2*D), fareyMass q m k d ≤
       (8 * (q:ℝ)) * (D:ℝ)^((19:ℝ)/20) := by
  have hq : (1:ℝ) < q := by exact_mod_cast hb.base
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hdp : 0 < (D:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  have hX : 0 < (q:ℝ)^k := by positivity
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (one_le_pow₀ hD : 1 ≤ (D:ℝ)^2) hq
  let l := min j k
  have hb1 := farey_aggregate (coarse_point hb) hm hmq (by omega : 0 < 2*D) (show l ≤ k by exact min_le_right _ _)
  have hY : 0 < (q:ℝ)^l := by positivity
  have hY' : (q:ℝ)^l ≤ (D:ℝ)^2 :=
    (pow_le_pow_right₀ hq.le (min_le_left _ _)).trans hj
  have hpt : ((q:ℝ)^l)^((3:ℝ)/10) ≤ (D:ℝ)^((19:ℝ)/20) := by
    apply (Real.rpow_le_rpow (by positivity) hY' (by norm_num : (0:ℝ)≤3/10)).trans
    rw [← Real.rpow_natCast_mul hdp.le]
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  apply hb1.trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  rcases le_total j k with hjk | hjk
  · have hdiv : (2*(D:ℝ))^2/(q:ℝ)^l ≤ 4*(q:ℝ) := by
      rw [div_le_iff₀ hY,show l = j from min_eq_left hjk]
      rw [pow_succ' (q:ℝ) j] at hj'
      linarith
    exact mul_le_mul (by linarith) hpt (by positivity) (by positivity)
  · have hle : (D:ℝ)^((21:ℝ)/20) ≤ ((q:ℝ)^l)^((7:ℝ)/10) := by
      rw [show l = k from min_eq_right hjk]
      have h := Real.rpow_le_rpow hdp.le hdx (by norm_num : (0:ℝ)≤21/20)
      rwa [← Real.rpow_mul hX.le,show (2:ℝ)/3*(21/20)=7/10 by norm_num] at h
    have hh : ((2*(D:ℝ))^2 / (q:ℝ)^l) * ((q:ℝ)^l)^((3:ℝ)/10) ≤
        4*(D:ℝ)^((19:ℝ)/20) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hY]
      calc
        _ = 4*(D:ℝ)^((19:ℝ)/20) * (D:ℝ)^((21:ℝ)/20) * ((q:ℝ)^l)^((3:ℝ)/10) := by
          rw [mul_assoc 4, ← Real.rpow_add hdp, show (19:ℝ)/20 + 21/20 = ↑(2:ℕ) by norm_num,
            Real.rpow_natCast]
          ring
        _ ≤ 4*(D:ℝ)^((19:ℝ)/20) * ((q:ℝ)^l)^((7:ℝ)/10) * ((q:ℝ)^l)^((3:ℝ)/10) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hY]; norm_num
    rw [add_mul, one_mul]
    linarith [mul_le_mul_of_nonneg_right hq.le (by positivity : 0 ≤ (D:ℝ)^((19:ℝ)/20)), show 0 ≤ (D:ℝ)^((19:ℝ)/20) by positivity]

def fareyTerm (q m k d : ℕ) :=
  (d:ℝ)^((1:ℝ)/200) / d * fareyMass q m k d

lemma fareyMass_nonneg (q m k d : ℕ) : 0 ≤ fareyMass q m k d :=
  sum_nonneg fun _ _ => F_nonneg _ _ _ _

lemma fareyTerm_nonneg (q m k d : ℕ) : 0 ≤ fareyTerm q m k d :=
  mul_nonneg (by positivity) (fareyMass_nonneg _ _ _ _)

theorem farey_block {q m k D : ℕ} (hb : MassBound q m (36/125))
    (hm : 0 < m) (hmq : m ≤ q) (hd : 1 ≤ D)
    (hdx : (D:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3))
    {S : Finset ℕ} (hS : S ⊆ Icc D (2*D)) :
    ∑ d ∈ S, fareyTerm q m k d ≤ 16*(q:ℝ)/(D:ℝ)^((9:ℝ)/200) := by
  have hdp : (0:ℝ) < D := by positivity
  have h1 := farey_power hb hm hmq hd hdx
  have hsub : S ⊆ Icc 1 (2*D) := hS.trans (Icc_subset_Icc hd le_rfl)
  have hw (d : ℕ) (hd' : d ∈ S) :
      (d:ℝ)^((1:ℝ)/200) / d ≤ 2*(D:ℝ)^((1:ℝ)/200) / D := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hS hd')
    have he : (d:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast hu
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (d:ℝ)^((1:ℝ)/200)) hdp (Nat.cast_le.mpr hl)).trans ?_
    apply div_le_div_of_nonneg_right _ hdp.le
    apply (Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ)≤1/200)).trans
    rw [Real.mul_rpow (by norm_num) hdp.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1:ℝ)/200 ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)
  calc
    _ ≤ ∑ d ∈ S, 2*(D:ℝ)^((1:ℝ)/200) / D * fareyMass q m k d :=
      sum_le_sum fun d hd' => mul_le_mul_of_nonneg_right (hw d hd') (fareyMass_nonneg _ _ _ _)
    _ ≤ 2*(D:ℝ)^((1:ℝ)/200)/D * (8*q * (D:ℝ)^((19:ℝ)/20)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => fareyMass_nonneg _ _ _ _)).trans h1)
        (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hdp.ne' (by positivity)]
      have he : (D:ℝ)^((1:ℝ)/200) * (D:ℝ)^((19:ℝ)/20) * (D:ℝ)^((9:ℝ)/200) = D := by
        rw [← Real.rpow_add hdp, ← Real.rpow_add hdp]; norm_num
      linear_combination 16*(q:ℝ)*he

lemma phase_eq (x : ℝ) : phase x = e x := by
  unfold phase e
  congr 1
  push_cast
  ring

lemma kernel_pair {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    ‖digitalKernel m x‖ ≤ ‖1 + phase x‖ + ((m:ℝ) - 2) := by
  have he : digitalKernel m x = (1+phase x) +
      ∑ j ∈ range (m-2), phase x ^ (2+j) := by
    unfold digitalKernel
    conv_lhs => rw [show m = 2+(m-2) by omega, sum_range_add]
    simp [Finset.sum_range_succ]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  simp [norm_pow, phase_norm, Nat.cast_sub hm]

def decay (q m : ℕ) : ℝ := 1 - 1 / ((q:ℝ)^2 * (m:ℝ))

lemma decay_spec {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) :
    0 < decay q m ∧ decay q m < 1 := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold decay
  have h : (1:ℝ) < (q:ℝ)^2 * m := one_lt_mul_of_lt_of_le (by nlinarith) (by linarith)
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr h),sub_lt_self _ (by positivity)⟩

lemma kernel_drop {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) {x : ℝ}
    (hx : 1 / (2*(q:ℝ)) ≤ distInt x) :
    ‖digitalKernel m x‖ / m ≤ decay q m := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hv : 2/(q:ℝ) ≤ ‖(1:ℂ)-phase x‖ := by
    rw [phase_eq]
    refine le_trans ?_ (Slice.four_mul_distInt_le_norm_one_sub_e x)
    rw [show (2:ℝ)/q = 4 * (1/(2*(q:ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have hpar := parallelogram_law_with_norm ℂ (1:ℂ) (phase x)
  rw [norm_one,phase_norm] at hpar
  have hsq := pow_le_pow_left₀ (by positivity) hv 2
  rw [div_pow,show (2:ℝ)^2 = 4 by norm_num] at hsq
  have hh : ‖1+phase x‖ ≤ 2-1/(q:ℝ)^2 := by
    have hi : 1/(q:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith)
    rw [show (4:ℝ)/(q:ℝ)^2 = 4*(1/(q:ℝ)^2) by ring] at hsq
    nlinarith [sq_nonneg (1/(q:ℝ)^2)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
  unfold decay
  rw [sub_mul,one_mul,div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity)]
  linarith [kernel_pair hm x]

lemma dist_mul_small {q : ℕ} (hq : 0 < q) {x : ℝ}
    (h : distInt x < 1/(2*(q:ℝ))) :
    distInt (x*q) = distInt x * q := by
  have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*q)).mp h
  have ha : |(x*q) - ((round x * (q:ℤ):ℤ):ℝ)| = distInt x * q := by
    rw [Int.cast_mul,Int.cast_natCast, ← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ))]
    rfl
  have hlt : |(↑(round (x*q) - round x*(q:ℤ)):ℝ)| < 1 := by
    rw [Int.cast_sub]
    have ht := abs_sub_le ((round (x*q)):ℝ) (x*q) ((round x * (q:ℤ):ℤ):ℝ)
    rw [abs_sub_comm _ (x*q),ha] at ht
    linarith [abs_sub_round (x*q)]
  have he := Int.abs_lt_one_iff.mp (show |round (x*q)-round x*(q:ℤ)| < 1 by exact_mod_cast hlt)
  unfold distInt
  rw [sub_eq_zero.mp he]
  exact ha

lemma block_far {q L : ℕ} (hq : 1 < q) (x : ℝ)
    (h : 1/2 ≤ distInt x * (q:ℝ)^L) :
    ∃ j ≤ L, 1/(2*(q:ℝ)) ≤ distInt (x*(q:ℝ)^j) := by
  by_contra! bad
  have he (i : ℕ) (hi : i ≤ L) : distInt (x*(q:ℝ)^i) = distInt x * (q:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc,dist_mul_small (by omega) (bad i (by omega)),
        ih (by omega),mul_assoc]
  have hh := bad L le_rfl
  rw [he L le_rfl] at hh
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  exact (not_lt_of_ge h) (hh.trans_le (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))

lemma F_factor {q m k i : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (x : ℝ) (hi : i < k) :
    F q m k x ≤ ‖digitalKernel m (x*(q:ℝ)^i)‖ / (m:ℝ) := by
  apply (F_truncate (by omega) (by omega) hmq hi x).trans
  rw [F_add (by omega) (by omega) hmq i 1, Fstep (by omega) (by omega) hmq 0]
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (F_nonneg _ _ _ _))
    (F_le_one (by omega) (by omega) hmq _ _)).trans
      (mul_le_of_le_one_right (by positivity) (F_le_one (by omega) (by omega) hmq _ _))

lemma F_blocks {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (x : ℝ) (L r : ℕ)
    (hd : ∀ i < r*(L+1), 1/2 ≤ distInt (x*(q:ℝ)^i) * (q:ℝ)^L) :
    F q m (r*(L+1)) x ≤ decay q m ^ r := by
  induction r with
  | zero => simpa only [pow_zero] using F_le_one (by omega) (by omega) hmq (0*(L+1)) x
  | succ r ih =>
    rw [Nat.succ_mul] at hd ⊢
    have hi := ih (fun i hi => hd i (by omega))
    obtain ⟨j,hj,hf⟩ := block_far hq _ (hd (r*(L+1)) (by omega))
    rw [pow_succ,F_add (by omega) (by omega) hmq]
    exact mul_le_mul hi ((F_factor hq hm hmq _ (Nat.lt_succ_of_le hj)).trans
      (kernel_drop hq hm hf)) (F_nonneg _ _ _ _) (pow_nonneg (decay_spec hq hm).1.le _)

lemma rat_dist {q d a : ℕ} (ha : a ∈ reduced d) (hc : d.Coprime q) (i : ℕ) :
    1/(d:ℝ) ≤ distInt ((a:ℝ)/d*(q:ℝ)^i) := by
  obtain ⟨ha',ha''⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_Ioo.mp ha'
  have hd : 0 < d := by omega
  let z := round ((a:ℝ)/d*(q:ℝ)^i)
  have hne : (a:ℤ)*(q:ℤ)^i - z*d ≠ 0 := by
    intro he
    have hh : (d:ℤ) ∣ (a:ℤ)*(q:ℤ)^i := ⟨z, by rw [mul_comm (d:ℤ) z]; exact sub_eq_zero.mp he⟩
    have hd' : d ∣ a*q^i := by exact_mod_cast hh
    exact (not_lt_of_ge (Nat.le_of_dvd h1 ((hc.pow_right i).dvd_of_dvd_mul_right hd'))) h2
  have h1 : (1:ℝ) ≤ |((↑((a:ℤ)*(q:ℤ)^i-z*d)):ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have he : (a:ℝ)/d*(q:ℝ)^i - z = ((↑((a:ℤ)*(q:ℤ)^i-z*d)):ℝ)/d := by
    push_cast
    field_simp
  change _ ≤ |(a:ℝ)/d*(q:ℝ)^i-z|
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem block_decay {q m k r a d : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (ha : a ∈ reduced d) (hc : d.Coprime q) (hd : d ≤ q^r) (hr : r*(r+1) ≤ k) :
    F q m k ((a:ℝ)/d) ≤ decay q m ^ r := by
  have hd0 := (mem_Ioo.mp (mem_filter.mp ha).1).1.trans (mem_Ioo.mp (mem_filter.mp ha).1).2
  refine (F_truncate (by omega) (by omega) hmq hr _).trans
    (F_blocks hq hm hmq _ _ _ ?_)
  intro i _
  have he : (d:ℝ) ≤ (q:ℝ)^r := by exact_mod_cast hd
  have h := mul_le_mul (rat_dist ha hc i) he (Nat.cast_nonneg _) (distInt_nonneg _)
  rw [div_mul_cancel₀ _ (by positivity)] at h
  exact le_trans (by norm_num) h

def blockLength (k : ℕ) := Nat.sqrt k - 1

lemma blockLength_tendsto : Tendsto blockLength atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((b+1)*(b+1))] with k hk
  unfold blockLength
  have := Nat.le_sqrt.mpr hk
  omega

lemma blockLength_size {k : ℕ} (hk : 4 ≤ k) :
    1 ≤ blockLength k ∧ blockLength k * (blockLength k + 1) ≤ k ∧
    k ≤ 9 * (blockLength k)^2 := by
  have h : 2 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have he : Nat.sqrt k = blockLength k + 1 := by unfold blockLength; omega
  have h1 := Nat.sqrt_le k
  have h2 := Nat.sqrt_le_add k
  rw [he] at h1 h2 h
  exact ⟨by omega,by nlinarith,by nlinarith [show 1 ≤ blockLength k by omega]⟩

lemma subexponential {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (B : ℕ) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ k : ℕ in atTop, C * (k:ℝ)^B * r^(blockLength k) ≤ 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (2*B) hr hr').eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/(C*9^B)))
  filter_upwards [blockLength_tendsto.eventually h,eventually_ge_atTop (4:ℕ)] with k hh hk
  have h1 : (k:ℝ) ≤ 9*(blockLength k:ℝ)^2 := by exact_mod_cast (blockLength_size hk).2.2
  have h2 : ((blockLength k):ℝ)^(2*B)*r^(blockLength k) ≤ 1/(C*9^B) := le_of_lt hh
  rw [le_div_iff₀ (by positivity)] at h2
  calc
    _ ≤ C*(9*(blockLength k:ℝ)^2)^B*r^(blockLength k) := by gcongr
    _ ≤ _ := by rw [mul_pow, ← pow_mul]; linarith

lemma small_moduli {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (B A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ d ∈ S, 1 ≤ d ∧ d ≤ 2*k^B ∧ d.Coprime q) →
      ∑ d ∈ S, fareyTerm q m k d ≤ 1/(2*(k:ℝ)^A) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have h1 := subexponential (by positivity) (inv_lt_one_of_one_lt₀ hq') B 2 (by norm_num)
  obtain ⟨hp,hdec⟩ := decay_spec hq hm
  have h2 := subexponential hp.le hdec (2*B+A) 8 (by norm_num)
  filter_upwards [h1,h2,eventually_ge_atTop (4:ℕ)] with k hk1 hk2 hk S hs
  let r := blockLength k
  let R := 2*k^B
  have hR : R ≤ q^r := by
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)] at hk1
    exact_mod_cast hk1
  have ht (d) (hd : d ∈ S) : fareyTerm q m k d ≤ (R:ℝ) * (decay q m)^r := by
    obtain ⟨hd1,hd2,hc⟩ := hs d hd
    have hdp : (1:ℝ) ≤ d := by exact_mod_cast hd1
    have hw : (d:ℝ)^((1:ℝ)/200)/(d:ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_le hdp (by norm_num : (1:ℝ)/200 ≤ 1)).trans_eq
        (Real.rpow_one _)
    unfold fareyTerm
    apply (mul_le_of_le_one_left (fareyMass_nonneg _ _ _ _) hw).trans
    have hc' : (reduced d).card ≤ R := by
      apply le_trans _ hd2
      simpa only [card_range] using card_le_card (show reduced d ⊆ range d from
        fun _ hh => mem_range.mpr (mem_Ioo.mp (mem_filter.mp hh).1).2)
    have hle : ∀ a ∈ reduced d, F q m k ((a:ℝ)/d) ≤ decay q m ^ r :=
      fun _ ha => block_decay hq hm hmq ha hc (hd2.trans hR) (blockLength_size hk).2.1
    have hh := sum_le_card_nsmul _ _ _ hle
    rw [nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (by positivity))
  have hsub : S ⊆ Icc 1 R := fun d hd => mem_Icc.mpr ⟨(hs d hd).1,(hs d hd).2.1⟩
  have hcard : S.card ≤ R := by simpa using card_le_card hsub
  have hsum := sum_le_card_nsmul _ _ _ ht
  rw [nsmul_eq_mul] at hsum
  apply hsum.trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity : 0 ≤ (R:ℝ)*decay q m^r)).trans
  rw [le_div_iff₀ (by positivity)]
  unfold R r
  push_cast
  rw [pow_add,Nat.mul_comm 2 B,pow_mul] at hk2
  linarith

lemma count_levels {q k : ℕ} (hq : 1 < q) (hk : 1 ≤ k) :
    (dyads (q^k)).card ≤ q*k := by
  have hh := Nat.lt_two_pow_self (n:=q)
  have he := Nat.pow_lt_pow_left hh (show k ≠ 0 by omega)
  rw [← pow_mul] at he
  have h1 := Nat.pow_log_le_self 2 (by positivity : q^k ≠ 0)
  have hl := (pow_lt_pow_iff_right₀ (by decide : 1<2)).mp (h1.trans_lt he)
  simp only [dyads,card_range]
  omega

lemma large_moduli {q m : ℕ} (hb : MassBound q m (36/125)) (hm : 2 ≤ m) (hmq : m ≤ q)
    (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ d ∈ S, 2*k^(200*(A+2)) < d ∧ (d:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3)) →
      ∑ d ∈ S, fareyTerm q m k d ≤ 1/(2*(k:ℝ)^A) := by
  have hq := hb.base
  filter_upwards [eventually_ge_atTop (32*q^2+1)] with k hk S hs
  have hk' : 1 ≤ k := by omega
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  have hbig : 32*(q:ℝ)^2 ≤ k := by exact_mod_cast (by omega : 32*q^2 ≤ k)
  have hX1 : (1:ℝ) ≤ (q:ℝ)^k := one_le_pow₀ (by exact_mod_cast hq.le)
  let P := fun j d : ℕ => 2^j ≤ d ∧ d ≤ 2*2^j
  have hcover : ∀ d ∈ S, ∃ j ∈ dyads (q^k), P j d := by
    intro d hd
    obtain ⟨hd1,hd2⟩ := hs d hd
    have hdx : (d:ℝ) ≤ (q:ℝ)^k := hd2.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
    obtain ⟨j,hj,hj1,hj2⟩ := scale_cover (X:=q^k)
      (by exact_mod_cast (by omega : 1 ≤ d) : (1:ℝ) ≤ d) (by rwa [Nat.cast_pow])
    unfold scale at hj1 hj2
    exact ⟨j,hj,by exact_mod_cast hj1,by exact_mod_cast hj2⟩
  let C := 16*(q:ℝ)/(k:ℝ)^(A+2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hblock (j : ℕ) (_ : j ∈ dyads (q^k)) : ∑ d ∈ S.filter (P j), fareyTerm q m k d ≤ C := by
    by_cases hne : (S.filter (P j)).Nonempty
    · obtain ⟨d,hd⟩ := hne
      obtain ⟨hs',hjd,hdj⟩ := mem_filter.mp hd
      obtain ⟨hcut,hsize⟩ := hs d hs'
      have hdx := (Nat.cast_le (α:=ℝ)).mpr hjd
      have hlow : k^(200*(A+2)) ≤ 2^j := by omega
      have hlt : (k:ℝ)^(200*(A+2)) ≤ (↑(2^j:ℕ):ℝ) := by exact_mod_cast hlow
      have hj0 : 1 ≤ 2^j := Nat.one_le_pow _ _ (by norm_num)
      have hp : (k:ℝ)^(A+2) ≤ (↑(2^j:ℕ):ℝ)^((9:ℝ)/200) := by
        refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hlt (by norm_num : (0:ℝ) ≤ 9/200))
        rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast (k:ℝ) (A+2)]
        apply Real.rpow_le_rpow_of_exponent_le hk1
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) A]
      have hsub : S.filter (P j) ⊆ Icc (2^j) (2*2^j) :=
        fun d hd => mem_Icc.mpr (mem_filter.mp hd).2
      exact (farey_block hb (by omega) hmq hj0 (hdx.trans hsize) hsub).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hp)
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      exact hc
  refine (cover_weight S (dyads (q^k)) P _ (fareyTerm_nonneg q m k) C hcover (fun i hi => by
    convert hblock i hi using 2
    congr 1)).trans ?_
  have hh : ((dyads (q^k)).card:ℝ) ≤ (q:ℝ)*k := by exact_mod_cast count_levels hq hk'
  apply (mul_le_mul_of_nonneg_right hh hc).trans
  unfold C
  rw [pow_add]
  field_simp
  linarith

theorem farey_decay {q m : ℕ} (hb : MassBound q m (36/125)) (hm : 2 ≤ m) (hmq : m ≤ q)
    (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ d ∈ S, 1 ≤ d ∧ (d:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3) ∧ d.Coprime q) →
      ∑ d ∈ S, fareyTerm q m k d ≤ 1/(k:ℝ)^A := by
  filter_upwards [small_moduli hb.base hm hmq (200*(A+2)) A,
    large_moduli hb hm hmq A] with k h1 h2 S hs
  let p := fun d => d ≤ 2*k^(200*(A+2))
  rw [← sum_filter_add_sum_filter_not S p]
  have ha := h1 (S.filter p) fun d hd =>
    ⟨(hs d (mem_filter.mp hd).1).1,(mem_filter.mp hd).2,(hs d (mem_filter.mp hd).1).2.2⟩
  have hb' := h2 (S.filter (fun d => ¬p d)) fun d hd =>
    ⟨lt_of_not_ge (mem_filter.mp hd).2,(hs d (mem_filter.mp hd).1).2.1⟩
  exact (add_le_add ha hb').trans_eq (by ring)

end
end LargeBaseDigits
