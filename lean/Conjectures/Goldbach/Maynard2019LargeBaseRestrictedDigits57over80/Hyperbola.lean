import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Triple

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open Maynard2019PrimesMissingDecimalDigit

def axis (X a : ℕ) := (1:ℝ)/((a:ℝ)+1) + 1/((↑(X-1-a:ℕ):ℝ)+1)

lemma axis_pos (X a : ℕ) : 0 < axis X a := by unfold axis;positivity

lemma axis_sum (X : ℕ) : ∑ a ∈ range X, axis X a ≤ 2*(1+Real.log X) := by
  unfold axis
  rw [sum_add_distrib,sum_range_reflect (fun a => (1:ℝ)/((a:ℝ)+1))]
  have he : ∑ a ∈ range X, (1:ℝ)/((a:ℝ)+1) = (harmonic X:ℝ) := by simp [harmonic,one_div]
  rw [he]
  linarith [harmonic_le_one_add_log X]

def rowCut (X N a : ℕ) : ℂ := digitalKernel N ((a:ℝ)/X) / X

lemma rowCut_bound {X N a : ℕ} (hx : 0 < X) (hn : N ≤ X) (ha : a < X) :
    ‖rowCut X N a‖ ≤ axis X a := by
  rw [rowCut,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  have hh := kernel_cell hx hn ha (le_refl (0:ℝ)) zero_le_one
  rw [add_zero] at hh
  exact hh.trans_eq (by unfold axis;ring)

lemma rowCut_eq {X N n : ℕ} (hx : 0 < X) (hn : N ≤ X) (hi : n < X) :
    ∑ a ∈ range X, rowCut X N a * wave X a n = if n < N then (1:ℂ) else 0 := by
  have hh := exponential_sum_decomposition hx (range N) (range_mono hn) hi
  have hx' : (X:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [rowCut,div_mul_eq_mul_div,← sum_div, digitalKernel,phase_eq,wave, ← e_mul_nat]
  rw [hh,mul_div_cancel_left₀ _ hx']
  simp [indSet];split <;> simp

lemma rowCut_prod {X u v : ℕ} (hx : 0 < X) (hu : 0 < u) (hv : v < X) :
    ∑ a ∈ range X, rowCut X ((X-1)/u+1) a * wave X a v =
      if u*v < X then (1:ℂ) else 0 := by
  have hn : (X-1)/u+1 ≤ X := by have := Nat.div_le_self (X-1) u;omega
  have he : v < (X-1)/u+1 ↔ u*v < X := by
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le hu,mul_comm];omega
  simp only [rowCut_eq hx hn hv,he]

def boxSum (X : ℕ) (I J : Finset ℕ) (α β : ℕ → ℂ) (a : ℕ) :=
  ∑ i ∈ I, ∑ j ∈ J, α i * β j * wave X a (i*j)

def truncated (X : ℕ) (I J : Finset ℕ) (α β : ℕ → ℂ) (a : ℕ) :=
  ∑ i ∈ I, ∑ j ∈ J, if i*j < X then α i * β j * wave X a (i*j) else 0

lemma truncated_swap (X : ℕ) (I J : Finset ℕ) (α β : ℕ → ℂ) (a : ℕ) :
    truncated X I J α β a = truncated X J I β α a := by
  unfold truncated
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm i j,mul_comm (α i)]

lemma cutoff_expansion {X : ℕ} (hx : 0 < X) {I J : Finset ℕ}
    (hi : ∀ i ∈ I, 0 < i) (hj : ∀ j ∈ J, j < X) (α β : ℕ → ℂ) (a : ℕ) :
    truncated X I J α β a = ∑ r ∈ range X, boxSum X I J
      (fun i => α i * rowCut X ((X-1)/i+1) r) (fun j => β j * wave X r j) a := by
  unfold truncated boxSum
  rw [sum_comm (s:=range X)]
  refine sum_congr rfl fun i hui => ?_
  rw [sum_comm (s:=range X)]
  refine sum_congr rfl fun j hvj => ?_
  have he := rowCut_prod hx (hi i hui) (hj j hvj)
  calc
    _ = (α i * β j * wave X a (i*j)) * (if i*j < X then (1:ℂ) else 0) := by split <;> simp
    _ = _ := by
      rw [← he,mul_sum]
      exact sum_congr rfl fun r _ => by ring

def AllBoxes (X : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (Y : ℝ) : Prop :=
  ∀ lo hi n : ℕ, lo ≤ hi →
    (X:ℝ)^((9:ℝ)/25) ≤ n →
    (n:ℝ) ≤ (X:ℝ)^((42495:ℝ)/100000) →
    (↑(hi-lo+1:ℕ):ℝ)*n ≤ 4*(X:ℝ) →
    ∀ J : Finset ℕ, (∀ j ∈ J, 1 ≤ j ∧ j ≤ n) →
    ∀ α β : ℕ → ℂ, (∀ i ∈ Icc lo hi, ‖α i‖ ≤ 1) → (∀ j ∈ J, ‖β j‖ ≤ 1) →
    (∑ a ∈ E, w a * bilinear X lo hi J α β a) ≤ Y

structure Rectangle (X : ℕ) (I J : Finset ℕ) : Prop where
  bound : ∃ H n : ℕ, 1 ≤ H ∧
    (X:ℝ)^((9:ℝ)/25) ≤ n ∧
    (n:ℝ) ≤ (X:ℝ)^((42495:ℝ)/100000) ∧ H*n ≤ 4*X ∧
    I ⊆ Icc 1 H ∧ J ⊆ Icc 1 n ∧ ∀ j ∈ J, j < X

section
variable {X : ℕ} {E I J : Finset ℕ} {w : ℕ → ℝ} {Y A D : ℝ}

lemma AllBoxes.unit (hbox : AllBoxes X E w Y) (h : Rectangle X I J)
    {α β : ℕ → ℂ} (ha : ∀ i ∈ I, ‖α i‖ ≤ 1) (hb : ∀ j ∈ J, ‖β j‖ ≤ 1) :
    ∑ a ∈ E, w a * ‖boxSum X I J α β a‖ ≤ Y := by
  obtain ⟨H,n,hH,h1,h2,h3,hi,hj,_⟩ := h.bound
  let f := fun i => if i ∈ I then α i else 0
  have hf : ∀ i ∈ Icc 1 H, ‖f i‖ ≤ 1 := by
    intro i _
    by_cases h' : i ∈ I
    · simpa [f,h'] using ha i h'
    · simp [f,h']
  have hp : (↑(H-1+1:ℕ):ℝ)*n ≤ 4*(X:ℝ) := by rw [Nat.sub_add_cancel hH];exact_mod_cast h3
  apply le_trans _ (hbox 1 H n hH h1 h2 hp J (fun j hj' => mem_Icc.mp (hj hj')) f β hf hb)
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  have he : boxSum X I J α β a =
      ∑ i ∈ Icc 1 H, ∑ j ∈ J, f i * β j * wave X a (i*j) := by
    calc
      _ = ∑ i ∈ I, ∑ j ∈ J, f i * β j * wave X a (i*j) :=
        sum_congr rfl fun i hi' => by simp [f,hi']
      _ = _ := sum_subset hi fun i _ hi' => by simp [f,hi']
  rw [he,bilinear]
  simp only [wave,Nat.cast_mul]

lemma AllBoxes.scaled (hbox : AllBoxes X E w Y) (h : Rectangle X I J)
    (hA : 0 < A) (hD : 0 < D) {α β : ℕ → ℂ}
    (ha : ∀ i ∈ I, ‖α i‖ ≤ A) (hb : ∀ j ∈ J, ‖β j‖ ≤ D) :
    ∑ a ∈ E, w a * ‖boxSum X I J α β a‖ ≤ A * D * Y := by
  let f (i : ℕ) := α i / (A:ℂ)
  let g (j : ℕ) := β j / (D:ℂ)
  have hf : ∀ i ∈ I, ‖f i‖ ≤ 1 := by
    intro i hi
    rw [show f i = α i / (A:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hA,div_le_one hA]
    exact ha _ hi
  have hg : ∀ j ∈ J, ‖g j‖ ≤ 1 := by
    intro j hj
    rw [show g j = β j / (D:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hD,div_le_one hD]
    exact hb _ hj
  apply le_trans _ (mul_le_mul_of_nonneg_left (hbox.unit h hf hg) (by positivity))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  have hA' : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hD' : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : boxSum X I J α β a = ((A:ℂ)*(D:ℂ))*boxSum X I J f g a := by
    simp only [boxSum,mul_sum,f,g]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp
  rw [he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hA,abs_of_pos hD]
  ring

theorem AllBoxes.truncate (hbox : AllBoxes X E w Y) (h : Rectangle X I J)
    (hx : 0 < X) (hw : ∀ a, 0 ≤ w a) (hy : 0 ≤ Y)
    (hA : 0 < A) (hD : 0 < D) {α β : ℕ → ℂ}
    (ha : ∀ i ∈ I, ‖α i‖ ≤ A) (hb : ∀ j ∈ J, ‖β j‖ ≤ D) :
    ∑ a ∈ E, w a * ‖truncated X I J α β a‖ ≤ A*D*Y*(2*(1+Real.log X)) := by
  obtain ⟨H,n,_,_,_,_,hi,_,hj⟩ := h.bound
  have hi0 : ∀ i ∈ I, 0 < i := fun i h' => (mem_Icc.mp (hi h')).1
  let f (r i : ℕ) := α i * rowCut X ((X-1)/i+1) r
  let g (r j : ℕ) := β j * wave X r j
  have h1 : ∑ a ∈ E, w a * ‖truncated X I J α β a‖ ≤
      ∑ a ∈ E, ∑ r ∈ range X, w a * ‖boxSum X I J (f r) (g r) a‖ := by
    refine sum_le_sum fun a _ => ?_
    rw [cutoff_expansion hx hi0 hj,← mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw _)
  rw [sum_comm (s:=E)] at h1
  refine h1.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (axis_sum X) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hf : ∀ i ∈ I, ‖f r i‖ ≤ A * axis X r := by
    intro i h'
    have hn : (X-1)/i+1 ≤ X := by have := Nat.div_le_self (X-1) i;omega
    unfold f
    rw [norm_mul]
    exact mul_le_mul (ha i h') (rowCut_bound hx hn (mem_range.mp hr)) (by positivity) hA.le
  have hg : ∀ j ∈ J, ‖g r j‖ ≤ D := by
    intro j h'
    unfold g wave
    rw [norm_mul,norm_e,mul_one]
    exact hb j h'
  exact (hbox.scaled h (mul_pos hA (axis_pos X r)) hD hf hg).trans_eq (by ring)

end

def convolution (V : Finset ℕ) (β : ℕ → ℝ) (L w : ℕ) : ℂ :=
  ∑ v ∈ V.filter (fun v => v ∣ w ∧ 2 ≤ w/v ∧ isRough L (w/v)), (β v:ℂ)

lemma convolution_le {V : Finset ℕ} {β : ℕ → ℝ} {L X : ℕ} {D : ℝ}
    (hD : ∀ w : ℕ, w < X →
      ∑ v ∈ V.filter (fun v => v ∣ w ∧ 2 ≤ w/v ∧ isRough L (w/v)), |β v| ≤ D)
    {w : ℕ} (hw : w < X) : ‖convolution V β L w‖ ≤ D := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hD w hw

lemma fold_sift {X L u : ℕ} (hu : 1 ≤ u) {V : Finset ℕ} (hv : ∀ v ∈ V, 1 ≤ v)
    (β : ℕ → ℝ) (g : ℕ → ℂ) :
    ∑ v ∈ V, (β v:ℂ) * (∑ n ∈ (siftSet X (u*v) L).erase 1, g (u*v*n)) =
      ∑ w ∈ Ico 1 X, if u*w < X then convolution V β L w * g (u*w) else 0 := by
  have he (w : ℕ) : (if u*w < X then convolution V β L w * g (u*w) else 0) =
      ∑ v ∈ V, if u*w < X ∧ v ∣ w ∧ 2 ≤ w/v ∧ isRough L (w/v)
        then (β v:ℂ) * g (u*w) else 0 := by
    by_cases h : u*w < X
    · simp only [h,ite_true,true_and,convolution,sum_mul,sum_filter,ite_mul,zero_mul]
    · simp [h]
  simp_rw [he]
  rw [sum_comm (s:=Ico 1 X)]
  refine sum_congr rfl fun v hv' => ?_
  rw [mul_sum,← sum_filter]
  have hv1 := hv v hv'
  refine sum_bij (fun n _ => v*n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn0,hn'⟩ := mem_erase.mp hn
    obtain ⟨hn1,_,hn2,hr⟩ := mem_siftSet.mp hn'
    rw [mul_assoc] at hn2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hv1 hn1,(Nat.le_mul_of_pos_left _ hu).trans_lt hn2⟩,
      hn2,dvd_mul_right _ _,by rw [Nat.mul_div_cancel_left _ hv1];omega,
      by rw [Nat.mul_div_cancel_left _ hv1];exact hr⟩
  · exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hv1 hh
  · intro w hw
    obtain ⟨_,hlt,hv',hh,hr⟩ := mem_filter.mp hw
    refine ⟨w/v,mem_erase.mpr ⟨by omega,mem_siftSet.mpr ⟨by omega,?_,?_,hr⟩⟩,Nat.mul_div_cancel' hv'⟩
    · have hh' := (Nat.le_mul_of_pos_left w hu).trans_lt hlt
      exact (Nat.div_le_self w v).trans_lt hh'
    · rw [mul_assoc,Nat.mul_div_cancel' hv'];exact hlt
  · intro n _
    rw [mul_assoc]

lemma triple_unfold {X L : ℕ} {U V : Finset ℕ} (hu : ∀ u ∈ U, 1 ≤ u)
    (hv : ∀ v ∈ V, 1 ≤ v) (α β : ℕ → ℝ) (a : ℕ) :
    triple X L U V α β (wave X a) =
      truncated X U (Ico 1 X) (fun u => (α u:ℂ)) (convolution V β L) a := by
  unfold triple truncated
  refine sum_congr rfl fun u hu' => ?_
  simp only [mul_assoc (α u:ℂ),← mul_sum]
  rw [fold_sift (hu _ hu') hv β (wave X a),mul_sum]
  exact sum_congr rfl fun w _ => by simp only [mul_ite,mul_zero]

def band (U : Finset ℕ) (s : ℕ) := U.filter (fun u => Nat.log 2 u = s)

lemma band_size {U : Finset ℕ} {s u v : ℕ} (hu : u ∈ band U s)
    (hv : v ∈ band U s) (hp : 0 < v) : u ≤ 2*v := by
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  have h2 := Nat.pow_log_le_self 2 hp.ne'
  rw [(mem_filter.mp hu).2,pow_succ',← (mem_filter.mp hv).2] at h1
  exact h1.le.trans (Nat.mul_le_mul_left 2 h2)

lemma truncated_band {X : ℕ} {U : Finset ℕ} (hu : ∀ u ∈ U, u ≤ X) (α β : ℕ → ℂ)
    (a : ℕ) :
    truncated X U (Ico 1 X) α β a =
      ∑ s ∈ dyads X, truncated X (band U s) (Ico 1 X) α β a := by
  symm
  apply sum_fiberwise_of_maps_to
  intro u h
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hu u h)))

lemma truncate_cap {X p : ℕ} (hx : 0 < X) (hp : 2 ≤ p) {U : Finset ℕ}
    (hu : ∀ u ∈ U, p ≤ u) (α β : ℕ → ℂ) (a : ℕ) :
    truncated X U (Ico 1 X) α β a = truncated X U (Icc 1 (X/p)) α β a := by
  unfold truncated
  refine sum_congr rfl fun u hu' => ?_
  have h1 := Nat.div_lt_self hx (show 1 < p from hp)
  symm
  refine sum_subset (fun w hw => mem_Ico.mpr ⟨(mem_Icc.mp hw).1,
    (mem_Icc.mp hw).2.trans_lt h1⟩) ?_
  intro w hw hne
  apply ite_eq_right
  intro h
  exact hne (mem_Icc.mpr ⟨(mem_Ico.mp hw).1,(Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
    (by rw [mul_comm];exact (Nat.mul_le_mul_right w (hu u hu')).trans h.le)⟩)

def shortRange (X u : ℕ) : Prop :=
  (X:ℝ)^((36005:ℝ)/100000) ≤ (u:ℝ) ∧ (u:ℝ) ≤ (X:ℝ)^((42495:ℝ)/100000)

def longRange (X u : ℕ) : Prop :=
  (X:ℝ)^((57505:ℝ)/100000) ≤ (u:ℝ) ∧ (u:ℝ) ≤ (X:ℝ)^((63991:ℝ)/100000)

def ranges (X : ℕ) (U : Finset ℕ) : Prop :=
  (∀ u ∈ U, shortRange X u) ∨ (∀ u ∈ U, longRange X u)

lemma ranges_subset {X : ℕ} (hx : 1 < X) {U : Finset ℕ} (h : ranges X U) {u : ℕ}
    (hu : u ∈ U) : 2 ≤ u ∧ u < X := by
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have h1 : 1 < (u:ℝ) ∧ (u:ℝ) < X := by
    rcases h with h|h <;> obtain ⟨hl,hr⟩ := h u hu
    all_goals
      exact ⟨(Real.one_lt_rpow hx' (by norm_num)).trans_le hl,
        hr.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hx' (by norm_num : _ < (1:ℝ))).trans_eq
          (Real.rpow_one _))⟩
  exact_mod_cast h1

lemma long_complement {X p : ℕ} (hx : 1 < X) (hp : 2 ≤ p) (hp' : p < X)
    (h : longRange X p) (hgap : 2 ≤ (X:ℝ)^((9:ℝ)/100000)) :
    (X:ℝ)^((9:ℝ)/25) ≤ (↑(X/p:ℕ):ℝ) ∧
      (↑(X/p:ℕ):ℝ) ≤ (X:ℝ)^((42495:ℝ)/100000) := by
  have hpR : 0 < (p:ℝ) := by positivity
  have ht : 1 ≤ X/p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by simpa using hp'.le)
  have h0 : (1:ℝ) ≤ ↑(X/p:ℕ) := by exact_mod_cast ht
  have h1 : (X:ℝ) ≤ p * (↑(X/p:ℕ)+1:ℝ) :=
    by exact_mod_cast (Nat.lt_mul_div_succ X (by omega : 0 < p)).le
  have h2 : (p:ℝ) * (↑(X/p:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X p
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*p by positivity)
    calc
      _ ≤ (X:ℝ)^((9:ℝ)/100000) * (X:ℝ)^((63991:ℝ)/100000) * (X:ℝ)^((9:ℝ)/25) := by
        gcongr
        exact h.2
      _ = (X:ℝ) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        norm_num
      _ ≤ _ := by nlinarith
  · apply le_of_mul_le_mul_left _ hpR
    refine h2.trans ?_
    calc
      _ = (X:ℝ)^((57505:ℝ)/100000) * (X:ℝ)^((42495:ℝ)/100000) := by
        rw [← Real.rpow_add (by positivity)];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right h.1 (by positivity)

theorem band_rectangle {X : ℕ} (hx : 1 < X) (hgap : 2 ≤ (X:ℝ)^((9:ℝ)/100000))
    {U : Finset ℕ} (h : ranges X U) {s : ℕ} (hs : (band U s).Nonempty) :
    ∃ p : ℕ, 2 ≤ p ∧ (∀ u ∈ band U s, p ≤ u) ∧
      (Rectangle X (band U s) (Icc 1 (X/p)) ∨ Rectangle X (Icc 1 (X/p)) (band U s)) := by
  let p := (band U s).min' hs
  let m := (band U s).max' hs
  have hp : p ∈ band U s := min'_mem _ _
  have hm : m ∈ band U s := max'_mem _ _
  have hp' := (mem_filter.mp hp).1
  have hm' := (mem_filter.mp hm).1
  obtain ⟨hp2,hpx⟩ := ranges_subset hx h hp'
  have hm2 := (ranges_subset hx h hm').1
  have hv : m ≤ 2*p := band_size hm hp (by omega)
  have hm0 : 1 ≤ m := by omega
  have hi : band U s ⊆ Icc 1 m := by
    intro u hu
    exact mem_Icc.mpr ⟨(by have := (ranges_subset hx h (mem_filter.mp hu).1).1;omega),
      le_max' _ u hu⟩
  have hr : 1 ≤ X/p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by simpa using hpx.le)
  have ha : m*(X/p) ≤ 4*X := by
    calc
      _ ≤ 2*p*(X/p) := Nat.mul_le_mul_right _ hv
      _ ≤ 2*X := by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_div_le X p)
      _ ≤ _ := by omega
  refine ⟨p,hp2,fun u hu => min'_le _ u hu,?_⟩
  rcases h with h | h
  · right
    have hl := h _ hm'
    have h0 : (1:ℝ) ≤ X := by exact_mod_cast hx.le
    exact ⟨⟨X/p,m,hr,(Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)).trans hl.1,
      hl.2,(Nat.mul_comm _ _).le.trans ha,Subset.rfl,hi,fun j hj =>
        (ranges_subset hx (Or.inl h) (mem_filter.mp hj).1).2⟩⟩
  · left
    obtain ⟨h1,h2⟩ := long_complement hx hp2 hpx (h p hp') hgap
    exact ⟨⟨m,X/p,hm0,h1,h2,ha,hi,Subset.rfl,fun j hj =>
      (mem_Icc.mp hj).2.trans_lt (Nat.div_lt_self (by omega) hp2)⟩⟩

section
variable {X : ℕ} {E U : Finset ℕ} {w : ℕ → ℝ} {Y A D : ℝ}

theorem AllBoxes.per_band (hbox : AllBoxes X E w Y) (hx : 1 < X)
    (hgap : 2 ≤ (X:ℝ)^((9:ℝ)/100000)) (h : ranges X U) (hw : ∀ a, 0 ≤ w a) (hy : 0 ≤ Y)
    (hA : 0 < A) (hD : 0 < D) {α β : ℕ → ℂ}
    (ha : ∀ u ∈ U, ‖α u‖ ≤ A) (hb : ∀ j < X, ‖β j‖ ≤ D) (s : ℕ) :
    ∑ a ∈ E, w a * ‖truncated X (band U s) (Ico 1 X) α β a‖ ≤
      A*D*Y*(2*(1+Real.log X)) := by
  have hx0 : 0 < X := by omega
  by_cases hs : (band U s).Nonempty
  · obtain ⟨p,hp,hp',hrect⟩ := band_rectangle hx hgap h hs
    have ha' : ∀ u ∈ band U s, ‖α u‖ ≤ A := fun u hu => ha u (mem_filter.mp hu).1
    have hb' : ∀ j ∈ Icc 1 (X/p), ‖β j‖ ≤ D :=
      fun j hj => hb j ((mem_Icc.mp hj).2.trans_lt (Nat.div_lt_self hx0 hp))
    simp_rw [truncate_cap hx0 hp hp']
    rcases hrect with hrect | hrect
    · exact hbox.truncate hrect hx0 hw hy hA hD ha' hb'
    · simp_rw [truncated_swap X (band U s)]
      rw [mul_comm A D]
      exact hbox.truncate hrect hx0 hw hy hD hA hb' ha'
  · have he := not_nonempty_iff_eq_empty.mp hs
    have hlog := Real.log_nonneg (by exact_mod_cast hx.le : (1:ℝ) ≤ X)
    simp only [he,truncated,sum_empty,norm_zero,mul_zero,sum_const_zero]
    positivity

theorem AllBoxes.hyperbola (hbox : AllBoxes X E w Y) (hx : 1 < X)
    (hgap : 2 ≤ (X:ℝ)^((9:ℝ)/100000)) (h : ranges X U) (hw : ∀ a, 0 ≤ w a) (hy : 0 ≤ Y)
    (hA : 0 < A) (hD : 0 < D) {α β : ℕ → ℂ}
    (ha : ∀ u ∈ U, ‖α u‖ ≤ A) (hb : ∀ j < X, ‖β j‖ ≤ D) :
    ∑ a ∈ E, w a * ‖truncated X U (Ico 1 X) α β a‖ ≤
      (↑(dyads X).card:ℝ) * (A*D*Y*(2*(1+Real.log X))) := by
  have hu : ∀ u ∈ U, u ≤ X := fun u hu => (ranges_subset hx h hu).2.le
  have hh := sum_le_card_nsmul (dyads X)
    (fun s => ∑ a ∈ E, w a * ‖truncated X (band U s) (Ico 1 X) α β a‖)
    _ (fun s _ => hbox.per_band hx hgap h hw hy hA hD ha hb s)
  rw [nsmul_eq_mul,sum_comm] at hh
  apply le_trans _ hh
  refine sum_le_sum fun a _ => ?_
  rw [truncated_band hu, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw _)

def multiBound (X : ℕ) (V : Finset ℕ) (β : ℕ → ℝ) (L : ℕ) (D : ℝ) :=
  ∀ w : ℕ, w < X →
    ∑ v ∈ V.filter (fun v => v ∣ w ∧ 2 ≤ w/v ∧ isRough L (w/v)), |β v| ≤ D

lemma AllBoxes.on_triple (hbox : AllBoxes X E w Y) (hx : 1 < X)
    (hgap : 2 ≤ (X:ℝ)^((9:ℝ)/100000)) (h : ranges X U) (hw : ∀ a, 0 ≤ w a) (hy : 0 ≤ Y)
    {V : Finset ℕ} {z L : ℕ} {α β : ℕ → ℝ} {R : ℝ}
    (T : Trio z U V α β A R) (hD : 0 < D) (hm : multiBound X V β L D) :
    ∑ a ∈ E, w a * triOsc X L U V α β a ≤
      (↑(dyads X).card:ℝ) * (A*D*Y*(2*(1+Real.log X))) := by
  have hA : 0 < A := by have := T.ha; linarith
  have ha : ∀ u ∈ U, ‖(α u:ℂ)‖ ≤ A := by
    intro u hu
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (T.u u hu).2.2
  have hv : ∀ v ∈ V, 1 ≤ v := fun v hv => (T.v v hv).1
  have hu : ∀ u ∈ U, 1 ≤ u := fun u hu => by have := (T.u u hu).1;omega
  simp only [triOsc,triple_unfold hu hv]
  exact hbox.hyperbola hx hgap h hw hy hA hD ha (fun _ hj => convolution_le hm hj)

end

lemma outside_boxes {q m : ℕ} (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q) :
    ∀ᶠ k : ℕ in atTop,
      AllBoxes (q^k) (outside q k (baseWindow q k 1400))
        (W q m k) (2*(↑(q^k:ℕ):ℝ)/(k:ℝ)^4) := by
  filter_upwards [non_smooth_box hf hm hmq 4] with k h
  intro lo hi n h₀ h₁ h₂ h₃ J hj α β ha hb
  exact h lo hi n h₀ h₁ h₂ h₃ J hj α β ha hb _ ((filter_subset _ _).trans sdiff_subset)
    (fun _ hh => (mem_filter.mp hh).2)

lemma outside_loss {q m k : ℕ} (hq : 1 < q) (hk : 1 ≤ k)
    {ε A D : ℝ} (hε : 0 < ε) (ha : 0 < A) (hd : 0 < D)
    (hsize : q*A*D*4*(1+Real.log q)/ε ≤ (k:ℝ)) :
    ((m:ℝ)/q)^k * ((↑(dyads (q^k)).card:ℝ) *
      (A*D*(2*(↑(q^k:ℕ):ℝ)/(k:ℝ)^4)*(2*(1+Real.log (↑(q^k:ℕ):ℝ))))) ≤
      ε*((m:ℝ)^k/k) := by
  have hl := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc : (↑(dyads (q^k)).card:ℝ) ≤ (q:ℝ)*k := by exact_mod_cast count_levels hq hk
  rw [Nat.cast_pow,Real.log_pow]
  have he : 1 + (k:ℝ)*Real.log q ≤ k*(1+Real.log q) := by linarith
  calc
    _ ≤ ((m:ℝ)/q)^k * (((q:ℝ)*k) *
        (A*D*(2*((q:ℝ)^k)/(k:ℝ)^4)*(2*(k*(1+Real.log q))))) := by gcongr
    _ = (q*A*D*4*(1+Real.log q)) * (m:ℝ)^k / (k:ℝ)^2 := by
      rw [div_pow]
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ hε] at hsize
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsize (by positivity))
        (sq_nonneg _)).trans_eq ?_
      field_simp

theorem sifted_triple {C : ℝ} (hc : APControl C) {q m : ℕ} (hf : Fine q m)
    (hm : 2 ≤ m) (hmq : m ≤ q) {ε A D R : ℝ} (hε : 0 < ε) (ha : 1 ≤ A) (hd : 1 ≤ D) :
    ∀ᶠ k : ℕ in atTop,
      let X := q^k
      ∀ z L : ℕ, (X:ℝ)^((1:ℝ)/2500) ≤ (z:ℝ) → z ≤ L →
      ∀ (U V : Finset ℕ) (α β : ℕ → ℝ), Trio z U V α β A R →
      ranges X U → multiBound X V β L D →
      |triReal X L U V α β (discrepancy q m k)| ≤ ε * ((m:ℝ)^k/k) := by
  have hq := hf.base
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  have he : 0 < ε/2 := by positivity
  have hg := polylog (show (0:ℝ)<9/100000 by norm_num) (by norm_num : (0:ℝ)<2) 0
  have hsize := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (q*A*D*4*(1+Real.log q)/(ε/2)))
  filter_upwards [major_reduction hc hf (by omega) hmq (P:=1400) (by decide) he A R,
    outside_boxes hf hm hmq, ht.eventually hg,hsize,ht.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with k hmaj hbox hgap hh hx hk
  intro X z L hz hl U V α β T hu hv
  have ho := hbox.on_triple hx (by simpa using hgap) hu (fun _ => F_nonneg _ _ _ _) (by positivity)
    T (show 0 < D by linarith) hv
  have h := outside_loss (m:=m) hq hk he (by linarith : 0 < A) (by linarith : 0 < D) hh
  exact (hmaj z L hz hl U V α β T).trans
    ((add_le_add le_rfl ((mul_le_mul_of_nonneg_left ho (by positivity)).trans h)).trans_eq (by ring))

theorem typeII_uncoupled_siftSet_le {C : ℝ} (hc : APControl C)
    {q m : ℕ} (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q)
    {ε C_w C_mult C_UV : ℝ} (hε : 0 < ε) (hCw : 1 ≤ C_w) (hCmult : 1 ≤ C_mult) (hCUV : 1 ≤ C_UV) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (z L : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
        ((q ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        z ≤ L →
        ((∀ u ∈ U_set, ((q ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((q ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
         (∀ u ∈ U_set, ((q ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((q ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
        (∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w) →
        (∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w) →
        (∀ m : ℕ, m < q ^ k →
          ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |β_v v| ≤ C_mult) →
        (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (q ^ k) (u * v) L).erase 1,
            α_u u * β_v v * discrepancy q m k (u * v * n)| ≤
          ε * ((m : ℝ) ^ k / (k : ℝ)) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (sifted_triple (R:=C_UV) hc hf hm hmq hε hCw hCmult)
  refine ⟨max 500000 K,le_max_left _ _,?_⟩
  intro k hk z L U V α β hz hl hr hu hv hmult huv hvinv
  have hk' : K ≤ k := (le_max_right _ _).trans hk
  have hx : 1 < q^k := one_lt_pow₀ hf.base (by omega)
  have ht : Trio z U V α β C_w C_UV :=
    ⟨hCw,hCUV,fun u hu' => ⟨(ranges_subset hx hr hu').1,(hu _ hu').2⟩,hv,huv,hvinv⟩
  exact hK k hk' z L hz hl U V α β ht hr hmult

end
end LargeBaseDigits
