import Mathlib

noncomputable section
namespace LC3
open Finset
open scoped Classical

private def ee (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

private lemma ee_add (u v : ℝ) : ee (u+v) = ee u * ee v := by
  unfold ee
  push_cast
  rw [mul_add, Complex.exp_add]

private lemma ee_zero : ee 0 = 1 := by simp [ee]

private lemma ee_conj (u : ℝ) : star (ee u) = ee (-u) := by
  change (starRingEnd ℂ) (ee u) = ee (-u)
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma ee_norm (u : ℝ) : ‖ee u‖ = 1 := by
  rw [ee, Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

private lemma ee_one (u : ℝ) : ee u = 1 ↔ ∃ k : ℤ, u = (k:ℝ) := by
  rw [ee, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    have hi := congrArg Complex.im h
    norm_num [Complex.mul_im,Complex.mul_re] at hi
    exact mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) (by linarith only [hi])
  · rintro ⟨k,rfl⟩
    exact ⟨k, by push_cast; ring⟩

private lemma ee_int (k : ℤ) : ee (k:ℝ) = 1 :=
  (ee_one _).mpr ⟨k,rfl⟩

private lemma ee_pow (u : ℝ) (n : ℕ) : (ee u)^n = ee (u*n) := by
  induction n with
  | zero => simp [ee_zero]
  | succ n ih => rw [pow_succ, ih, ← ee_add]; congr 1; push_cast; ring

private lemma ee_grid (Q : ℕ) (hQ : 0 < Q) (k : ℤ) :
    (∑ j : Fin Q, ee ((k:ℝ)*(j.val:ℝ)/Q)) =
      if (Q:ℤ) ∣ k then (Q:ℂ) else 0 := by
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have h1 : ee ((k:ℝ)/Q) = 1 ↔ (Q:ℤ) ∣ k := by
    rw [ee_one]
    constructor
    · rintro ⟨m,hm⟩
      refine ⟨m,?_⟩
      have he := (div_eq_iff hQr.ne').mp hm
      have hz : (k:ℝ) = (Q:ℝ)*(m:ℝ) := by rwa [mul_comm]
      exact_mod_cast hz
    · rintro ⟨m,rfl⟩
      refine ⟨m,?_⟩
      push_cast
      field_simp
  have hpow : (ee ((k:ℝ)/Q))^Q = 1 := by
    rw [ee_pow,div_mul_cancel₀ _ hQr.ne']
    exact ee_int _
  simp_rw [show ∀ j : ℕ, ee ((k:ℝ)*(j:ℝ)/Q) = ee ((k:ℝ)/Q)^j by
    intro j; rw [ee_pow]; congr 1; ring]
  rw [Fin.sum_univ_eq_sum_range (fun j => ee ((k:ℝ)/Q)^j)]
  by_cases hk : (Q:ℤ) ∣ k
  · rw [ite_eq_left hk,h1.mpr hk]
    simp
  · rw [ite_eq_right hk]
    exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (by rw [hpow,sub_self]))).resolve_right
      (sub_ne_zero.mpr (fun hh => hk (h1.mp hh)))

private def fret {Q : ℕ} (a b : Fin Q) : ℤ :=
  (a.val:ℤ)-b.val

private lemma nat_diff_dvd {Q : ℕ} (a b : Fin Q) :
    (Q:ℤ) ∣ (a.val:ℤ)-b.val ↔ a=b := by
  constructor
  · intro h
    have ha : 0 ≤ (a.val:ℤ) := Int.natCast_nonneg _
    have hb : 0 ≤ (b.val:ℤ) := Int.natCast_nonneg _
    have ha' : (a.val:ℤ) < (Q:ℤ) := by exact_mod_cast a.isLt
    have hb' : (b.val:ℤ) < (Q:ℤ) := by exact_mod_cast b.isLt
    have he := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨by omega,by omega⟩)
    exact Fin.ext (by omega)
  · rintro rfl
    simp

private def gw {Q : ℕ} (w : Fin Q → ℂ) (x : ℝ) : ℂ :=
  ∑ a, w a * ee ((a.val:ℝ)*x)

private lemma gw_expand {Q : ℕ} (w : Fin Q → ℂ) (x : ℝ) :
    ((‖gw w x‖^2:ℝ):ℂ) =
      ∑ a : Fin Q, ∑ b : Fin Q,
        w a * star (w b) * ee (((a.val:ℝ)-(b.val:ℝ))*x) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold gw
  rw [map_sum,sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  change (w a * ee ((a.val:ℝ)*x)) *
      star (w b * ee ((b.val:ℝ)*x)) = _
  rw [star_mul, ee_conj]
  calc
    _ = w a * star (w b) * (ee ((a.val:ℝ)*x) * ee (-((b.val:ℝ)*x))) := by ring
    _ = _ := by rw [← ee_add]; congr 2; ring

private lemma gparse {Q : ℕ} (hQ : 0 < Q) (w : Fin Q → ℂ) (u : ℝ) :
    (∑ j : Fin Q, ‖gw w (u-(j.val:ℝ)/Q)‖^2) = (Q:ℝ) * ∑ a, ‖w a‖^2 := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom (∑ j : Fin Q, ‖gw w (u-(j.val:ℝ)/Q)‖^2) =
    Complex.ofRealHom ((Q:ℝ) * ∑ a, ‖w a‖^2)
  rw [map_sum,map_mul,map_sum,map_natCast]
  change (∑ j : Fin Q, ((‖gw w (u-(j.val:ℝ)/Q)‖^2:ℝ):ℂ)) =
    (Q:ℂ)*∑ a : Fin Q, ((‖w a‖^2:ℝ):ℂ)
  simp_rw [gw_expand]
  rw [mul_sum,sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  calc
    _ = ∑ b : Fin Q, (w a*star (w b)*ee (((a.val:ℝ)-(b.val:ℝ))*u))*
          (∑ j : Fin Q, ee ((fret b a:ℝ)*(j.val:ℝ)/Q)) := by
      refine sum_congr rfl (fun b _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      have ha : ((a.val:ℝ)-(b.val:ℝ))*(u-(j.val:ℝ)/Q) =
          ((a.val:ℝ)-(b.val:ℝ))*u + (fret b a:ℝ)*(j.val:ℝ)/Q := by
        unfold fret
        push_cast
        ring
      rw [ha,ee_add]
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem a (mem_univ a)]
      · rw [ee_grid Q hQ (fret a a)]
        simp only [fret,sub_self,zero_mul,ee_zero,mul_one,dvd_zero,ite_true]
        change w a*(starRingEnd ℂ) (w a)*(Q:ℂ) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      · intro b _ hb
        have hn : ¬ (Q:ℤ) ∣ fret b a := fun h => hb ((nat_diff_dvd b a).mp h)
        rw [ee_grid Q hQ (fret b a), ite_eq_right hn, mul_zero]
private def dft {Q : ℕ} (w : Fin Q → ℂ) (k : ℤ) : ℂ :=
  (∑ j, w j * ee (-(k:ℝ)*(j.val:ℝ)/Q))/(Q:ℂ)

private lemma dft_shift {Q : ℕ} (hQ : 0 < Q) (w : Fin Q → ℂ) (k z : ℤ) :
    dft w (k+z*(Q:ℤ)) = dft w k := by
  have hQr : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold dft
  apply congrArg (fun z : ℂ => z/(Q:ℂ))
  refine sum_congr rfl (fun j _ => ?_)
  have hh : (-((k+z*(Q:ℤ):ℤ):ℝ)*(j.val:ℝ)/Q) =
      -(k:ℝ)*(j.val:ℝ)/Q + ((-z*(j.val:ℤ):ℤ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [hh,ee_add,ee_int,mul_one]

private lemma dft_fin_l1 {Q : ℕ} (hQ : 0 < Q) (w : Fin Q → ℂ)
    (hw : ∀ j, ‖w j‖ ≤ 1) :
    (∑ k : Fin Q, ‖dft w (k.val:ℤ)‖) ≤ Real.sqrt Q := by
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have heq :
      (∑ k : Fin Q, ‖dft w (k.val:ℤ)‖^2) =
      (∑ k : Fin Q, ‖gw w (0-(k.val:ℝ)/Q)‖^2)/(Q:ℝ)^2 := by
    rw [sum_div]
    refine sum_congr rfl (fun k _ => ?_)
    have hh : (∑ j : Fin Q, w j * ee (-((k.val:ℤ):ℝ)*(j.val:ℝ)/Q)) =
        gw w (0-(k.val:ℝ)/Q) := by
      unfold gw
      refine sum_congr rfl (fun j _ => ?_)
      congr 2
      push_cast
      ring
    rw [dft,hh,norm_div,Complex.norm_natCast,div_pow]
  rw [gparse hQ w 0] at heq
  have hsq : (∑ k : Fin Q, ‖dft w (k.val:ℤ)‖^2) ≤ 1 := by
    rw [heq,div_le_iff₀ (sq_pos_of_pos hQr),one_mul,pow_two]
    apply mul_le_mul_of_nonneg_left _ hQr.le
    calc
      (∑ j : Fin Q, ‖w j‖^2) ≤ ∑ _j : Fin Q, (1:ℝ) :=
        sum_le_sum (fun j _ => (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hw j) |>.trans_eq (one_pow 2))
      _ = (Q:ℝ) := by simp
  have hC := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin Q))
    (fun k => ‖dft w (k.val:ℤ)‖) (fun _ => (1:ℝ))
  have hC' : (∑ k : Fin Q, ‖dft w (k.val:ℤ)‖)^2 ≤ (Q:ℝ) := by
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hC
    exact hC.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq hQr.le)
  have hs := Real.sq_sqrt hQr.le
  have h := abs_le_of_sq_le_sq (hC'.trans_eq hs.symm) (Real.sqrt_nonneg _)
  exact (le_abs_self _).trans h

private lemma dft_int_l1 {Q : ℕ} (hQ : 0 < Q) (w : Fin Q → ℂ)
    (hw : ∀ j, ‖w j‖ ≤ 1) :
    (∑ k ∈ Icc (-(Q:ℤ)) (Q:ℤ), ‖dft w k‖) ≤ 3*Real.sqrt Q := by
  let L : Fin 3 × Fin Q → ℤ := fun z => (z.2.val:ℤ)+((z.1.val:ℤ)-1)*(Q:ℤ)
  have hs : Icc (-(Q:ℤ)) (Q:ℤ) ⊆ (univ : Finset (Fin 3 × Fin Q)).image L := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    have hQi : 0 < (Q:ℤ) := by exact_mod_cast hQ
    by_cases h : k < 0
    · have hk0 : 0 ≤ k+(Q:ℤ) := by omega
      have hk1 : (k+(Q:ℤ)).toNat < Q := by omega
      refine mem_image.mpr ⟨(0,⟨(k+(Q:ℤ)).toNat,hk1⟩),mem_univ _,?_⟩
      simp [L,Int.toNat_of_nonneg hk0]
    · by_cases h' : k < (Q:ℤ)
      · have hk1 : k.toNat < Q := by omega
        refine mem_image.mpr ⟨(1,⟨k.toNat,hk1⟩),mem_univ _,?_⟩
        simp [L,Int.toNat_of_nonneg (le_of_not_gt h)]
      · refine mem_image.mpr ⟨(2,⟨0,hQ⟩),mem_univ _,?_⟩
        simp [L]
        omega
  calc
    _ ≤ ∑ k ∈ (univ : Finset (Fin 3 × Fin Q)).image L, ‖dft w k‖ :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ z : Fin 3 × Fin Q, ‖dft w (L z)‖ :=
      sum_image_le_of_nonneg (fun _ _ => norm_nonneg _)
    _ = 3*(∑ k : Fin Q, ‖dft w (k.val:ℤ)‖) := by
      simp [L,dft_shift hQ w,Fintype.sum_prod_type]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dft_fin_l1 hQ w hw) (by norm_num)

private def ff (T : ℕ) (u : ℝ) : ℂ := gw (fun _ : Fin T => (1:ℂ)) u/T

private def gridcode (J T : ℕ) (hJ : 0 < J) (hT : 0 < T)
    (t : Fin J → Fin T) : Fin (J*T) :=
  ⟨∑ i, (t i).val, by
    have h1 : (∑ i : Fin J, (t i).val) ≤ ∑ _i : Fin J, (T-1) :=
      sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (t i).isLt)
    have h2 : (∑ _i : Fin J, (T-1)) = J*(T-1) := by
      simp
    rw [h2] at h1
    exact h1.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hT (by omega)) hJ)⟩

private def gwMass (J T : ℕ) (hJ : 0 < J) (hT : 0 < T) (a : Fin (J*T)) : ℝ :=
  ∑ _t ∈ (univ : Finset (Fin J → Fin T)).filter (fun t => gridcode J T hJ hT t = a),
    (1/(T:ℝ)^J)

private lemma mass_nonneg (J T : ℕ) (hJ : 0 < J) (hT : 0 < T) (a : Fin (J*T)) :
    0 ≤ gwMass J T hJ hT a := by
  unfold gwMass
  positivity

private lemma mass_sum (J T : ℕ) (hJ : 0 < J) (hT : 0 < T) :
    (∑ a, gwMass J T hJ hT a) = 1 := by
  unfold gwMass
  rw [sum_fiberwise]
  have hn : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp [div_eq_mul_inv,hn]

private lemma ee_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [ee_zero]
  | cons i s hi ih => rw [sum_cons,prod_cons,ee_add,ih]

private lemma mass_eval (J T : ℕ) (hJ : 0 < J) (hT : 0 < T) (u : ℝ) :
    (ff T u)^J = gw (fun a => (gwMass J T hJ hT a:ℂ)) u := by
  calc
    _ = ∏ _i : Fin J, ff T u := by simp
    _ = ∑ t : Fin J → Fin T, ∏ i : Fin J, ee (((t i).val:ℝ)*u)/(T:ℂ) := by
      simp only [ff,gw,one_mul,sum_div]
      exact Fintype.prod_sum _
    _ = ∑ t : Fin J → Fin T, (1/(T:ℂ)^J)*ee (((gridcode J T hJ hT t).val:ℝ)*u) := by
      refine sum_congr rfl (fun t _ => ?_)
      rw [prod_div_distrib,← ee_sum,← sum_mul]
      simp only [prod_const,card_univ,Fintype.card_fin,gridcode,Nat.cast_sum]
      ring
    _ = _ := by
      unfold gw gwMass
      push_cast
      simp_rw [sum_mul]
      rw [← sum_fiberwise univ (gridcode J T hJ hT)
        (fun t => (1/(T:ℂ)^J)*ee (((gridcode J T hJ hT t).val:ℝ)*u))]
      refine sum_congr rfl (fun a _ => sum_congr rfl (fun t ht => ?_))
      rw [(mem_filter.mp ht).2]

private lemma ff_energy (J T : ℕ) (hJ : 0 < J) (hT : 0 < T) (u : ℝ) :
    (∑ j : Fin (J*T), ‖ff T (u-(j.val:ℝ)/(J*T:ℕ))‖^2) = (J:ℝ) := by
  have hQ : 0 < J*T := Nat.mul_pos hJ hT
  let w : Fin (J*T) → ℂ := fun j => if j.val < T then 1 else 0
  have hle : T ≤ J*T := by
    exact (one_mul T).ge.trans (Nat.mul_le_mul_right T hJ)
  have hfilter : (range (J*T)).filter (fun i => i < T) = range T := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have hff (x : ℝ) : ff T x = gw w x/(T:ℂ) := by
    unfold ff gw
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => (1:ℂ)*ee ((i:ℝ)*x)),
      Fin.sum_univ_eq_sum_range (fun i => (if i<T then (1:ℂ) else 0)*ee ((i:ℝ)*x))]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter,hfilter]
  simp_rw [hff,norm_div,Complex.norm_natCast,div_pow]
  rw [← sum_div,gparse hQ]
  have hw : (∑ a, ‖w a‖^2) = (T:ℝ) := by
    have he (i : ℕ) : ‖(if i < T then (1:ℂ) else 0)‖^2 = (if i < T then (1:ℝ) else 0) := by
      split <;> simp
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖(if i<T then (1:ℂ) else 0)‖^2)]
    simp_rw [he]
    rw [← sum_filter,hfilter]
    simp
  have hTr : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [hw,Nat.cast_mul]
  field_simp
private lemma ee_dist_sin (x : ℝ) : ‖ee x-1‖ = 2*|Real.sin (Real.pi*x)| := by
  have ha : ee x-1 = (ee (x/2)-ee (-(x/2)))*ee (x/2) := by
    rw [sub_mul,← ee_add,← ee_add]
    rw [show x/2+x/2=x by ring, neg_add_cancel,ee_zero]
  have hb : ee (x/2)-ee (-(x/2)) = ((2*Real.sin (Real.pi*x):ℝ):ℂ)*Complex.I := by
    unfold ee
    have hpos : (2:ℂ)*Real.pi*Complex.I*((x/2:ℝ):ℂ) = ((Real.pi*x:ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    have hneg : (2:ℂ)*Real.pi*Complex.I*((-(x/2):ℝ):ℂ) = ((-(Real.pi*x):ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    rw [hpos,hneg,Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_cos,
      ← Complex.ofReal_sin,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
    push_cast
    ring
  rw [ha,norm_mul,ee_norm,mul_one,hb,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  norm_num

private lemma ee_far (u δ : ℝ) (hf : ∀ m : ℤ, δ ≤ |u-(m:ℝ)|) :
    4*δ ≤ ‖ee u-1‖ := by
  let m : ℤ := ⌊u+1/2⌋
  let y := u-(m:ℝ)
  have h0 : -(1/2:ℝ) ≤ y := by
    dsimp [y,m]
    linarith only [Int.floor_le (u+1/2)]
  have h1 : y ≤ 1/2 := by
    dsimp [y,m]
    linarith only [Int.lt_floor_add_one (u+1/2)]
  have hy : |y| ≤ 1/2 := abs_le.mpr ⟨h0,h1⟩
  have hp0 : 0 ≤ Real.pi*|y| := by positivity
  have hp1 : Real.pi*|y| ≤ Real.pi/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have hsn : 0 ≤ Real.sin (Real.pi*|y|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hp0 (by linarith only [hp1,Real.pi_pos])
  have habs : |Real.sin (Real.pi*y)| = Real.sin (Real.pi*|y|) := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h] at hsn ⊢
      exact abs_of_nonneg hsn
    · rw [abs_of_nonpos h,mul_neg,Real.sin_neg] at hsn ⊢
      exact abs_of_nonpos (neg_nonneg.mp hsn)
  have hs : 2*|y| ≤ Real.sin (Real.pi*|y|) := by
    have hx := Real.mul_le_sin hp0 hp1
    convert hx using 1
    field_simp [Real.pi_ne_zero]
  have he : ee u = ee y := by
    rw [show u=y+(m:ℝ) by dsimp [y]; ring,ee_add,ee_int,mul_one]
  rw [he,ee_dist_sin,habs]
  linarith only [hs,show δ≤|y| from hf m]

private lemma ff_far (T : ℕ) (hT : 0 < T) (u δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ m : ℤ, δ ≤ |u-(m:ℝ)|) : ‖ff T u‖ ≤ 1/((T:ℝ)*δ) := by
  let S := gw (fun _ : Fin T => (1:ℂ)) u
  have hgeom : S*(ee u-1) = (ee u)^T-1 := by
    unfold S gw
    simp only [one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => ee ((j:ℝ)*u))]
    simp_rw [show ∀ j : ℕ, ee ((j:ℝ)*u) = (ee u)^j by intro j; rw [ee_pow,mul_comm]]
    exact geom_sum_mul _ _
  have huv : ‖S‖ * ‖ee u-1‖ ≤ 2 := by
    rw [← norm_mul,hgeom]
    simpa [norm_pow,ee_norm,one_add_one_eq_two] using norm_sub_le ((ee u)^T) (1:ℂ)
  have hb := mul_le_mul_of_nonneg_left (ee_far u δ hf) (norm_nonneg S)
  have hs : ‖S‖*δ ≤ 1 := by linarith only [huv,hb]
  have hTr : 0 < (T:ℝ) := by exact_mod_cast hT
  rw [ff,norm_div,Complex.norm_natCast]
  change ‖S‖/(T:ℝ) ≤ 1/((T:ℝ)*δ)
  apply (le_div_iff₀ (mul_pos hTr hδ)).mpr
  calc ‖S‖/(T:ℝ)*((T:ℝ)*δ) = ‖S‖*δ := by field_simp
       _ ≤ _ := hs

private def coeSide {Q : ℕ} (k : ℤ) : Finset (Fin Q × Fin Q) :=
  univ.filter (fun p => fret p.1 p.2 = k)

private def ac {Q : ℕ} (d : Fin Q → ℝ) (k : ℤ) : ℝ :=
  ∑ p ∈ coeSide k, d p.1*d p.2

private def ddenergy {Q : ℕ} (d : Fin Q → ℝ) : ℝ := ∑ a, (d a)^2

private lemma ac_nonneg {Q : ℕ} (d : Fin Q → ℝ) (hd : ∀ i, 0 ≤ d i) (k : ℤ) :
    0 ≤ ac d k := by
  exact sum_nonneg (fun p _ => mul_nonneg (hd p.1) (hd p.2))

private lemma ac_le {Q : ℕ} (d : Fin Q → ℝ) (hd : ∀ i, 0 ≤ d i) (k : ℤ) :
    ac d k ≤ ddenergy d := by
  have h1 : (∑ p ∈ @coeSide Q k, (d p.1)^2) ≤ ddenergy d := by
    calc
      _ = ∑ a ∈ (coeSide k).image Prod.fst, (d a)^2 := by
        symm
        apply sum_image
        intro p hp q hq h
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        apply Prod.ext h
        apply Fin.ext
        unfold fret at hp' hq'
        rw [h] at hp'
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h2 : (∑ p ∈ @coeSide Q k, (d p.2)^2) ≤ ddenergy d := by
    calc
      _ = ∑ a ∈ (coeSide k).image Prod.snd, (d a)^2 := by
        symm
        apply sum_image
        intro p hp q hq h
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        apply Prod.ext _ h
        apply Fin.ext
        unfold fret at hp' hq'
        rw [h] at hp'
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (ac_nonneg d hd k) (show 0 ≤ ddenergy d by unfold ddenergy; positivity)).mp
  unfold ac
  rw [pow_two (ddenergy d)]
  exact (sum_mul_sq_le_sq_mul_sq (coeSide k) (fun p => d p.1) (fun p => d p.2)).trans
    (mul_le_mul h1 h2 (sum_nonneg (fun _ _ => sq_nonneg _))
      (show 0 ≤ ddenergy d by unfold ddenergy; positivity))

private lemma gw_modes {Q : ℕ} (d : Fin Q → ℝ) (u : ℝ) :
    ((‖gw (fun a => (d a:ℂ)) u‖^2:ℝ):ℂ) =
       ∑ k ∈ Icc (-(Q:ℤ)) (Q:ℤ), (ac d k:ℂ)*ee ((k:ℝ)*u) := by
  rw [gw_expand,← Fintype.sum_prod_type (fun p : Fin Q × Fin Q =>
    (d p.1:ℂ) * star (d p.2:ℂ) * ee (((p.1.val:ℝ)-(p.2.val:ℝ))*u))]
  simp only [show ∀ x : ℝ, star (x:ℂ) = (x:ℂ) from Complex.conj_ofReal]
  have hcast (p : Fin Q × Fin Q) : ((p.1.val:ℝ)-(p.2.val:ℝ)) = (fret p.1 p.2:ℝ) := by
    unfold fret
    push_cast
    rfl
  conv_lhs =>
    arg 2
    ext p
    rw [hcast p]
  rw [← sum_fiberwise_of_maps_to
    (s:=(univ : Finset (Fin Q × Fin Q))) (t:=Icc (-(Q:ℤ)) (Q:ℤ))
    (g:=fun p => fret p.1 p.2) (fun p _ => ?_)
      (fun p => (d p.1:ℂ)*(d p.2:ℂ)*ee ((fret p.1 p.2:ℝ)*u))]
  · refine sum_congr rfl (fun k _ => ?_)
    unfold ac coeSide
    push_cast
    rw [sum_mul]
    refine sum_congr rfl (fun p hp => ?_)
    rw [(mem_filter.mp hp).2]
  · apply mem_Icc.mpr
    unfold fret
    have h1 : (p.1.val:ℤ)<(Q:ℤ) := by exact_mod_cast p.1.isLt
    have h2 : (p.2.val:ℤ)<(Q:ℤ) := by exact_mod_cast p.2.isLt
    omega
theorem grid (T : ℕ) (ht : 1 ≤ T) :
    let Q : ℕ := 200*T
    ∃ K : ℝ → Fin Q → ℝ,
      (∀ u j, 0 ≤ K u j) ∧
      (∀ u, ∑ j, K u j = 1) ∧
      (∀ (u δ : ℝ), 0 < δ →
        (∑ j : Fin Q, if ∀ m : ℤ, δ ≤ |u-(j.val:ℝ)/Q-m| then K u j else 0)
        ≤ 200*(1/(T*δ))^398) ∧
      ∀ w : Fin Q → ℂ, (∀ j, ‖w j‖ ≤ 1) →
      ∃ c : ℤ → ℂ, (∑ k ∈ Icc (-(Q:ℤ)) (Q:ℤ), ‖c k‖) ≤ 3*Real.sqrt Q ∧
        ∀ u : ℝ, (∑ j : Fin Q, (K u j:ℂ)*w j) =
          ∑ k ∈ Icc (-(Q:ℤ)) (Q:ℤ), c k * Complex.exp (2 * Real.pi * Complex.I * k * u) := by
  classical
  let Q := 200*T
  have hT : 0 < T := ht
  have hQ : 0 < Q := by unfold Q; omega
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hQc : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  let d : Fin Q → ℝ := gwMass 200 T (by norm_num) hT
  have hd (a : Fin Q) : 0 ≤ d a := mass_nonneg _ _ _ _ _
  have hds : (∑ a, d a) = 1 := mass_sum _ _ _ _
  let D := ddenergy d
  have hD : 1 ≤ (Q:ℝ)*D := by
    have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin Q)) (fun _ => (1:ℝ)) d
    simp only [one_mul,hds,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    exact hh
  have hD0 : 0 < D := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hQr.le h
    linarith
  have hDc : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0.ne'
  have hDn : (Q:ℝ)*D ≠ 0 := (mul_pos hQr hD0).ne'
  let raw (x : ℝ) := ‖gw (fun a => (d a:ℂ)) x‖^2
  let K (u : ℝ) (j : Fin Q) := raw (u-(j.val:ℝ)/Q)/((Q:ℝ)*D)
  have hraw (x : ℝ) : raw x = ‖ff T x‖^400 := by
    dsimp only [raw]
    rw [← mass_eval 200 T (by norm_num) hT x, norm_pow, ← pow_mul]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro u j
    dsimp only [K,raw]
    positivity
  · intro u
    simp only [K,raw,← sum_div]
    rw [gparse (Q:=Q) hQ (fun a => (d a:ℂ)) u]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact div_self hDn
  · intro u δ hδ
    let E : ℝ := (1/((T:ℝ)*δ))^398
    have hpt (j : Fin Q) :
        (if ∀ m : ℤ, δ ≤ |u-(j.val:ℝ)/Q-m| then K u j else 0) ≤
          E*‖ff T (u-(j.val:ℝ)/Q)‖^2 := by
      by_cases hj : ∀ m : ℤ, δ ≤ |u-(j.val:ℝ)/Q-m|
      · rw [ite_eq_left hj]
        calc
          K u j ≤ raw (u-(j.val:ℝ)/Q) := div_le_self (by unfold raw; positivity) hD
          _ = ‖ff T (u-(j.val:ℝ)/Q)‖^398*‖ff T (u-(j.val:ℝ)/Q)‖^2 := by
            rw [hraw,← pow_add]
          _ ≤ E*‖ff T (u-(j.val:ℝ)/Q)‖^2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (ff_far T hT _ δ hδ hj) 398) (sq_nonneg _)
      · rw [ite_eq_right hj]
        dsimp only [E]
        positivity
    calc
      _ ≤ ∑ j : Fin Q, E*‖ff T (u-(j.val:ℝ)/Q)‖^2 :=
        sum_le_sum (fun j _ => hpt j)
      _ = _ := by
        rw [← mul_sum,ff_energy 200 T (by norm_num) hT u]
        dsimp only [E]
        push_cast
        ring
  · intro w hw
    let c (k : ℤ) : ℂ := ((ac d k/D:ℝ):ℂ)*dft w k
    refine ⟨c,?_,?_⟩
    · have hc (k : ℤ) : ‖c k‖ ≤ ‖dft w k‖ := by
        have h1 : 0 ≤ ac d k / D := div_nonneg (ac_nonneg d hd k) hD0.le
        have h2 : ac d k / D ≤ 1 := (div_le_iff₀ hD0).mpr (by simpa using ac_le d hd k)
        dsimp only [c]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1]
        exact mul_le_of_le_one_left (norm_nonneg _) h2
      exact (sum_le_sum (fun k _ => hc k)).trans (dft_int_l1 hQ w hw)
    · intro u
      have he :
          (∑ j : Fin Q, (K u j:ℂ)*w j) = ∑ k ∈ Icc (-(Q:ℤ)) (Q:ℤ), c k*ee ((k:ℝ)*u) := by
        simp only [K,raw,Complex.ofReal_div,gw_modes,Complex.ofReal_mul,Complex.ofReal_natCast]
        simp_rw [sum_div,sum_mul]
        rw [sum_comm]
        refine sum_congr rfl (fun k _ => ?_)
        calc
          _ = ∑ j : Fin Q, ((ac d k/D:ℝ):ℂ)*ee ((k:ℝ)*u)*
                (w j*ee (-(k:ℝ)*(j.val:ℝ)/Q)/(Q:ℂ)) := by
            refine sum_congr rfl (fun j _ => ?_)
            rw [show (k:ℝ)*(u-(j.val:ℝ)/Q) =
                (k:ℝ)*u+(-(k:ℝ)*(j.val:ℝ)/Q) by ring,ee_add,Complex.ofReal_div]
            field_simp
          _ = _ := by
            rw [← mul_sum,← sum_div]
            unfold c dft
            ring
      simpa only [ee,Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc] using he

end LC3
