import Conjectures.Goldbach.ZwsCentral.Part36

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- BoxHigh.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed SpectralChen.Matrix
open scoped Classical

variable {N h r m n : ℕ} {Z W δ B : ℝ} {f : ℕ → ℝ}

def sample (N h : ℕ) (f : ℕ → ℝ) : Spectrum :=
  window (N*h) ((N-1)/4) (3*N/4) f

theorem sample_eq (hN : 0 < N) (h : ℕ) (f : ℕ → ℝ) (χ : DirichletCharacter ℂ r) :
    sample N h f r χ = ∑ i ∈ center N with i.Coprime h, (f i:ℂ) * χ i := by
  rw [sample,window_eq,interval_center hN,filter_filter]
  simp [Nat.coprime_mul_iff_right,interval]

theorem sample_congr (hN : 0 < N) (h : ℕ) {f g : ℕ → ℝ}
    (he : ∀ m ∈ center N, f m = g m) :
    sample N h f = sample N h g := by
  funext r χ
  rw [sample_eq hN,sample_eq hN]
  exact sum_congr rfl fun i hi => by rw [he i (mem_filter.mp hi).1]

theorem rectangle_conv (x y : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) :
    rectangle x y a i = convolve (single x y) a i := by
  have he : (Ioc x y).filter (fun p => p.Prime ∧ p ∣ i) =
      i.divisors.filter (fun p => p ∈ Ioc x y ∧ p.Prime) := by
    ext p; simp [Nat.mem_divisors,hi]; tauto
  rw [rectangle,he,convolve,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold single
  split <;> simp

theorem sample_single (N h x y : ℕ) :
    sample N h (single x y) =
    window (N*h) (max ((N-1)/4) x) (min (3*N/4) y) primeOne := by
  funext r χ
  have he : Ioc (max ((N-1)/4) x) (min (3*N/4) y) =
      (Ioc ((N-1)/4) (3*N/4)).filter (fun i => i ∈ Ioc x y) := by
    ext i; simp only [mem_filter,mem_Ioc]; omega
  rw [sample,window,window,twisted,twisted,he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Ioc x y <;> simp [hi,single,coeff,primeOne]

theorem cut_le_left (p : Frame N Z W) : cut Z ≤ (N-1)/4 := by
  have hz := p.zpos
  have h₁ : (cut Z:ℝ) ≤ W :=
    (Nat.floor_le (by positivity : 0 ≤ Z^80)).trans
      ((pow_le_pow_right₀ p.zone (by decide : 80 ≤ 500)).trans p.hw)
  have h₂ : W^2 ≤ N := (pow_le_pow_right₀ p.wone (by decide : 2 ≤ 2000)).trans p.room
  have h₃ : 1000 ≤ W := p.hz.trans p.zw
  have h₄ : 4*(cut Z:ℝ)+1 ≤ N := by nlinarith only [h₁,h₂,h₃]
  norm_cast at h₄
  omega

theorem sample_high {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hf : IsBox N δ B f) (hb : B ≤ Z) (hd : Z^80 ≤ (N:ℝ)^δ) :
    blockCost T h (sample N h f) ≤ 16*cap N h Z := by
  have hz := p.zpos
  have hc : 0 ≤ cap N h Z := by unfold cap; positivity
  rcases hf.shape with ⟨x,y,_,_,he⟩|⟨x,y,a,_,_,hx,ha,he⟩
  · rw [sample_congr p.npos h he,sample_single]
    rcases le_total (max ((N-1)/4) x) (min (3*N/4) y) with hu|hu
    · exact prime_cost p ht hh ((cut_le_left p).trans (le_max_left _ _)) hu (by omega)
    · have hh' : window (N*h) (max ((N-1)/4) x) (min (3*N/4) y) primeOne = 0 := by
        funext r χ; simp [window,twisted,Ioc_eq_empty_of_le hu]
      rw [hh',cost_zero]
      positivity
  · have he' : ∀ i ∈ center N, f i = convolve (single x y) a i := fun i hi =>
      (he _ hi).trans (rectangle_conv x y a (center_nonzero hi))
    rw [sample_congr p.npos h he', sample]
    refine le_trans (balanced_cost p (ht.high p) (mem_Icc.mp hh).1 _ _ _
      (by omega) (by omega) ?_ ?_ ?_ ?_) (by linarith only [hc])
    · intro i _ hi
      have h₁ : x < i := (mem_Ioc.mp (of_not_not (fun h => hi
        (by simp [single,h])) : i ∈ Ioc x y)).1
      exact hd.trans (hx.trans (by exact_mod_cast h₁))
    · intro i _
      unfold single
      split <;> simp [p.zone,hz.le]
    · exact fun i hi hv => hd.trans ((ha i hi).2 hv)
    · intro K hk
      refine (sum_le_sum (g:=fun _ => Z^2) ?_).trans_eq (by simp)
      intro i hi
      have hm := mem_Icc.mp hi
      exact pow_le_pow_left₀ (norm_nonneg _) ((coeff_bound _ _ _).trans
        ((ha i (mem_Icc.mpr ⟨hm.1,hm.2.trans hk⟩)).1.trans hb)) 2

end SpectralChen.Boxes
end
end

-- BoxLow.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical




variable {N Q h r x y m n : ℕ} {Z W δ B : ℝ} {f : ℕ → ℝ}

def PrimeBound (N : ℕ) (Z W : ℝ) (χ : DirichletCharacter ℂ r) :=
  ∀ x : ℕ, W ≤ x → x ≤ N →
    ‖∑ p ∈ Icc 1 x with p.Prime, χ p‖ ≤ x/Z^200

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem box_convolve (x y : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) :
    rectangle x y a i = convolve a (single x y) i := by
  rw [rectangle_conv x y a hi,convolve,convolve,
    ← Nat.sum_divisorsAntidiagonal (fun d u => single x y d * a u),
    Nat.sum_divisorsAntidiagonal' (fun d u => single x y d * a u)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem restricted_atom (H x y m n : ℕ) (χ : DirichletCharacter ℂ r) :
    twisted (Ioc m n) (coeff H (single x y)) χ =
    ∑ i ∈ Ioc (max m x) (min n y) with i.Prime ∧ i.Coprime H, χ i := by
  have he : (Ioc (max m x) (min n y)).filter (fun i => i.Prime ∧ i.Coprime H) =
      (Ioc m n).filter (fun i => i ∈ Ioc x y ∧ i.Prime ∧ i.Coprime H) := by
    ext i
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.Coprime H
  · rw [coeff, ite_eq_left hi]
    simp only [and_iff_left hi,single]
    split <;> simp
  · simp [coeff,hi]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem restricted_prime (p : Frame N Z W) (hh : h ∈ Icc 1 N) (χ : DirichletCharacter ℂ r)
    (hc : PrimeBound N Z W χ) (hx : W^3 ≤ x) (hy : y ≤ N) :
    ‖∑ i ∈ Ioc x y with i.Prime ∧ i.Coprime (N*h), χ i‖ ≤ 3*y/Z^200 := by
  have hz := p.zpos
  have hw := p.wpos
  rcases le_total y x with hxy|hxy
  · simp only [Ioc_eq_empty_of_le hxy,filter_empty,sum_empty,norm_zero]; positivity
  have h₁ : W ≤ x := (le_self_pow₀ p.wone (by decide : (3:ℕ) ≠ 0)).trans hx
  have h₂ : W ≤ y := h₁.trans (by exact_mod_cast hxy)
  have hsum : ‖∑ i ∈ Ioc x y with i.Prime, χ i‖ ≤ 2*y/Z^200 := by
    have he : (∑ i ∈ Ioc x y with i.Prime, χ i) =
        (∑ i ∈ Icc 1 y with i.Prime, χ i) - ∑ i ∈ Icc 1 x with i.Prime, χ i := by
      have h₀ (u : ℕ) : Icc 1 u = Ioc 0 u := by ext; simp only [mem_Icc,mem_Ioc]; omega
      simp only [h₀, sum_filter]
      exact eq_sub_of_add_eq (by rw [add_comm, sum_Ioc_consecutive _ (Nat.zero_le _) hxy])
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (hc y h₂ hy)
      (hc x h₁ (hxy.trans hy))).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : y+x ≤ 2*y)) (by positivity)
  have ht : tau (N*h) ≤ W^2 := (tau_mul _ _).trans (by
    rw [sq]
    exact mul_le_mul p.tauN (p.ht h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2) (tau_nonneg _) hw.le)
  have he : (∑ i ∈ Ioc x y with i.Prime ∧ i.Coprime (N*h), χ i) =
      (∑ i ∈ Ioc x y with i.Prime, χ i) -
      ∑ i ∈ (Ioc x y).filter Nat.Prime with ¬i.Coprime (N*h), χ i := by
    rw [← filter_filter, eq_sub_iff_add_eq,sum_filter_add_sum_filter_not]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have he' : ((Ioc x y).filter Nat.Prime).filter (fun i => ¬i.Coprime (N*h)) ⊆
      (N*h).divisors := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    have hp := (mem_filter.mp hi).2
    have hN := p.npos
    have hh' : 0 < h := (mem_Icc.mp hh).1
    exact Nat.mem_divisors.mpr ⟨(hp.dvd_iff_not_coprime).mpr hv,by positivity⟩
  have hh' : W^2*Z^200 ≤ y := by
    calc
      _ ≤ W^2*W := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ p.zone (by decide : 200 ≤ 500)).trans p.hw) (sq_nonneg _)
      _ = W^3 := by ring
      _ ≤ _ := hx.trans (by exact_mod_cast hxy)
  have hs : ‖∑ i ∈ (Ioc x y).filter Nat.Prime with ¬i.Coprime (N*h), χ i‖ ≤ y/Z^200 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun (i : ℕ) _ => χ.norm_le_one i)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact ((Nat.cast_le.mpr (card_le_card he')).trans ht).trans ((le_div_iff₀ (by positivity)).mpr hh')
  exact (add_le_add hsum hs).trans_eq (by ring)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem large_endpoint (p : Frame N Z W) : W^3 ≤ (((N-1)/4:ℕ):ℝ) := by
  have h₁ := (pow_le_pow_right₀ p.wone (by decide : 4 ≤ 2000)).trans p.room
  have h₂ : 1000 ≤ W := p.hz.trans p.zw
  have h₃ : 1 ≤ W^3 := one_le_pow₀ p.wone
  have h₄ : N ≤ ((N-1)/4)*4+4 := by omega
  have h₅ : (N:ℝ) ≤ (((N-1)/4:ℕ):ℝ)*4+4 := by exact_mod_cast h₄
  nlinarith only [h₁,h₂,h₃,h₅,mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ W^3)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem sample_low (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (χ : DirichletCharacter ℂ r) (hc : PrimeBound N Z W χ)
    (hf : IsBox N δ B f) (hb : B ≤ Z) (hd : W^4 ≤ (N:ℝ)^δ) :
    ‖sample N h f r χ‖ ≤ 3*N/Z^198 := by
  have hz := p.zpos
  have hw := p.wpos
  rcases hf.shape with ⟨x,y,_,hy,he⟩|⟨x,y,a,_,hy,hx,ha,he⟩
  · rw [sample_congr p.npos h he, sample,window]
    rw [restricted_atom]
    refine (restricted_prime p hh χ hc ((large_endpoint p).trans (by
      exact_mod_cast le_max_left ((N-1)/4) x)) ((min_le_right _ y).trans hy)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((min_le_right _ y).trans hy)) (by norm_num))
      (by positivity) (pow_le_pow_right₀ p.zone (by decide))
  · have he' : ∀ i ∈ center N, f i = convolve a (single x y) i := fun i hi =>
      (he _ hi).trans (box_convolve x y a (center_nonzero hi))
    have h₁ : W^3 ≤ (x:ℝ) := by
      have ht : 1000 ≤ W := p.hz.trans p.zw
      nlinarith only [hd,hx,one_le_pow₀ (n:=3) p.wone,
        mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ W^3)]
    rw [sample_congr p.npos h he',sample,window_convolution _ _ _ (show 3*N/4 ≤ N by omega)]
    unfold prodSum productWindow
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ Icc 1 N, (3*N/Z^199) * (d:ℝ)⁻¹ := by
        refine sum_le_sum fun d hd => ?_
        rw [norm_mul,norm_mul,restricted_atom]
        have hu := ((coeff_bound (N*h) a d).trans (ha d hd).1).trans hb
        have hmin : (min (3*N/4/d) y:ℕ) ≤ N/d :=
          (min_le_left _ _).trans (Nat.div_le_div_right (by omega))
        refine (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
          (χ.norm_le_one _)).trans hu) (restricted_prime p hh χ hc (h₁.trans
          (by exact_mod_cast le_max_right _ _)) ((min_le_right _ y).trans hy))
          (norm_nonneg _) hz.le).trans ?_
        have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
        have hle : ((min (3*N/4/d) y:ℕ):ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ hpos).mpr
          (by exact_mod_cast (Nat.mul_le_mul_right d hmin).trans (Nat.div_mul_le_self N d))
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 3))
          (by positivity : 0 ≤ Z^200)) hz.le).trans_eq ?_
        field_simp
      _ ≤ _ := by
        have hL : (∑ d ∈ Icc 1 N, (d:ℝ)⁻¹) ≤ Z := by
          simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
            using (harmonic_le_one_add_log N).trans p.log_one
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left hL (by positivity :
          0 ≤ 3*N/Z^199)).trans_eq (by field_simp)

end SpectralChen.Boxes
end
end

-- BoxOmitted.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical

variable {N h r : ℕ} {Z W δ B : ℝ} {f : ℕ → ℝ}

def omitted (N h : ℕ) (f : ℕ → ℝ) :=
  (center N).filter fun i => ¬ i.Coprime h ∧ f i ≠ 0

theorem omitted_card (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (hf : IsBox N δ B f) (hd : W^4 ≤ (N:ℝ)^δ) :
    ((omitted N h f).card:ℝ) ≤ W*(N/W^4) := by
  have hw := p.wpos
  let D := h.divisors.filter fun d : ℕ => W^4 ≤ (d:ℝ)
  let A (d : ℕ) := (Ioc 0 N).filter (d ∣ ·)
  have hs : omitted N h f ⊆ D.biUnion A := by
    intro i hi
    obtain ⟨hm,hc,hv⟩ := mem_filter.mp hi
    obtain ⟨d,hp,hdi,hdh⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hh' := (mem_Icc.mp hh).1
    have hh₁ : d ∈ D := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdh,by omega⟩,hd.trans (hf.rough i hm hv d hp hdi)⟩
    obtain ⟨h₁,h₂,_⟩ := mem_center.mp hm
    exact mem_biUnion.mpr ⟨d,hh₁,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h₁.le⟩,hdi⟩⟩
  have hc : (D.card:ℝ) ≤ W := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (p.ht h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2)
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_biUnion_le))).trans ?_
  rw [Nat.cast_sum]
  refine le_trans (b:=∑ _ ∈ D, (N:ℝ)/W^4) ?_ ?_
  · refine sum_le_sum fun d hd => ?_
    unfold A
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left (mem_filter.mp hd).2 (by positivity)).trans
      (by exact_mod_cast Nat.div_mul_le_self N d)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem omitted_norm (p : Frame N Z W) (hh : h ∈ Icc 1 N) (χ : DirichletCharacter ℂ r)
    (hf : IsBox N δ B f) (hb : B ≤ Z) (hd : W^4 ≤ (N:ℝ)^δ) :
    ‖sample N h f r χ - sample N 1 f r χ‖ ≤ N/Z^198 := by
  have hw := p.wpos
  have hz := p.zpos
  rw [norm_sub_rev, sample_eq p.npos, sample_eq p.npos]
  have he : (center N).filter (fun i => i.Coprime 1) = center N := by simp
  rw [he, ← sum_filter_add_sum_filter_not (center N) (fun i => i.Coprime h), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ center N with ¬ i.Coprime h, if f i ≠ 0 then W else 0 := by
      refine sum_le_sum fun i hi => ?_
      by_cases hi' : f i ≠ 0
      · rw [ite_eq_left hi',norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
          (((hf.bounded i (mem_filter.mp hi).1).trans hb).trans p.zw)
      · simp [not_not.mp hi']
    _ ≤ _ := by
      rw [← sum_filter, filter_filter, sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (omitted_card p hh hf hd) hw.le).trans ?_
      calc
        _ = N/W^2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (((pow_le_pow_right₀ p.zone (by decide : 198 ≤ 500)).trans p.hw).trans
            (le_self_pow₀ p.wone (by decide)))

end SpectralChen.Boxes
end
end

-- BoxMain.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter
open scoped Classical ComplexConjugate

variable {N Q q r : ℕ}

def phaseSum (N h : ℕ) (f : ℕ → ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  conj (χ N) * sample N h f r χ

def selected (S : Star N Q) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  r = 1 ∨ (⟨r,χ⟩ : PrimitiveIndex) = ⟨S.r,S.ξ⟩

def mainTerm (S : Star N Q) (f : ℕ → ℝ) (r : ℕ) (χ : DirichletCharacter ℂ r) :=
  if selected S r χ then phaseSum N 1 f r χ else 0

def primitiveTotal (q : ℕ) (G : Spectrum) :=
  ∑ r ∈ q.divisors.attach, ∑ ξ ∈ primitiveChars r.val, G r.val ξ

theorem Star.above (S : Star N Q) (hN : 0 < N) : 1 < S.r := by
  rcases S.valid with h|h
  · omega
  · exact h.1

theorem Star.active (S : Star N Q) (hq : 0 < q) (hq' : q ≤ N) (hr : S.r ∣ q) :
    1 < S.r ∧ S.r ≤ Q ∧ S.ξ.IsPrimitive := by
  have := Nat.le_of_dvd hq hr
  exact S.valid.resolve_left (by omega)

theorem primitive_total_point (q s : ℕ) (χ : DirichletCharacter ℂ s) (z : ℂ) :
    primitiveTotal q
      (fun r ξ => if (⟨r,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩ then z else 0) =
      if s ∈ q.divisors ∧ χ.IsPrimitive then z else 0 := by
  unfold primitiveTotal
  by_cases hs : s ∈ q.divisors
  · let i : {r // r ∈ q.divisors} := ⟨s,hs⟩
    rw [sum_eq_single_of_mem i (mem_attach _ _)]
    · change (∑ ξ ∈ primitiveChars s, if (⟨s,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩ then z else 0) = _
      have he (ξ : DirichletCharacter ℂ s) :
          ((⟨s,ξ⟩ : PrimitiveIndex) = ⟨s,χ⟩) ↔ ξ = χ := by simp
      simp only [he, sum_ite_eq', primitiveChars,mem_filter,mem_univ,true_and,hs]
    · intro j _ hji
      refine sum_eq_zero fun ξ _ => ite_eq_right (fun he => hji ?_)
      exact Subtype.ext (congrArg Sigma.fst he)
  · rw [ite_eq_right (fun h => hs h.1)]
    refine sum_eq_zero fun j _ => sum_eq_zero fun ξ _ => ite_eq_right (fun he => hs ?_)
    have he' : j.val = s := congrArg Sigma.fst he
    rw [← he']; exact j.property

theorem principal_value (hN : 0 < N) (f : ℕ → ℝ) :
    phaseSum N 1 f 1 (1 : DirichletCharacter ℂ 1) =
      ((∑ i ∈ center N, f i : ℝ):ℂ) := by
  have h (i : ℕ) : (1 : DirichletCharacter ℂ 1) i = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _))
  simp [phaseSum,sample_eq hN,h]

theorem phase_eq (N : ℕ) (f : ℕ → ℝ) {a b : PrimitiveIndex} (h : a = b) :
    phaseSum N 1 f a.1 a.2 = phaseSum N 1 f b.1 b.2 := by rw [h]
theorem main_total (hN : 0 < N) (hq : 0 < q) (hq' : q ≤ N)
    (S : Star N Q) (f : ℕ → ℝ) :
    primitiveTotal q (mainTerm S f) =
      ((∑ i ∈ center N, f i : ℝ):ℂ) +
        if S.r ∣ q then phaseSum N 1 f S.r S.ξ else 0 := by
  let ι : PrimitiveIndex := ⟨1,1⟩
  let σ : PrimitiveIndex := ⟨S.r,S.ξ⟩
  have he (r : ℕ) (χ : DirichletCharacter ℂ r) :
      mainTerm S f r χ =
        (if (⟨r,χ⟩ : PrimitiveIndex) = ι then phaseSum N 1 f 1 1 else 0) +
        (if (⟨r,χ⟩ : PrimitiveIndex) = σ then phaseSum N 1 f S.r S.ξ else 0) := by
    have hn := S.above hN
    by_cases hr : r = 1
    · subst r
      have hχ := level_one' χ rfl
      have hd : ι ≠ σ := fun hh => hn.ne (congrArg Sigma.fst hh)
      subst χ
      rw [mainTerm,ite_eq_left (show selected S 1 1 from Or.inl rfl), ite_eq_left (show (⟨1,1⟩ : PrimitiveIndex) = ι from rfl),ite_eq_right (show (⟨1,1⟩ : PrimitiveIndex) ≠ σ from hd), add_zero]
    have h₁ : (⟨r,χ⟩ : PrimitiveIndex) ≠ ι := fun hh => hr (congrArg Sigma.fst hh)
    rw [ite_eq_right h₁,zero_add,mainTerm]
    by_cases hh : (⟨r,χ⟩ : PrimitiveIndex) = σ
    · rw [ite_eq_left (show selected S r χ from Or.inr hh),ite_eq_left hh]
      have hz := phase_eq N f hh
      change phaseSum N 1 f r χ = phaseSum N 1 f S.r S.ξ at hz
      exact hz
    · rw [ite_eq_right (fun h => hh (h.resolve_left hr)),ite_eq_right hh]
  unfold primitiveTotal
  simp_rw [he,sum_add_distrib]
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive := conductor_one
  have ha := primitive_total_point q 1 1 (phaseSum N 1 f 1 1)
  have hb := primitive_total_point q S.r S.ξ (phaseSum N 1 f S.r S.ξ)
  unfold primitiveTotal at ha hb
  unfold ι σ
  rw [ha,hb,ite_eq_left (And.intro (Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩) hp),
    principal_value hN]
  by_cases hd : S.r ∣ q
  · rw [ite_eq_left hd,ite_eq_left (And.intro (Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩)
      (S.active hq hq' hd).2.2)]
  · rw [ite_eq_right hd,ite_eq_right (fun h => hd (Nat.dvd_of_mem_divisors h.1))]

theorem whole_orthogonal [NeZero q] (hN : 0 < N) (hq : q.Coprime N) (f : ℕ → ℝ) :
    (((∑ i ∈ center N, if q ∣ N-i then f i else 0):ℝ):ℂ) * q.totient =
    primitiveTotal q (fun r χ => phaseSum N (q/r) f r χ) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hq.symm
  have he (i : ℕ) (hi : i ∈ center N) : (N:ZMod q) = (i:ZMod q) ↔ q ∣ N-i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (mem_center.mp hi).1.le,sub_eq_zero]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, conj (χ N) *
          ∑ i ∈ center N, (f i:ℂ) * χ i := by
      simp only [mul_sum]
      rw [sum_comm,Complex.ofReal_sum,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have h (χ : DirichletCharacter ℂ q) :
          conj (χ N) * ((f i:ℂ) * χ i) = f i * (conj (χ N) * χ i) := mul_left_comm _ _ _
      simp_rw [h]
      rw [← mul_sum,char_delta hu]
      by_cases hv : q ∣ N-i
      · rw [ite_eq_left hv,ite_eq_left ((he i hi).mpr hv)]
      · rw [ite_eq_right hv,ite_eq_right (mt (he i hi).mp hv)]; simp
    _ = _ := by
      rw [conductor_sum,primitiveTotal]
      refine sum_congr rfl fun r _ => sum_congr rfl fun χ _ => ?_
      have hd := Nat.dvd_of_mem_divisors r.property
      have ht : q = r.val*(q/r.val) := (Nat.mul_div_cancel' hd).symm
      have hc := hq.symm.of_dvd_right (Nat.div_dvd_of_dvd hd)
      rw [phaseSum,sample_eq hN,induced_nat χ ht,ite_eq_left hc,sum_filter]
      apply congrArg (fun z : ℂ => conj (χ N) * z)
      refine sum_congr rfl fun i _ => ?_
      rw [induced_nat χ ht,mul_ite,mul_zero]

def defect (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) : Spectrum :=
  fun r χ => phaseSum N (q/r) f r χ - mainTerm S f r χ

theorem residual_bound (hN : 1 < N) (hq : q ∈ moduli N) (S : Star N Q) (f : ℕ → ℝ) :
    |residual S f q| ≤ ‖primitiveTotal q (defect S f q)‖ / q.totient := by
  obtain ⟨⟨hp,ht⟩,hc,_⟩ := (show (1 ≤ q ∧ q ≤ N) ∧ q.Coprime N ∧ _ from
    ⟨mem_Icc.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩)
  have hn : 0 < N := by omega
  let _ : NeZero q := ⟨(show 0 < q from hp).ne'⟩
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume; positivity
  have hq' : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have he : primitiveTotal q (defect S f q) =
      primitiveTotal q (fun r χ => phaseSum N (q/r) f r χ) - primitiveTotal q (mainTerm S f) := by
    simp only [primitiveTotal,defect,sum_sub_distrib]
  rw [le_div_iff₀ hq', ← abs_of_pos hq', ← abs_mul]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [he,← whole_orthogonal hn hc,main_total hn hp ht,residual,
    sub_mul, div_mul_cancel₀ _ hq'.ne', Complex.sub_re,Complex.add_re,Complex.mul_re]
  by_cases hd : S.r ∣ q <;>
    simp [hd,phaseSum,sample_eq hn,amplitude,mul_div_cancel₀ _ hv.ne']

end SpectralChen.Boxes
end
end

-- BoxInputs.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter LargeSieve SpectralChen.Matrix
open scoped Classical ComplexConjugate

variable {N Q q r : ℕ} {δ B Z W : ℝ} {S : Star N Q} {f : ℕ → ℝ}

structure Inputs (N Q : ℕ) (Z W δ B : ℝ) (S : Star N Q) : Prop extends Frame N Z W where
  hq : Q = ⌊Z^40⌋₊
  hb : B ≤ Z
  hd : W^4 ≤ (N:ℝ)^δ
  hs : ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), 1 < r → r ≤ Q →
    χ.IsPrimitive → ¬selected S r χ → PrimeBound N Z W χ

theorem uniform_inputs (h : SmallInput) {D : ℕ} (hD : 10 ≤ D) {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ S : ∀ N, Star N (cutoff (D*40) N), Tendsto (fun N => (S N).r) atTop atTop ∧
    ∀ᶠ N : ℕ in atTop,
      Inputs N (cutoff (D*40) N) ((log N)^D) ((N:ℝ)^(powerIndex δ)) δ B (S N) := by
  obtain ⟨S,ht,hS⟩ := h (D*40) (D*200) _ (power_pos hd)
  refine ⟨S,ht,?_⟩
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_pow₀
    (by omega : D ≠ 0)
  filter_upwards [hS,frame_eventually hd D hD,hl.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 1] with N hn p hb hN
  refine ⟨p,?_,hb,?_,?_⟩
  · rw [cutoff,pow_mul]
  · rw [← rpow_natCast _ 4,← rpow_mul (by positivity)]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    unfold powerIndex
    push_cast
    linarith [min_le_left (δ/2000) Mixed.exponent]
  · intro r _ χ hr hr' hc hne
    have hx := hn r χ hr hr' hc (fun he => hne (Or.inr he))
    unfold PrimeBound
    simpa only [pow_mul] using hx

theorem low_defect (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f)
    (hq : q ∈ moduli N) (hr : r ∈ q.divisors) (hQ : r ≤ Q)
    (χ : DirichletCharacter ℂ r) (hχ : χ ∈ primitiveChars r) :
    ‖defect S f q r χ‖ ≤ 3*N/Z^198 := by
  have hv := p.toFrame
  have hp := (mem_Icc.mp (mem_filter.mp hq).1)
  have hr' := Nat.pos_of_mem_divisors hr
  have hl : q/r ∈ Icc 1 N :=
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp.1 (Nat.dvd_of_mem_divisors hr)) hr',
      (Nat.div_le_self _ _).trans hp.2⟩
  let _ : NeZero r := ⟨hr'.ne'⟩
  unfold defect mainTerm phaseSum
  by_cases hs : selected S r χ
  · rw [ite_eq_left hs, ← mul_sub, norm_mul,RCLike.norm_conj]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    refine (omitted_norm hv hl χ hf p.hb p.hd).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
  · rw [ite_eq_right hs,sub_zero,norm_mul,RCLike.norm_conj]
    have ht : 1 < r := by
      have : r ≠ 1 := fun hh => hs (Or.inl hh)
      omega
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (sample_low hv hl χ (p.hs r χ ht hQ (mem_filter.mp hχ).2 hs) hf p.hb p.hd)

end SpectralChen.Boxes
end
end

-- BoxAggregate.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter Mixed
open scoped Classical ComplexConjugate

variable {N Q q : ℕ} {δ B Z W : ℝ} {S : Star N Q} {f : ℕ → ℝ}

def highCost (N Q q : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ q.divisors.attach with Q < r.val,
    (∑ ξ ∈ primitiveChars r.val, ‖sample N (q/r.val) f r.val ξ‖) / q.totient

def lowCost (S : Star N Q) (q : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ q.divisors.attach with ¬Q < r.val,
    (∑ ξ ∈ primitiveChars r.val, ‖defect S f q r.val ξ‖) / q.totient

theorem split_cost (p : Inputs N Q Z W δ B S) (hq : q ∈ moduli N) (f : ℕ → ℝ) :
    |residual S f q| ≤ highCost N Q q f + lowCost S q f := by
  have hn : 1 < N := (by have := p.hn; omega)
  have hp := mem_Icc.mp (mem_filter.mp hq).1
  have ht : 1 ≤ Q := by
    rw [p.hq]
    exact Nat.le_floor (by simpa using one_le_pow₀ p.toFrame.zone (n:=40))
  refine (residual_bound hn hq S f).trans ?_
  rw [primitiveTotal]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_div, ← sum_filter_add_sum_filter_not _ (fun r => Q < r.val)]
  refine add_le_add (sum_le_sum ?_) (sum_le_sum fun r _ =>
    div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity))
  intro r hr
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro χ _
  have h₁ := (mem_filter.mp hr).2
  have hs : ¬selected S r.val χ := by
    rintro (h|h)
    · omega
    · have he : r.val = S.r := congrArg Sigma.fst h
      have hd := Nat.dvd_of_mem_divisors r.property
      rw [he] at hd
      exact h₁.not_ge (he.le.trans (S.active hp.1 hp.2 hd).2.1)
  rw [defect,mainTerm,ite_eq_right hs,sub_zero,phaseSum,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem low_total (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, lowCost S q f) ≤ 3*N/Z^117 := by
  have hz := p.toFrame.zpos
  have ht : (Q:ℝ) ≤ Z^40 := by rw [p.hq]; exact Nat.floor_le (by positivity)
  have hm : moduli N ⊆ Icc 1 N := filter_subset _ _
  calc
    _ ≤ ∑ q ∈ moduli N, 1/(q.totient:ℝ) * (3*N/Z^118) := by
      refine sum_le_sum fun q hq => ?_
      let T := q.divisors.attach.filter (fun r => ¬Q < r.val)
      have hc : (T.card:ℝ) ≤ Z^40 := by
        rw [← card_image_of_injective T Subtype.val_injective]
        refine card_real _ (by positivity) fun i hi => ?_
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
        exact ⟨Nat.pos_of_mem_divisors r.property,(Nat.cast_le.mpr
          (le_of_not_gt (mem_filter.mp hr).2)).trans ht⟩
      rw [lowCost, ← sum_div, one_div,inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        _ ≤ ∑ _ ∈ T, Z^40*(3*N/Z^198) := by
          refine sum_le_sum fun r hr => ?_
          have hQ := le_of_not_gt (mem_filter.mp hr).2
          let _ : NeZero r.val := ⟨(Nat.pos_of_mem_divisors r.property).ne'⟩
          have hχ : (primitiveChars r.val).card ≤ r.val.totient := by
            refine (card_le_univ _).trans_eq ?_
            rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
          refine (sum_le_sum fun χ h => low_defect p hf hq r.property hQ χ h).trans ?_
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
            (hχ.trans ((Nat.totient_le _).trans hQ))).trans ht) (by positivity)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hc (by positivity :
            0 ≤ Z^40*(3*N/Z^198))).trans_eq (by field_simp)
    _ ≤ _ := by
      rw [← sum_mul]
      have h1 := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => 1/(q.totient:ℝ))
        hm (by intros; positivity)).trans p.toFrame.harmonic
      exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3*N/Z^118)).trans_eq
        (by field_simp)

def active (N Q : ℕ) : Finset Occurrence :=
  (moduli N).sigma (fun q => q.divisors.attach.filter (fun r => Q < r.val))

def highSet (N Q : ℕ) := (active N Q).image fun x => (separate x).2

theorem active_bound (p : Inputs N Q Z W δ B S) {x : Occurrence} (hx : x ∈ active N Q) :
    (separate x).1 ∈ Icc 1 N ∧ ((separate x).2:ℕ) ≤ N ∧
    Z^40 ≤ ((separate x).2:ℕ) ∧ W^80*(((separate x).2:ℕ):ℝ)^2 ≤ N := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have he := Nat.dvd_of_mem_divisors x.2.property
  have h₃ := Nat.le_of_dvd h₁ he
  refine ⟨mem_Icc.mpr ⟨Nat.div_pos h₃ (separate x).2.pos,
    (Nat.div_le_self _ _).trans h₂⟩,h₃.trans h₂,?_,?_⟩
  · have h := (mem_filter.mp hr).2
    rw [p.hq] at h
    exact le_of_lt (Nat.lt_of_floor_lt h)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr h₃) 2) (by positivity)).trans (p.hR _ hq)

theorem high_total (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, highCost N Q q f) ≤ 5120*N/Z^34 := by
  have hz := p.toFrame.zpos
  let G (z : ℕ × ℕ+) :=
    (∑ χ ∈ primitiveChars (z.2:ℕ), ‖sample N z.1 f z.2 χ‖) / (z.1*(z.2:ℕ)).totient
  have hr : Sharp N Z W (highSet N Q) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (active_bound p hx).2
  have hd : Z^80 ≤ (N:ℝ)^δ :=
    (pow_le_pow_right₀ p.toFrame.zone (by decide : 80 ≤ 500)).trans
      (p.hw.trans ((le_self_pow₀ p.toFrame.wone (by decide : (4:ℕ) ≠ 0)).trans p.hd))
  calc
    _ = ∑ x ∈ active N Q, G (separate x) := by
      rw [active,sum_sigma]
      refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
      unfold G
      rw [separate_mul]
      rfl
    _ ≤ ∑ z ∈ Icc 1 N ×ˢ highSet N Q, G z := by
      apply sum_le_sum_of_injOn separate separate_injective.injOn
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨(active_bound p hx).1,mem_image_of_mem _ hx⟩
      · exact fun _ _ => le_rfl
      · intro z _ _
        unfold G
        positivity
    _ ≤ ∑ h ∈ Icc 1 N, 16 * cap N h Z := by
      rw [sum_product]
      exact sum_le_sum fun h hh => sample_high p.toFrame hr hh hf p.hb hd
    _ ≤ _ := by
      simp only [cap,← mul_sum,← sum_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p.toFrame.harmonic
        (by positivity : 0 ≤ 320*Z^5*N/Z^40)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
      field_simp
      ring

theorem raw_error (p : Inputs N Q Z W δ B S) (hf : IsBox N δ B f) :
    (∑ q ∈ moduli N, |residual S f q|) ≤ N/Z^30 := by
  have hp := p.toFrame
  have hz := hp.zpos
  refine (sum_le_sum fun q hq => split_cost p hq f).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (high_total p hf) (low_total p hf)).trans ?_
  have ht : 5123 ≤ Z^4 :=
    (by nlinarith only [hp.hz] : 5123 ≤ Z^2).trans (pow_le_pow_right₀ hp.zone (by decide))
  calc
    _ ≤ 5120*N/Z^34 + 3*N/Z^34 := by
      gcongr
      · exact hp.zone
      · norm_num
    _ = 5123*N/Z^34 := by ring
    _ ≤ Z^4*N/Z^34 := by gcongr
    _ = _ := by field_simp

end SpectralChen.Boxes
end
end
