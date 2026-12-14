import Conjectures.Goldbach.ZwsSpectral.BoxDataGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- BoxBilinear.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed
open scoped Classical

variable {N h : ℕ} {Z W : ℝ} {a b : ℕ → ℂ} {x y : ℕ → ℕ} {S₀ : Finset ℕ}

def prodSum (a b : ℕ → ℂ) (x y : ℕ → ℕ) (s : Finset ℕ) := productWindow s a b x y

theorem box_block (p : Frame N Z W) (hh : 0 < h)
    (hmix : ∀ i ∈ S₀, (1 ≤ i ∧ i ≤ N) ∧ Z^80 ≤ i ∧ Z^80*i ≤ N ∧ x i ≤ y i ∧ i*y i ≤ N)
    (ha : ∀ i ∈ S₀, ‖a i‖ ≤ Z) (hb : ∀ K ≤ N, charge (Icc 1 K) b ≤ K*Z^2)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    {S : Finset ℕ} (hs : S ⊆ S₀) {L : ℕ} (hl : 0 < L)
    (hS : ∀ d ∈ S, L ≤ d ∧ d ≤ 2*L) :
    blockCost T h (prodSum a b x y S) ≤ 1/(h.totient:ℝ) * (320*Z^3*N/Z^40) := by
  have hz := p.zpos
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he, blockCost, prodSum, productWindow]
    positivity
  obtain ⟨d,hd⟩ := he
  have h₁ := hmix d (hs hd)
  have h₂ := (hS _ hd).1
  have h₃ := (hS _ hd).2
  have h₄ := h₂.trans h₁.1.2
  have h₅ := h₁.2.1
  have h₆ := h₁.2.2.1
  let K := N/L
  have hK : 0 < K := Nat.div_pos h₄ hl
  have hkn : K ≤ N := Nat.div_le_self _ _
  have hprod : (L:ℝ)*K ≤ N := by exact_mod_cast Nat.mul_div_le N L
  have hM : Z^80*((2*L:ℕ):ℝ) ≤ 2*N := by
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul
      (le_refl (Z^80)) (Nat.cast_le.mpr h₂)
      (by positivity) (by positivity)).trans h₆) (by positivity)
  have hu : Z^80*K ≤ 2*N := by
    have hau : Z^80 ≤ 2*(L:ℝ) := h₅.trans (by exact_mod_cast h₃)
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg K)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2))
  have hm : ∀ d ∈ S, x d ≤ y d ∧ y d ≤ K := by
    intro j hj
    have hj' := (hS j hj).1
    obtain ⟨he,ht⟩ := (hmix j (hs hj)).2.2.2
    refine ⟨he,(Nat.le_div_iff_mul_le hl).mpr ?_⟩
    exact (Nat.mul_le_mul_left _ hj').trans ((mul_comm _ _).le.trans ht)
  have hsc : S.card ≤ 2*L := by
    refine (card_le_card (show S ⊆ Icc 1 (2*L) from fun i hi =>
      mem_Icc.mpr ⟨hl.trans_le (hS i hi).1, (hS i hi).2⟩)).trans_eq (by simp)
  have hac : charge S a ≤ ((2*L:ℕ):ℝ)*Z^2 := by
    refine (sum_le_sum (fun i (hi : i ∈ S) => pow_le_pow_left₀ (norm_nonneg _)
      (ha i (hs hi)) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsc) (by positivity)
  refine energy_power hr hh hT S _ _ (show 0 < 2*L by omega) hK
    (fun j hj => mem_Icc.mpr ⟨hl.trans_le (hS j hj).1,(hS j hj).2⟩) hz
    hac (hb K hkn)
    _ _ hm (by positivity) ?_ hM hu hR hL ?_
  · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  · exact (add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right (b:=2) hkn)) 2).trans p.hlog

theorem box_range (p : Frame N Z W) (hh : 0 < h)
    (hmix : ∀ i ∈ S₀, (1 ≤ i ∧ i ≤ N) ∧ Z^80 ≤ i ∧ Z^80*i ≤ N ∧ x i ≤ y i ∧ i*y i ≤ N)
    (ha : ∀ i ∈ S₀, ‖a i‖ ≤ Z) (hb : ∀ K ≤ N, charge (Icc 1 K) b ≤ K*Z^2)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R) :
    blockCost T h (prodSum a b x y (S₀)) ≤
      Z * (1/(h.totient:ℝ) * (320*Z^3*N/Z^40)) := by
  let S j := (S₀).filter (fun i => Nat.log 2 i = j)
  have hs : ∀ i ∈ S₀, Nat.log 2 i ∈ logs N := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (hmix i hi).1.2))
  have he : prodSum a b x y (S₀) =
      ∑ j ∈ logs N, prodSum a b x y (S j) := by
    funext r χ
    rw [spectrum_apply]
    unfold prodSum productWindow
    rw [← sum_fiberwise_of_maps_to (g:=Nat.log 2) hs]
  rw [he]
  refine (blockCost_sum _ _ _ _).trans ?_
  have hv (j : ℕ) (_ : j ∈ logs N) := box_block p hh hmix ha hb hr hT hR hL
    (S:=S j) (filter_subset _ _) (L:=2^j) (by positivity) (fun i hi =>
      log_point (hmix i (mem_filter.mp hi).1).1.1 (mem_filter.mp hi).2)
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hz := p.zpos
  exact mul_le_mul_of_nonneg_right (p.logs_size) (by positivity)

theorem box_high (p : Frame N Z W) (hh : 0 < h)
    (hmix : ∀ i ∈ S₀, (1 ≤ i ∧ i ≤ N) ∧ Z^80 ≤ i ∧ Z^80*i ≤ N ∧ x i ≤ y i ∧ i*y i ≤ N)
    (ha : ∀ i ∈ S₀, ‖a i‖ ≤ Z) (hb : ∀ K ≤ N, charge (Icc 1 K) b ≤ K*Z^2)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N) :
    blockCost T h (prodSum a b x y (S₀)) ≤
      (1/(h.totient:ℝ)) * (320*Z^5*N/Z^40) := by
  have hz := p.zpos
  let f (r : ℕ+) := Nat.log 2 (r:ℕ)
  let S j := T.filter (fun r => f r = j)
  have hs : ∀ r ∈ T, f r ∈ logs N := fun r hr =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (ht r hr).1))
  have hv (j : ℕ) (_ : j ∈ logs N) :
      blockCost (S j) h (prodSum a b x y (S₀)) ≤
        Z * (1/(h.totient:ℝ) * (320*Z^3*N/Z^40)) := by
    rcases (S j).eq_empty_or_nonempty with he|⟨r,hr⟩
    · simp only [he,blockCost,sum_empty]; positivity
    have hi (d : ℕ+) (hd : d ∈ S j) := log_point d.pos (mem_filter.mp hd).2
    have hh' := ht r (mem_filter.mp hr).1
    exact box_range p hh hmix ha hb (R:=2^j) (by positivity) hi
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (hi r hr).1) 2) (by positivity)).trans hh'.2.2)
      (hh'.2.1.trans (by exact_mod_cast (hi r hr).2))
  unfold blockCost
  rw [← sum_fiberwise_of_maps_to (g:=f) hs]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (p.logs_size) (by positivity : 0 ≤
    Z * (1/(h.totient:ℝ) * (320*Z^3*N/Z^40)))).trans_eq (by ring)

end SpectralChen.Boxes
end
end

-- BoxConvolution.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical

variable {N h r m n d : ℕ} {Z W : ℝ}

def coeff (H : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℂ := if i.Coprime H then a i else 0

theorem coeff_bound (H : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    ‖coeff H a i‖ ≤ |a i| := by
  unfold coeff
  split <;> simp

def convolve (a b : ℕ → ℝ) (i : ℕ) :=
  ∑ d ∈ i.divisors, a d * b (i/d)

theorem convolve_eq (a b : ArithmeticFunction ℝ) (i : ℕ) :
    convolve a b i = (a*b) i := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d u => a d * b u)]
  rfl

def window (H m n : ℕ) (f : ℕ → ℝ) : Spectrum :=
  fun _ χ => twisted (Ioc m n) (coeff H f) χ

theorem window_eq (H m n : ℕ) (f : ℕ → ℝ) (χ : DirichletCharacter ℂ r) :
    window H m n f r χ = ∑ i ∈ Ioc m n with i.Coprime H, (f i:ℂ) * χ i := by
  simp [window,twisted,coeff,sum_filter,ite_mul]

theorem row_of_convolution (H m n : ℕ) (a b : ℕ → ℝ) (χ : DirichletCharacter ℂ r)
    {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ Ioc m n with d ∣ i,
      (if i.Coprime H then ((a d * b (i/d):ℝ):ℂ) else 0) * χ i) =
      coeff H a d * χ d * twisted (Ioc (m/d) (n/d)) (coeff H b) χ := by
  rw [twisted,mul_sum]
  symm
  apply sum_bij (fun u _ => d*u)
  · intro u hu
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
    rw [mul_comm]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp h₁,
      (Nat.le_div_iff_mul_le hd).mp h₂⟩,dvd_mul_left _ _⟩
  · exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hd hh
  · intro i hi
    obtain ⟨hw,hv⟩ := mem_filter.mp hi
    refine ⟨i/d,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_,
      Nat.div_le_div_right (mem_Ioc.mp hw).2⟩,Nat.mul_div_cancel' hv⟩
    rw [Nat.div_mul_cancel hv]
    exact (mem_Ioc.mp hw).1
  · intro u _
    rw [Nat.mul_div_cancel_left _ hd,Nat.cast_mul,map_mul,Complex.ofReal_mul]
    simp only [coeff,Nat.coprime_mul_iff_left]
    by_cases h₁ : d.Coprime H <;> by_cases h₂ : u.Coprime H
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (And.intro h₁ h₂)]
      ring
    all_goals simp [h₁,h₂]

theorem window_convolution (H : ℕ) (a b : ℕ → ℝ) (hn : n ≤ N) :
    window H m n (convolve a b) = prodSum (coeff H a) (coeff H b)
      (fun d => m/d) (fun d => n/d) (Icc 1 N) := by
  funext r χ
  have he (i : ℕ) (hi : i ∈ Ioc m n) :
      coeff H (convolve a b) i * χ i =
      ∑ d ∈ Icc 1 N, if d ∣ i then
        (if i.Coprime H then ((a d * b (i/d):ℝ):ℂ) else 0) * χ i else 0 := by
    have hp : 0 < i := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
    have hh : (Icc 1 N).filter (fun d => d ∣ i) = i.divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hp.ne'⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
          (Nat.le_of_dvd hp h.1).trans ((mem_Ioc.mp hi).2.trans hn)⟩,h.1⟩⟩
    rw [← sum_filter,hh]
    unfold coeff convolve
    split <;> simp [sum_mul]
  unfold window twisted
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter]
  exact row_of_convolution H m n a b χ (mem_Icc.mp hd).1

def factors (N : ℕ) (Z : ℝ) :=
  (Icc 1 N).filter (fun d : ℕ => Z^80 ≤ d ∧ Z^80*d ≤ N)

theorem window_restrict (H : ℕ) (a b : ℕ → ℝ) (hn : n ≤ N) (m : ℕ)
    (ha : ∀ i ∈ Icc 1 N, a i ≠ 0 → Z^80 ≤ i)
    (hb : ∀ i ∈ Icc 1 N, b i ≠ 0 → Z^80 ≤ i) :
    window H m n (convolve a b) = prodSum (coeff H a) (coeff H b)
      (fun d => m/d) (fun d => n/d) (factors N Z) := by
  rw [window_convolution H a b hn]
  funext r χ
  symm
  unfold prodSum productWindow factors
  refine sum_subset (filter_subset _ _) ?_
  intro d hd hdn
  by_cases he : a d = 0
  · simp [coeff,he]
  have hh : ¬ Z^80*d ≤ N := fun h => hdn (mem_filter.mpr ⟨hd,ha _ hd he,h⟩)
  have hz : twisted (Ioc (m/d) (n/d)) (coeff H b) χ = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have hp : i ∈ Icc 1 N := mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h₁,
      h₂.trans ((Nat.div_le_self _ _).trans hn)⟩
    have hv : b i = 0 := by
      by_contra hv
      apply hh
      have h₃ := ((Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mp h₂).trans hn
      exact (mul_le_mul_of_nonneg_right (hb i hp hv) (Nat.cast_nonneg d)).trans
        (by exact_mod_cast h₃)
    simp [coeff,hv]
  rw [hz,mul_zero]

def High (N : ℕ) (Z : ℝ) (T : Finset ℕ+) :=
  ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧ Z^80*((r:ℕ):ℝ)^2 ≤ N

def cap (N h : ℕ) (Z : ℝ) := 1/(h.totient:ℝ) * (320*Z^5*N/Z^40)

theorem balanced_cost (p : Frame N Z W) {T : Finset ℕ+} (ht : High N Z T)
    (hh : 0 < h) (H : ℕ) (a b : ℕ → ℝ) (hm : m ≤ n) (hn : n ≤ N)
    (ha : ∀ i ∈ Icc 1 N, a i ≠ 0 → Z^80 ≤ i) (ha' : ∀ i ∈ Icc 1 N, |a i| ≤ Z)
    (hb : ∀ i ∈ Icc 1 N, b i ≠ 0 → Z^80 ≤ i)
    (hb' : ∀ K ≤ N, charge (Icc 1 K) (coeff H b) ≤ K*Z^2) :
    blockCost T h (window H m n (convolve a b)) ≤ cap N h Z := by
  rw [window_restrict H a b hn m ha hb]
  apply box_high p hh _ _ hb' ht
  · intro i hi
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨mem_Icc.mp hi,h₁,h₂,Nat.div_le_div_right hm,(Nat.mul_div_le _ _).trans hn⟩
  · exact fun i hi => (coeff_bound H a i).trans (ha' i (mem_filter.mp hi).1)

end SpectralChen.Boxes
end
end

-- BoxAbel.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve

theorem abel_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : E → ℝ) (hp : P 0 = 0) (hadd : ∀ x y, P (x+y) ≤ P x+P y)
    (hsmul : ∀ (r : ℝ) (x : E), P (r • x) = |r| * P x)
    {m n : ℕ} (hmn : m ≤ n) (f : ℕ → E) (w v : ℕ → ℝ)
    {C A : ℝ} (hc : 0 ≤ C) (hA : |w n| ≤ A) (hv : v n ≤ A)
    (hv₀ : 0 ≤ v m) (hd : ∀ i, m ≤ i → i < n → |w i - w (i+1)| ≤ v (i+1) - v i)
    (h : ∀ i, m ≤ i → i ≤ n → P (∑ j ∈ Ioc m i, f j) ≤ C) :
    P (∑ j ∈ Ioc m n, w j • f j) ≤ 2*A*C := by
  let S (i : ℕ) := ∑ j ∈ Ioc m i, f j
  let T (i : ℕ) := ∑ j ∈ Ioc m i, w j • f j
  have main : ∀ i, m ≤ i → i ≤ n → P (T i - w i • S i) ≤ v i*C := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      simpa [S,T,hp] using (mul_nonneg hv₀ hc)
    | succ i hi ih =>
      intro hit
      have he : T (i+1) - w (i+1) • S (i+1) =
          T i - w i • S i + (w i - w (i+1)) • S i := by
        unfold T S
        rw [sum_Ioc_succ_top hi, sum_Ioc_succ_top hi,smul_add,sub_smul]
        abel
      have hx := hd i hi hit
      rw [he]
      refine (hadd _ _).trans ?_
      rw [hsmul]
      refine (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left
        (h i hi (by omega)) (abs_nonneg _))).trans ?_
      linarith [mul_le_mul_of_nonneg_right hx hc]
  change P (T n) ≤ _
  rw [← sub_add_cancel (T n) (w n • S n)]
  refine (hadd _ _).trans ?_
  rw [hsmul]
  exact (add_le_add ((main n hmn le_rfl).trans (mul_le_mul_of_nonneg_right hv hc))
    ((mul_le_mul_of_nonneg_left (h n hmn le_rfl) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hA hc))).trans_eq (by ring)

theorem cost_zero (T : Finset ℕ+) (h : ℕ) : blockCost T h 0 = 0 := by simp [blockCost]

theorem cost_smul (T : Finset ℕ+) (h : ℕ) (c : ℝ) (G : Spectrum) :
    blockCost T h (c • G) = |c| * blockCost T h G := by
  simp only [blockCost, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_sum, ← mul_div_assoc]

end SpectralChen.Boxes
end
end

-- BoxShort.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed ArithmeticFunction DirichletCharacter
open scoped Classical ArithmeticFunction.Moebius

variable {N h r m n : ℕ} {Z W : ℝ}

def Sharp (N : ℕ) (Z W : ℝ) (T : Finset ℕ+) :=
  ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧ W^80*((r:ℕ):ℝ)^2 ≤ N

theorem Sharp.high {T : Finset ℕ+} (ht : Sharp N Z W T) (p : Frame N Z W) :
    High N Z T := by
  intro d hd
  obtain ⟨h₁,h₂,h₃⟩ := ht d hd
  exact ⟨h₁,h₂,(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.zpos.le p.zw 80)
    (sq_nonneg _)).trans h₃⟩

theorem primitive_partial [NeZero r] (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : r ≤ N) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (m n : ℕ) :
    ‖twisted (Ioc m n) (cutRight N h) χ‖ ≤ W^3 * √(N:ℝ) := by
  have hz := p.wpos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hn := p.npos
  have hne : χ ≠ 1 := by
    intro he
    have hc : χ.conductor = r := hχ
    exact hr.ne (by rw [← hc, he, conductor_one])
  have ht : tau (N*h) ≤ W^2 := (tau_mul _ _).trans (by
    rw [sq]
    exact mul_le_mul p.tauN (p.ht h hp (mem_Icc.mp hh).2)
      (tau_nonneg _) hz.le)
  have he : twisted (Ioc m n) (cutRight N h) χ =
      ∑ i ∈ Ioc m n with i.Coprime (N*h), χ i := by
    simp [twisted, cutRight, sum_filter, ite_mul]
  rw [he,coprime_interval_eq χ (show N*h ≠ 0 by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (N*h).divisors, (√(N:ℝ)*W) := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_mul,norm_mul]
      have hm : ‖(μ d:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
      refine (mul_le_of_le_one_left (by positivity) hm).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_)
      have hs : Ioc (m/d) (n/d) = Ico (m/d+1) (n/d+1) := by
        ext i; simp only [mem_Ioc,mem_Ico]; omega
      rw [hs]
      have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
      have hsqrt : √(r:ℝ) ≤ √(N:ℝ) := sqrt_le_sqrt (by exact_mod_cast hl)
      have hg : 1+Real.log r ≤ W := (add_le_add_right
        (log_le_log (by positivity) (Nat.cast_le.mpr hl)) 1).trans (p.log_one.trans p.zw)
      refine (primitive_interval hχ hne _ _).trans ?_
      exact mul_le_mul hsqrt hg (by have := log_nonneg hr'; positivity) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (√(N:ℝ)*W))).trans_eq (by ring)

theorem log_partial [NeZero r] (p : Frame N Z W) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : r ≤ N) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hm : m ≤ n) (hn : n ≤ N) :
    ‖twisted (Ioc m n) (coeff (N*h) ArithmeticFunction.log) χ‖ ≤
      2*W^4*√(N:ℝ) := by
  let f (i : ℕ) := cutRight N h i * χ i
  have hw := p.wpos
  have hlog : ∀ i : ℕ, 0 ≤ Real.log i := by
    intro i
    by_cases hi : i = 0
    · simp [hi]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
  have hu : |Real.log n| ≤ W := by
    rw [abs_of_nonneg (hlog n)]
    by_cases hx : n = 0
    · simpa [hx] using hw.le
    exact (log_le_log (by positivity) (Nat.cast_le.mpr hn)).trans
      (by linarith [p.log_one,p.zw])
  have hd (i : ℕ) (_ : m ≤ i) (_ : i < n) :
      |Real.log i - Real.log (↑(i+1:ℕ))| ≤ Real.log (↑(i+1:ℕ))- Real.log i := by
    have he : Real.log i ≤ Real.log (↑(i+1:ℕ)) := by
      by_cases hi : i = 0
      · simp [hi]
      exact log_le_log (by positivity) (by norm_cast; omega)
    rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
  have h := abel_bound (fun z : ℂ => ‖z‖) (by simp) norm_add_le
    (fun z x => by rw [norm_smul,Real.norm_eq_abs]) hm f
    (fun i => Real.log i) (fun i => Real.log i)
    (by positivity : 0 ≤ W^3*√(N:ℝ)) hu ((le_abs_self _).trans hu)
    (hlog m) hd (fun i _ _ => primitive_partial p hh hr hl χ hχ m i)
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [f, coeff, cutRight, ArithmeticFunction.log_apply,Complex.real_smul]
  split <;> simp

theorem summing_small {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (G : Spectrum)
    (hb : ∀ r ∈ T, ∀ χ ∈ primitiveChars r, ‖G r χ‖ ≤ 2*W^7*√(N:ℝ)) :
    blockCost T h G ≤ cap N h Z := by
  have hw := p.wpos
  have hz := p.zpos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hp' : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hc : (T.card:ℝ) ≤ √(N:ℝ)/W^40 := by
    rw [← card_image_of_injective T PNat.coe_injective]
    refine card_real _ (by positivity) fun i hi => ?_
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    refine ⟨r.pos,(le_div_iff₀ (by positivity)).mpr ?_⟩
    apply le_sqrt_of_sq_le
    rw [mul_pow,← pow_mul,mul_comm]
    exact (ht r hr).2.2
  calc
    _ ≤ ∑ _ ∈ T, (1/(h.totient:ℝ)) * (2*W^7*√(N:ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      have hq : 0 < (((h*(r:ℕ)).totient):ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hp r.pos)
      rw [div_le_iff₀ hq]
      have hn : (primitiveChars r).card ≤ (r:ℕ).totient := by
        refine (card_le_univ _).trans_eq ?_
        rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
      refine (sum_le_sum (hb r hr)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      calc
        _ ≤ ((r:ℕ).totient:ℝ)*(2*W^7*√(N:ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
        _ = (1/(h.totient:ℝ)) * (2*W^7*√(N:ℝ)) * ((h.totient:ℝ) * (r:ℕ).totient) :=
          by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.totient_super_multiplicative h (r:ℕ)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity :
        0 ≤ 1/(h.totient:ℝ) * (2*W^7*√(N:ℝ)))).trans ?_
      calc
        _ = (1/(h.totient:ℝ)) * (2*N/W^33) := by
          rw [show (N:ℝ) = √(N:ℝ)^2 from (sq_sqrt (Nat.cast_nonneg N)).symm]
          simp only [sqrt_sq (sqrt_nonneg _)]
          field_simp
        _ ≤ _ := by
          unfold cap
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hu : Z^40 ≤ W^33 :=
            ((pow_le_pow_right₀ p.zone (by decide : 40 ≤ 500)).trans p.hw).trans
              (le_self_pow₀ p.wone (by decide))
          have hv := one_le_pow₀ (n:=5) p.zone
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) (by positivity) hu

theorem high_nonprincipal {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    {r : ℕ+} (hr : r ∈ T) : 1 < (r:ℕ) := by
  have hz : 1 < Z := by linarith [p.hz]
  exact_mod_cast hz.trans_le ((le_self_pow₀ p.zone (by decide : (40:ℕ) ≠ 0)).trans
    (ht r hr).2.1)

def cut (Z : ℝ) := ⌊Z^80⌋₊

theorem cut_bound (p : Frame N Z W) : ((cut Z:ℕ):ℝ)^2 ≤ W := by
  have hz := p.zpos
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity :
    0 ≤ Z^80)) 2).trans ?_
  rw [← pow_mul]
  exact (pow_le_pow_right₀ p.zone (by decide : 80*2 ≤ 500)).trans p.hw

theorem short_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hm : m ≤ n) (hn : n ≤ N)
    (a b : ℕ → ℝ) (ha : ∀ d ∈ Icc 1 N, |a d| ≤ W^2)
    (ha' : ∀ d : ℕ, (cut Z)^2 < d → a d = 0)
    (hb : b = ArithmeticFunction.log ∨ ∀ i : ℕ, 0 < i → b i = 1) :
    blockCost T h (window (N*h) m n (convolve a b)) ≤ cap N h Z := by
  have hw := p.wpos
  rw [window_convolution _ _ _ hn]
  refine summing_small p ht hh _ ?_
  intro r hr χ hχ
  have hr' := high_nonprincipal p ht hr
  have hp : χ.IsPrimitive := (mem_filter.mp hχ).2
  unfold prodSum productWindow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 N, if d ≤ (cut Z)^2 then W^2*(2*W^4*√(N:ℝ)) else 0 := by
      refine sum_le_sum fun d hd => ?_
      by_cases hv : d ≤ (cut Z)^2
      · rw [ite_eq_left hv,norm_mul,norm_mul]
        have h₁ := ((coeff_bound (N*h) a d).trans (ha d hd))
        have h₂ : ‖twisted (Ioc (m/d) (n/d)) (coeff (N*h) b) χ‖ ≤
            2*W^4*√(N:ℝ) := by
          rcases hb with rfl|hb
          · exact log_partial p hh hr' (ht r hr).1 χ hp (Nat.div_le_div_right hm)
              ((Nat.div_le_self n d).trans hn)
          have he : twisted (Ioc (m/d) (n/d)) (coeff (N*h) b) χ =
              twisted (Ioc (m/d) (n/d)) (cutRight N h) χ := by
            refine sum_congr rfl fun i hi => ?_
            have hi' : 0 < i := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
            simp [coeff,cutRight,hb i hi']
          rw [he]
          exact (primitive_partial p hh hr' (ht r hr).1 χ hp _ _).trans
            (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (by positivity)
              (by norm_num : (1:ℝ) ≤ 2)).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ p.wone (by decide : 3 ≤ 4)) (by norm_num))) (by positivity))
        exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
          (χ.norm_le_one _)).trans h₁) h₂ (norm_nonneg _) (by positivity)
      · simp [hv,coeff,ha' d (lt_of_not_ge hv)]
    _ ≤ _ := by
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      have hc : ((Icc 1 N).filter (fun d => d ≤ (cut Z)^2)).card ≤ (cut Z)^2 := by
        refine (card_le_card (t:=Icc 1 ((cut Z)^2)) ?_).trans_eq (by simp)
        exact fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
      have he : (((cut Z)^2:ℕ):ℝ) ≤ W := by simpa using cut_bound p
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans he)
        (by positivity : 0 ≤ W^2*(2*W^4*√(N:ℝ)))).trans_eq (by ring)

end SpectralChen.Boxes
end
end

-- BoxVaughan.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve ArithmeticFunction Vaughan
open scoped Classical ArithmeticFunction.Moebius

variable {N h r m n : ℕ} {Z W : ℝ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem mangoldt_size (p : Frame N Z W) {i : ℕ} (hi : i ∈ Icc 1 N) : Λ i ≤ Z := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp hi
  exact vonMangoldt_le_log.trans ((log_le_log (by positivity) (Nat.cast_le.mpr hq)).trans
    (by linarith [p.log_one]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem mu_short (u d : ℕ) : |short u μ d| ≤ 1 := by
  rw [short_apply]
  split
  · change |((μ d : ℤ):ℝ)| ≤ 1
    exact_mod_cast (abs_moebius_le_one (n:=d))
  · simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem mu_mangoldt_bound (p : Frame N Z W) (u : ℕ) {d : ℕ} (hd : d ∈ Icc 1 N) :
    |(short u μ * short u Λ : ArithmeticFunction ℝ) d| ≤ W^2 := by
  rw [← convolve_eq, convolve]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ d.divisors, W := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mu_short u i)).trans ?_
      have hv : d/i ∈ Icc 1 N :=
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hd).1
          (Nat.dvd_of_mem_divisors hi)) (Nat.pos_of_mem_divisors hi),
          (Nat.div_le_self _ _).trans (mem_Icc.mp hd).2⟩
      rw [short_apply]
      split
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        exact (mangoldt_size p hv).trans p.zw
      · simpa using p.wpos.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (p.ht d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) p.wpos.le

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem vaughan_window (u H m n : ℕ) (hu : u ≤ m) :
    window H m n Λ =
      window H m n (convolve (short u μ) ArithmeticFunction.log) -
      window H m n (convolve (short u μ * short u Λ : ArithmeticFunction ℝ) (zeta : ArithmeticFunction ℝ)) +
      window H m n (convolve (long u Λ) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ)) := by
  funext r χ
  simp only [Pi.add_apply,Pi.sub_apply,window_eq,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h₁ := hu.trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1
  have he := congrArg (fun f : ArithmeticFunction ℝ => f i) (vaughan u)
  simp only [add_apply,sub_apply,short_apply,not_le.mpr h₁,↓reduceIte,zero_add] at he
  rw [he,convolve_eq,convolve_eq,convolve_eq]
  push_cast
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem vaughan_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n Λ) ≤ 3*cap N h Z := by
  let u := cut Z
  have hw := p.wone
  have hz := p.zpos
  have hc : 1 ≤ W^2 := one_le_pow₀ hw
  have h₁ := short_cost p ht hh hm hn (short u μ) ArithmeticFunction.log
    (fun i _ => (mu_short u i).trans hc) (by
      intro i hi
      have hh : ¬i ≤ u := by unfold u; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (cut Z)]
      rw [short_apply,ite_eq_right hh]) (Or.inl rfl)
  have h₂ := short_cost p ht hh hm hn (short u μ * short u Λ : ArithmeticFunction ℝ) (zeta : ArithmeticFunction ℝ)
    (fun _ hi => mu_mangoldt_bound p u hi)
    (fun _ hi => short_product_zero hi _ _) (Or.inr (by
      intro i hi
      simp [hi.ne']))
  have h₃ : blockCost T h (window (N*h) m n
      (convolve (long u Λ) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ))) ≤ cap N h Z := by
    refine balanced_cost p (ht.high p) (mem_Icc.mp hh).1 (N*h) _ _ hm hn ?_ ?_ ?_ ?_
    · intro i _ hv
      have hg : u < i := by
        by_contra hg
        exact hv (by rw [long_apply,ite_eq_right hg])
      exact (Nat.floor_lt (by positivity : 0 ≤ Z^80)).mp hg |>.le
    · intro i hi
      rw [long_apply]
      split
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        exact mangoldt_size p hi
      · simpa using hz.le
    · intro i _ hv
      have hg : u < i := lt_of_not_ge (fun h => hv (long_product_zero h _ _))
      exact (Nat.floor_lt (by positivity : 0 ≤ Z^80)).mp hg |>.le
    · intro K hK
      refine le_trans ?_ ((p.tau_cut hK).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ p.zone (by decide : (2:ℕ) ≠ 0))
          (Nat.cast_nonneg K)))
      exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        ((coeff_bound (N*h) (long u μ * (zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) i).trans (abs_long_moebius_zeta u i)) _
  rw [vaughan_window u _ _ _ hu]
  exact (blockCost_add _ _ _ _).trans ((add_le_add
    ((blockCost_sub _ _ _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

end SpectralChen.Boxes
end
end

-- BoxPrime.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve Mixed ArithmeticFunction
open scoped Classical

variable {N h r m n : ℕ} {Z W : ℝ}

def primeLog (i : ℕ) := if i.Prime then Real.log i else 0
def primeOne (i : ℕ) : ℝ := if i.Prime then 1 else 0

theorem prime_correction {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hn : n ≤ N) (m : ℕ) :
    blockCost T h (window (N*h) m n primeLog - window (N*h) m n Λ) ≤ cap N h Z := by
  refine summing_small p ht hh _ ?_
  intro r _ χ _
  rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev,window_eq,window_eq]
  have hN := p.hn
  have hu := Vaughan.twisted_prime_error χ (by exact_mod_cast (show 2 ≤ N by omega) :
    (2:ℝ) ≤ N) (s:=(Ioc m n).filter (fun i => i.Coprime (N*h))) (by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hi).1
      exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h₁,by simpa using h₂.trans hn⟩)
  rw [sum_filter Nat.Prime] at hu
  simp only [primeLog, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  have hw := p.wpos
  have hl : Real.log N ≤ W := by linarith [p.zw,p.log_one]
  have h₂ : Real.log N / Real.log 2 ≤ 2*W := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    nlinarith
  refine hu.trans ?_
  calc
    _ ≤ 2*W*(√(N:ℝ)*W) := mul_le_mul h₂ (mul_le_mul_of_nonneg_left hl
      (by positivity)) (mul_nonneg (by positivity) p.hL) (by positivity)
    _ = 2*W^2*√(N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ p.wone (by decide : 2 ≤ 7)) (by norm_num)) (by positivity)

theorem prime_log_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n primeLog) ≤ 4*cap N h Z := by
  rw [← sub_add_cancel (window (N*h) m n primeLog) (window (N*h) m n Λ)]
  exact (blockCost_add _ _ _ _).trans ((add_le_add
    (prime_correction p ht hh hn m) (vaughan_cost p ht hh hu hm hn)).trans_eq (by ring))

def primeAtom (H i : ℕ) : Spectrum := fun _ χ => coeff H primeLog i * χ i

theorem atom_sum (H m n : ℕ) :
    (∑ i ∈ Ioc m n, primeAtom H i) = window H m n primeLog := by
  funext r χ
  rw [spectrum_apply]
  rfl

theorem inv_atom_sum (H m n : ℕ) :
    (∑ i ∈ Ioc m n, (Real.log i)⁻¹ • primeAtom H i) = window H m n primeOne := by
  funext r χ
  rw [spectrum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,Complex.real_smul,primeAtom,coeff,primeOne,primeLog]
  by_cases hv : i.Coprime H
  · rw [ite_eq_left hv,ite_eq_left hv]
    by_cases hi : i.Prime
    · have hx := Real.log_pos (show 1 < (i:ℝ) by exact_mod_cast hi.one_lt)
      rw [ite_eq_left hi,ite_eq_left hi,Complex.ofReal_inv,Complex.ofReal_one,
        ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hx.ne')]
    · simp [hi]
  · simp [hv]

theorem prime_cost {T : Finset ℕ+} (p : Frame N Z W) (ht : Sharp N Z W T)
    (hh : h ∈ Icc 1 N) (hu : cut Z ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    blockCost T h (window (N*h) m n primeOne) ≤ 16*cap N h Z := by
  have hz := p.zpos
  have hk : 2 ≤ m := by
    refine le_trans (Nat.le_floor ?_) hu
    exact (by norm_cast; linarith [p.hz] : ((2:ℕ):ℝ) ≤ Z).trans
      (le_self_pow₀ p.zone (by decide : (80:ℕ) ≠ 0))
  have hd (i : ℕ) (hi : m ≤ i) : (1:ℝ)/2 ≤ Real.log i := by
    have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    exact hx.trans (log_le_log (by norm_num) (by exact_mod_cast hk.trans hi))
  have hi (i : ℕ) (h : m ≤ i) : 0 < Real.log i := by linarith [hd i h]
  have h₂ (i : ℕ) (h : m ≤ i) : (Real.log i)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (hi i h)]
    linarith [hd i h]
  rw [← inv_atom_sum]
  have hh' := hi n hm
  refine le_trans (abel_bound (blockCost T h) (cost_zero _ _) (blockCost_add _ _)
    (cost_smul _ _) hm (primeAtom (N*h)) (fun i => (Real.log i)⁻¹)
    (fun i => 2-(Real.log i)⁻¹) (C:=4*cap N h Z) (A:=2)
    (by unfold cap; positivity)
    (by rw [abs_of_pos (by positivity)]; exact h₂ n hm)
    (by simp [inv_nonneg,hh'.le]) (sub_nonneg.mpr (h₂ m le_rfl)) ?_ ?_) (by ring_nf; exact le_rfl)
  · intro i hi' _
    have hc : (Real.log (↑(i+1:ℕ)))⁻¹ ≤ (Real.log i)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (hi i hi') (log_le_log
        (by have : 2 ≤ i := hk.trans hi'; positivity) (by norm_cast; omega))
    rw [abs_of_nonneg (sub_nonneg.mpr hc)]
    linarith
  · intro i hi' hi''
    rw [atom_sum]
    exact prime_log_cost p ht hh hu hi' (hi''.trans hn)

end SpectralChen.Boxes
end
end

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

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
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
