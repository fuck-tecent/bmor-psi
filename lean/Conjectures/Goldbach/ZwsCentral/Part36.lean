import Conjectures.Goldbach.ZwsCentral.Part30
import Conjectures.Goldbach.ZwsCentral.Part31

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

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
