import Conjectures.Goldbach.ZwsSharp.LargeSieveBilinear

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: DispersionPrefix, DispersionProduct, DispersionSaving. Grouped and scoped for this proof. -/
/- DispersionPrefix.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

abbrev Spectrum := (r : ℕ) → DirichletCharacter ℂ r → ℂ

def blockCost (T : Finset ℕ+) (l : ℕ) (G : Spectrum) : ℝ :=
  ∑ d ∈ T, (∑ χ ∈ primitiveChars (d:ℕ), ‖G d χ‖) / (l*(d:ℕ)).totient

theorem blockCost_add (T : Finset ℕ+) (l : ℕ) (G H : Spectrum) :
    blockCost T l (G+H) ≤ blockCost T l G + blockCost T l H := by
  unfold blockCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => norm_add_le _ _)) (by positivity)

theorem blockCost_sub (T : Finset ℕ+) (l : ℕ) (G H : Spectrum) :
    blockCost T l (G-H) ≤ blockCost T l G + blockCost T l H := by
  unfold blockCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => norm_sub_le _ _)) (by positivity)

def rectangular (s t : Finset ℕ) (a b : ℕ → ℂ) : Spectrum :=
  fun _ χ => twisted s a χ * twisted t b χ

def prefixSum (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ) : Spectrum :=
  fun _ χ => ∑ d ∈ s, a d * χ d * twisted (t.filter (fun j => j ≤ y d)) b χ

def before (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) := s.filter (fun d => y d < p)
def after (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) := s.filter (fun d => ¬ y d < p)

theorem split_card (s : Finset ℕ) (y : ℕ → ℕ) (p : ℕ) :
    ((before s y p).card:ℝ) + (after s y p).card = s.card := by
  exact_mod_cast card_filter_add_card_filter_not (s:=s) (fun d => y d < p)

theorem prefix_single (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ)
    {x : ℕ} (ht : ∀ j ∈ t, j = x) :
    prefixSum s t a b y = rectangular (after s y x) t a b := by
  funext r χ
  unfold prefixSum rectangular after
  rw [twisted, sum_mul, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hy : y d < x
  · have he : t.filter (fun j => j ≤ y d) = ∅ :=
      filter_eq_empty_iff.mpr fun j hj => by rw [ht j hj]; omega
    simp [he,hy,twisted]
  · have he : t.filter (fun j => j ≤ y d) = t :=
      filter_true_of_mem fun j hj => by rw [ht j hj]; omega
    simp only [hy, not_false_eq_true, ↓reduceIte, he]

theorem prefix_split (s t : Finset ℕ) (a b : ℕ → ℂ) (y : ℕ → ℕ) (p : ℕ) :
    prefixSum s t a b y =
      prefixSum (before s y p) (before t id p) a b y +
      prefixSum (after s y p) (after t id p) a b y +
      rectangular (after s y p) (before t id p) a b := by
  funext r χ
  simp only [Pi.add_apply, prefixSum, rectangular]
  rw [← sum_filter_add_sum_filter_not s (fun d => y d < p), add_assoc,
    show twisted (after s y p) a χ = ∑ d ∈ after s y p, a d * χ d from rfl,
    sum_mul, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have h := (mem_filter.mp hd).2
    have he : t.filter (fun j => j ≤ y d) =
        (before t id p).filter (fun j => j ≤ y d) := by
      ext j; by_cases hj : j ∈ t <;> simp [before, hj]; omega
    rw [he]
  · refine sum_congr rfl fun d hd => ?_
    have h := (mem_filter.mp hd).2
    rw [← mul_add]
    congr 1
    have ha : (t.filter (fun j => j ≤ y d)).filter (fun j => j < p) = before t id p := by
      ext j; by_cases hj : j ∈ t <;> simp [before, hj]; omega
    have hb : (t.filter (fun j => j ≤ y d)).filter (fun j => ¬j < p) =
        (after t id p).filter (fun j => j ≤ y d) := by
      ext j; simp only [mem_filter, after, id_eq]; tauto
    unfold twisted
    rw [← sum_filter_add_sum_filter_not _ (fun j => j < p), ha, hb, add_comm]

theorem sqrt_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a*√c + √b*√d ≤ √(a+b)*√(c+d) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have ht := sq_nonneg (√a*√d-√b*√c)
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd] at ht
  rw [add_sq, mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd]
  linarith

theorem prefix_bound (T : Finset ℕ+) (l : ℕ) (S U : Finset ℕ) (a b : ℕ → ℂ)
    (y : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ s ⊆ S, ∀ t ⊆ U, blockCost T l (rectangular s t a b) ≤
      C * (√(s.card:ℝ)*√(t.card:ℝ))) (k : ℕ)
    {s t : Finset ℕ} (hs : s ⊆ S) (ht : t ⊆ U)
    {x : ℕ} (hx : ∀ i ∈ t, x ≤ i ∧ i < x+2^k) :
    blockCost T l (prefixSum s t a b y) ≤ ((k:ℝ)+1)*C*(√(s.card:ℝ)*√(t.card:ℝ)) := by
  induction k generalizing s t x with
  | zero =>
    rw [prefix_single s t a b y (x:=x) (by intro i hi; have h := hx i hi; simp at h; omega)]
    refine (hr _ ((filter_subset _ _).trans hs) _ ht).trans ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    gcongr
    exact filter_subset _ _
  | succ k ih =>
    let p := x+2^k
    let s₁ := before s y p
    let s₂ := after s y p
    let t₁ := before t id p
    let t₂ := after t id p
    have hs₁ : s₁ ⊆ s := filter_subset _ _
    have hs₂ : s₂ ⊆ s := filter_subset _ _
    have ht₁ : t₁ ⊆ t := filter_subset _ _
    have ht₂ : t₂ ⊆ t := filter_subset _ _
    have h₁ := ih (hs₁.trans hs) (ht₁.trans ht) (x:=x) (fun i hi =>
      ⟨(hx i (ht₁ hi)).1,(mem_filter.mp hi).2⟩)
    have h₂ := ih (hs₂.trans hs) (ht₂.trans ht) (x:=p) (by
      intro i hi
      have h := (hx i (ht₂ hi)).2
      rw [pow_succ] at h
      have hh : ¬i < p := (mem_filter.mp hi).2
      unfold p at *
      omega)
    have h₃ := hr s₂ (hs₂.trans hs) t₁ (ht₁.trans ht)
    have hc : √(s₁.card:ℝ)*√(t₁.card:ℝ) + √(s₂.card:ℝ)*√(t₂.card:ℝ) ≤
        √(s.card:ℝ)*√(t.card:ℝ) := by
      rw [← split_card s y p, ← split_card t id p]
      exact sqrt_pair (by positivity) (by positivity) (by positivity) (by positivity)
    have hd : √(s₂.card:ℝ)*√(t₁.card:ℝ) ≤ √(s.card:ℝ)*√(t.card:ℝ) := by
      have := card_le_card hs₂
      have := card_le_card ht₁
      gcongr
    rw [prefix_split s t a b y p]
    refine (blockCost_add _ _ _ _).trans (add_le_add
      ((blockCost_add _ _ _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans ?_)
    rw [← mul_add, Nat.cast_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hd hC)).trans_eq (by ring)

end SpectralChen.LargeSieve
end
end


/- DispersionProduct.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real
open scoped Classical

def sieveConstant (M K R l : ℕ) (A : ℝ) :=
  16*A*(√(M:ℝ)+R)*(√(K:ℝ)+R) / ((R:ℝ)*l.totient)

theorem sieve_root (M R : ℕ) {A : ℝ} (hA : 0 ≤ A) (s : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    √(((2*(R:ℝ))^2 + 4*π*M) * ∑ i ∈ s, ‖a i‖^2) ≤
      4*(√(M:ℝ)+R)*A*√(s.card:ℝ) := by
  have h₁ : √((2*(R:ℝ))^2 + 4*π*M) ≤ 4*(√(M:ℝ)+R) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg M),
      mul_nonneg (sqrt_nonneg (M:ℝ)) (Nat.cast_nonneg R)]
  have h₂ : √(∑ i ∈ s, ‖a i‖^2) ≤ A*√(s.card:ℝ) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity), mul_comm]
    exact (sum_le_sum (fun i (hi : i ∈ s) =>
      pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2)).trans_eq (by simp)
  rw [sqrt_mul (by positivity), mul_assoc _ A]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem rectangle_sieve {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) :
    blockCost T l (rectangular s t a b) ≤
      sieveConstant M K R l A * (√(s.card:ℝ)*√(t.card:ℝ)) := by
  refine (bilinear hR hl hT s t a b hM hK hs ht).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (sieve_root M R hA s a ha) (sieve_root K R one_pos.le t b hb)
      (by positivity) (by positivity)) (by positivity :
        0 ≤ (R:ℝ)*l.totient)).trans_eq ?_
  unfold sieveConstant
  ring

def productWindow (s : Finset ℕ) (a b : ℕ → ℂ) (x y : ℕ → ℕ) : Spectrum :=
  fun _ χ => ∑ d ∈ s, a d * χ d * twisted (Ioc (x d) (y d)) b χ

theorem productWindow_eq (s : Finset ℕ) (a b : ℕ → ℂ) (x y : ℕ → ℕ)
    {K : ℕ} (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    productWindow s a b x y =
      prefixSum s (Icc 1 K) a b y - prefixSum s (Icc 1 K) a b x := by
  funext r χ
  simp only [Pi.sub_apply, productWindow, prefixSum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h := hxy d hd
  rw [← mul_sub]
  congr 1
  have he (u : ℕ) (hu : u ≤ K) : (Icc 1 K).filter (fun j => j ≤ u) = Ioc 0 u := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  unfold twisted
  rw [he (y d) h.2, he (x d) (h.1.trans h.2)]
  exact eq_sub_of_add_eq (by rw [add_comm, sum_Ioc_consecutive _ (Nat.zero_le _) h.1])

theorem product_sieve {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : s ⊆ Icc 1 M) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ j, ‖b j‖ ≤ 1)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    blockCost T l (productWindow s a b x y) ≤
    2*((Nat.log 2 K:ℕ)+2:ℝ)*sieveConstant M K R l A * (√(M:ℝ)*√(K:ℝ)) := by
  let C := sieveConstant M K R l A
  have hC : 0 ≤ C := by unfold C sieveConstant; positivity
  have h (z : ℕ → ℕ) : blockCost T l (prefixSum s (Icc 1 K) a b z) ≤
      (((Nat.log 2 K:ℕ):ℝ)+2)*C*(√(M:ℝ)*√(K:ℝ)) := by
    have hx : ∀ i ∈ Icc 1 K, 1 ≤ i ∧ i < 1+2^(Nat.log 2 K+1) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      omega
    refine (prefix_bound T l s (Icc 1 K) a b z hC ?_ (Nat.log 2 K+1)
      (Subset.refl _) (Subset.refl _) hx).trans ?_
    · exact fun t ht u hu => rectangle_sieve hR hl hT t u a b hM hK
        (fun i hi => (mem_Icc.mp (hs (ht hi))).2) (fun i hi => (mem_Icc.mp (hu hi)).2)
        hA (fun i hi => ha i (ht hi)) (fun j _ => hb j)
    · have hcard : s.card ≤ M := (card_le_card hs).trans_eq (by simp)
      simp only [Nat.cast_add, Nat.cast_one, show ∀ i : ℝ, i+1+1=i+2 by intro; ring,
        Nat.card_Icc, Nat.add_sub_cancel]
      gcongr
  rw [productWindow_eq s a b x y hxy]
  exact (blockCost_sub _ _ _ _).trans ((add_le_add (h y) (h x)).trans_eq (by unfold C; ring))

end SpectralChen.LargeSieve
end
end


/- DispersionSaving.lean -/
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset Real

theorem cross_root {M K N Z : ℝ}
    (hm : 0 ≤ M) (hk : 0 ≤ K) (hn : 0 ≤ N)
    (hp : M*K ≤ 2*N) (hM : Z^80*M ≤ 2*N) :
    Z^40*√M*(√M*√K) ≤ 2*N := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hm, sq_sqrt hk,
    ← pow_mul, show 40*2=80 by rfl, sq (2*N)]
  exact mul_le_mul hM hp (by positivity) (by positivity)

theorem saving_numeric {M K N R Z : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hn : 0 ≤ N) (hr : 0 < R) (hp : M*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*R^2 ≤ N) (hl : Z^40 ≤ 2*R) :
    Z^40*(√M+R)*(√K+R)*(√M*√K) ≤ 10*N*R := by
  have h₁ := cross_root hm hk hn hp hM
  have h₂ := cross_root hk hm hn ((mul_comm K M).le.trans hp) hK
  have h₃ : Z^40*R*(√M*√K) ≤ 2*N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hm, sq_sqrt hk,
      ← pow_mul, show 40*2=80 by rfl, sq (2*N)]
    exact mul_le_mul (hR.trans (by linarith)) hp (by positivity) (by positivity)
  have h₄ := mul_le_mul hl hp (by positivity) (by positivity)
  calc
    _ = Z^40*(M*K) + R*(Z^40*√M*(√M*√K) + Z^40*√K*(√K*√M) +
        Z^40*R*(√M*√K)) := by
      conv_rhs => lhs; rhs; rw [← sq_sqrt hm, ← sq_sqrt hk]
      ring
    _ ≤ 2*R*(2*N) + R*(2*N+2*N+2*N) := by gcongr
    _ = _ := by ring

theorem product_power {T : Finset ℕ+} {R l : ℕ} (hr : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ Z) (hb : ∀ j, ‖b j‖ ≤ 1)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K)
    {N : ℝ} (hn : 0 ≤ N) (hp : (M:ℝ)*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    (hlog : ((Nat.log 2 K:ℕ):ℝ)+2 ≤ Z) :
    blockCost T l (productWindow s a b x y) ≤
      (1/(l.totient:ℝ)) * (320*Z^2*N/Z^40) := by
  have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have h := saving_numeric (by positivity : 0 ≤ (M:ℝ)) (by positivity : 0 ≤ (K:ℝ))
    hn hr' hp hM hK hR hL
  refine (product_sieve hr hl hT s a b hm hk hs hz.le ha hb x y hxy).trans ?_
  unfold sieveConstant
  calc
    _ = 32*Z*(((Nat.log 2 K:ℕ):ℝ)+2) *
        (Z^40*(√(M:ℝ)+R)*(√(K:ℝ)+R)*(√(M:ℝ)*√(K:ℝ))) /
        (Z^40*R*l.totient) := by field_simp; ring
    _ ≤ 32*Z*Z*(10*N*R)/(Z^40*R*l.totient) := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hlog (by positivity)) h (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end SpectralChen.LargeSieve
end
end
