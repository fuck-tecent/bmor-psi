import Conjectures.Goldbach.ZwsSharp.Dispersion
import Conjectures.Goldbach.ZwsSharp.Liouville

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: BoxData, BoxFamily, BoxEnergy, BoxScale. Grouped and scoped for this proof. -/
/- BoxData.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped ComplexConjugate Classical

structure Star (N Q : ℕ) where
  r : ℕ
  ξ : DirichletCharacter ℂ r
  valid : r = N+1 ∨ (1 < r ∧ r ≤ Q ∧ ξ.IsPrimitive)

abbrev PrimitiveIndex := Σ r : ℕ, DirichletCharacter ℂ r

def cutoff (C N : ℕ) := ⌊(log N)^C⌋₊

def SmallAt (N Q A : ℕ) (δ : ℝ) (S : Star N Q) : Prop :=
  ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
    1 < r → r ≤ Q → χ.IsPrimitive → (⟨r,χ⟩ : PrimitiveIndex) ≠ ⟨S.r,S.ξ⟩ →
      ∀ x : ℕ, (N:ℝ)^δ ≤ x → x ≤ N →
        ‖∑ p ∈ Icc 1 x with p.Prime, χ p‖ ≤ x/(log N)^A

def SmallInput : Prop :=
  ∀ (C A : ℕ) (δ : ℝ), 0 < δ →
    ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, SmallAt N (cutoff C N) A δ (S N)

def single (x y m : ℕ) : ℝ := if m ∈ Ioc x y ∧ m.Prime then 1 else 0

def rectangle (x y : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Ioc x y with p.Prime ∧ p ∣ m, a (m/p)

structure IsBox (N : ℕ) (δ B : ℝ) (f : ℕ → ℝ) : Prop where
  bounded : ∀ m ∈ center N, |f m| ≤ B
  rough : ∀ m ∈ center N, f m ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ m → (N:ℝ)^δ ≤ p
  shape : (∃ x y : ℕ, x ≤ y ∧ y ≤ N ∧ ∀ m ∈ center N, f m = single x y m) ∨
    (∃ (x y : ℕ) (a : ℕ → ℝ), x ≤ y ∧ y ≤ N ∧ (N:ℝ)^δ ≤ (x:ℝ)+1 ∧
      (∀ u ∈ Icc 1 N, |a u| ≤ B ∧ (a u ≠ 0 → (N:ℝ)^δ ≤ u)) ∧
      ∀ m ∈ center N, f m = rectangle x y a m)

def amplitude {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) : ℝ :=
  (conj (S.ξ N) * ∑ m ∈ center N, (f m:ℂ)*S.ξ m).re / volume N

def residual {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  (∑ m ∈ center N, if q ∣ N-m then f m else 0) -
    ((∑ m ∈ center N, f m) + if S.r ∣ q then volume N * amplitude S f else 0) / q.totient

def weightedError {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ q ∈ moduli N, (q.divisors.card:ℝ)^j * |residual S f q|

def IsFamily (N : ℕ) (δ B : ℝ) (J : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (g : ℕ → ℕ → ℝ), (s.card:ℝ) ≤ (log N)^J ∧
    (∀ i ∈ s, IsBox N δ B (g i)) ∧
    ∀ m ∈ center N, f m = ∑ i ∈ s, g i m

def Uniform : Prop :=
  ∀ (A j : ℕ) (δ B : ℝ), 0 < δ → 1 ≤ B →
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsBox N δ B f →
        weightedError (S N) f j ≤ N/(log N)^A

end SpectralChen.Boxes
end
end


/- BoxFamily.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped ComplexConjugate Classical Topology

variable {N Q : ℕ}

theorem amplitude_bound (S : Star N Q) (f : ℕ → ℝ) {C : ℝ}
    (hN : 1 < N) (hf : (∑ m ∈ center N, |f m|) ≤ C*volume N) :
    |amplitude S f| ≤ C := by
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume
    positivity
  rw [amplitude,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (S.ξ.norm_le_one _)).trans ?_
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hf)
  intro m _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (S.ξ.norm_le_one _)

theorem family_residual (S : Star N Q) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ m ∈ center N, f m = ∑ i ∈ s, g i m) (q : ℕ) :
    residual S f q = ∑ i ∈ s, residual S (g i) q := by
  have hp : (∑ m ∈ center N, if q ∣ N-m then f m else 0) =
      ∑ i ∈ s, ∑ m ∈ center N, if q ∣ N-m then g i m else 0 := by
    rw [sum_comm (s:=s)]
    refine sum_congr rfl fun m hm => ?_
    rw [hf m hm]
    split <;> simp_all only [sum_const_zero]
  have hs : (∑ m ∈ center N, f m) = ∑ i ∈ s, ∑ m ∈ center N, g i m := by
    rw [sum_comm (s:=s)]
    exact sum_congr rfl hf
  have ha : amplitude S f = ∑ i ∈ s, amplitude S (g i) := by
    have ht : (∑ m ∈ center N, (f m:ℂ)*S.ξ m) =
        ∑ i ∈ s, ∑ m ∈ center N, (g i m:ℂ)*S.ξ m := by
      rw [sum_comm (s:=s)]
      refine sum_congr rfl fun m hm => ?_
      rw [hf m hm,Complex.ofReal_sum,sum_mul]
    simp only [amplitude,ht,mul_sum,Complex.re_sum,sum_div]
  unfold residual
  rw [hp, hs, ha]
  by_cases h : S.r ∣ q <;>
    simp [h, mul_sum, sum_sub_distrib, ← sum_div, sum_add_distrib, add_div]

theorem weighted_family (S : Star N Q) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ m ∈ center N, f m = ∑ i ∈ s, g i m) (j : ℕ) :
    weightedError S f j ≤ ∑ i ∈ s, weightedError S (g i) j := by
  unfold weightedError
  rw [sum_comm (s:=s)]
  refine sum_le_sum fun q _ => ?_
  rw [family_residual S f s g hf, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem Uniform.family (h : Uniform) (A j J : ℕ) (δ B : ℝ) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsFamily N δ B J f →
        weightedError (S N) f j ≤ N/(log N)^A := by
  obtain ⟨C,S,ht,he⟩ := h (A+J) j δ B hδ hB
  refine ⟨C,S,ht,?_⟩
  filter_upwards [he,eventually_ge_atTop 2] with N hN hp
  intro f hf
  obtain ⟨s,g,hs,hg,hf⟩ := hf
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hp)
  refine (weighted_family _ _ _ _ hf j).trans ?_
  refine (sum_le_sum fun i hi => hN _ (hg i hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ)/(log N)^(A+J))).trans_eq ?_
  rw [pow_add]
  field_simp

theorem Uniform.estimate (h : Uniform) (f : Sample) {δ B C : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (hf : ∀ᶠ N in evenInfinity, IsFamily N δ B J (f N))
    (hm : ∀ᶠ N in evenInfinity, (∑ m ∈ center N, |f N m|) ≤ C*volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
      Tendsto (normError (error f r E)) evenInfinity (𝓝 0) := by
  obtain ⟨D,S,ht,he⟩ := h.family 3 2 J δ B hδ hB
  have hi : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  refine ⟨fun N => (S N).r,fun N => amplitude (S N) (f N),ht.mono_left hi,?_,?_⟩
  · filter_upwards [hm,eventually_even_ge 2] with N hN hn
    exact amplitude_bound _ _ hn hN
  · have hl := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left hi
    apply bounded_zero ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hl)
    filter_upwards [hf,he.filter_mono hi,eventually_even_ge 2] with N hN hp hn
    have hb := hp (f N) hN
    have hv := H_pos hn
    have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    have hu : (N:ℝ)/(2*log N^2) ≤ H N :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (singularSeries_lower N)) (by positivity)
    change |weightedError (S N) (f N) 2 / H N| ≤ 2/log N
    rw [abs_of_nonneg (by unfold weightedError; positivity)]
    exact (div_le_div₀ (by positivity) hb (by positivity) hu).trans_eq
      (by field_simp)

end SpectralChen.Boxes
end
end


/- BoxEnergy.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve
open scoped Classical

def charge (s : Finset ℕ) (a : ℕ → ℂ) := ∑ i ∈ s, ‖a i‖^2

theorem charge_nonneg (s : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ charge s a :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem charge_mono {s t : Finset ℕ} (h : s ⊆ t) (a : ℕ → ℂ) : charge s a ≤ charge t a :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem split_charge (s : Finset ℕ) (a : ℕ → ℂ) (y : ℕ → ℕ) (p : ℕ) :
    charge (before s y p) a + charge (after s y p) a = charge s a :=
  sum_filter_add_sum_filter_not s (fun d => y d < p) _

theorem prefix_energy (T : Finset ℕ+) (l : ℕ) (S U : Finset ℕ) (a b : ℕ → ℂ)
    (y : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ s ⊆ S, ∀ t ⊆ U, blockCost T l (rectangular s t a b) ≤
      C * (√(charge s a)*√(charge t b))) (k : ℕ)
    {s t : Finset ℕ} (hs : s ⊆ S) (ht : t ⊆ U)
    {x : ℕ} (hx : ∀ i ∈ t, x ≤ i ∧ i < x+2^k) :
    blockCost T l (prefixSum s t a b y) ≤ ((k:ℝ)+1)*C*(√(charge s a)*√(charge t b)) := by
  induction k generalizing s t x with
  | zero =>
    rw [prefix_single s t a b y (x:=x) (by intro i hi; have h := hx i hi; simp at h; omega)]
    refine (hr _ ((filter_subset _ _).trans hs) _ ht).trans ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (charge_mono (filter_subset _ _) a)) (by positivity)) hC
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
    have hc : √(charge s₁ a)*√(charge t₁ b) + √(charge s₂ a)*√(charge t₂ b) ≤
        √(charge s a)*√(charge t b) := by
      rw [← split_charge s a y p, ← split_charge t b id p]
      exact sqrt_pair (charge_nonneg _ _) (charge_nonneg _ _) (charge_nonneg _ _) (charge_nonneg _ _)
    have hd : √(charge s₂ a)*√(charge t₁ b) ≤ √(charge s a)*√(charge t b) := by
      exact mul_le_mul (sqrt_le_sqrt (charge_mono hs₂ a))
        (sqrt_le_sqrt (charge_mono ht₁ b)) (by positivity) (by positivity)
    rw [prefix_split s t a b y p]
    refine (blockCost_add _ _ _ _).trans (add_le_add
      ((blockCost_add _ _ _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans ?_)
    rw [← mul_add, Nat.cast_succ]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hd hC)).trans_eq (by ring)

theorem sieve_charge (M R : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :
    √(((2*(R:ℝ))^2 + 4*π*M) * ∑ i ∈ s, ‖a i‖^2) ≤
      4*(√(M:ℝ)+R)*√(charge s a) := by
  rw [sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_sqrt (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg M),
    mul_nonneg (sqrt_nonneg (M:ℝ)) (Nat.cast_nonneg R)]

theorem rectangle_energy {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s t : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : ∀ n ∈ s, n ≤ M) (ht : ∀ n ∈ t, n ≤ K) :
    blockCost T l (rectangular s t a b) ≤
      sieveConstant M K R l 1 * (√(charge s a)*√(charge t b)) := by
  refine (bilinear hR hl hT s t a b hM hK hs ht).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (sieve_charge M R s a) (sieve_charge K R t b)
      (by positivity) (by positivity)) (by positivity :
        0 ≤ (R:ℝ)*l.totient)).trans_eq ?_
  unfold sieveConstant
  ring

theorem product_energy {T : Finset ℕ+} {R l : ℕ} (hR : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : charge s a ≤ M*Z^2) (hb : charge (Icc 1 K) b ≤ K*Z^2)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K) :
    blockCost T l (productWindow s a b x y) ≤
    2*((Nat.log 2 K:ℕ)+2:ℝ)*sieveConstant M K R l 1 * ((√(M:ℝ)*Z)*(√(K:ℝ)*Z)) := by
  let C := sieveConstant M K R l 1
  have hC : 0 ≤ C := by unfold C sieveConstant; positivity
  have h (z : ℕ → ℕ) : blockCost T l (prefixSum s (Icc 1 K) a b z) ≤
      (((Nat.log 2 K:ℕ):ℝ)+2)*C*((√(M:ℝ)*Z)*(√(K:ℝ)*Z)) := by
    have hx : ∀ i ∈ Icc 1 K, 1 ≤ i ∧ i < 1+2^(Nat.log 2 K+1) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      omega
    refine (prefix_energy T l s (Icc 1 K) a b z hC ?_ (Nat.log 2 K+1)
      (Subset.refl _) (Subset.refl _) hx).trans ?_
    · exact fun t ht u hu => rectangle_energy hR hl hT t u a b hM hK
        (fun i hi => (mem_Icc.mp (hs (ht hi))).2) (fun i hi => (mem_Icc.mp (hu hi)).2)
    · rw [Nat.cast_add,Nat.cast_one,show ∀ i : ℝ, i+1+1=i+2 by intro; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha' := sqrt_le_sqrt ha
      have hb' := sqrt_le_sqrt hb
      rw [sqrt_mul (by positivity),sqrt_sq hz.le] at ha' hb'
      exact mul_le_mul ha' hb' (by positivity) (by positivity)
  rw [productWindow_eq s a b x y hxy]
  exact (blockCost_sub _ _ _ _).trans ((add_le_add (h y) (h x)).trans_eq (by unfold C; ring))

theorem energy_power {T : Finset ℕ+} {R l : ℕ} (hr : 0 < R) (hl : 0 < l)
    (hT : ∀ d ∈ T, R ≤ (d:ℕ) ∧ (d:ℕ) ≤ 2*R)
    (s : Finset ℕ) (a b : ℕ → ℂ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K)
    (hs : s ⊆ Icc 1 M) {Z : ℝ} (hz : 0 < Z)
    (ha : charge s a ≤ M*Z^2) (hb : charge (Icc 1 K) b ≤ K*Z^2)
    (x y : ℕ → ℕ) (hxy : ∀ d ∈ s, x d ≤ y d ∧ y d ≤ K)
    {N : ℝ} (hn : 0 ≤ N) (hp : (M:ℝ)*K ≤ 2*N)
    (hM : Z^80*M ≤ 2*N) (hK : Z^80*K ≤ 2*N)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    (hlog : ((Nat.log 2 K:ℕ):ℝ)+2 ≤ Z) :
    blockCost T l (productWindow s a b x y) ≤
      (1/(l.totient:ℝ)) * (320*Z^3*N/Z^40) := by
  have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have h := saving_numeric (by positivity : 0 ≤ (M:ℝ)) (by positivity : 0 ≤ (K:ℝ))
    hn hr' hp hM hK hR hL
  refine (product_energy hr hl hT s a b hm hk hs hz ha hb x y hxy).trans ?_
  unfold sieveConstant
  calc
    _ = 32*Z^2*(((Nat.log 2 K:ℕ):ℝ)+2) *
        (Z^40*(√(M:ℝ)+R)*(√(K:ℝ)+R)*(√(M:ℝ)*√(K:ℝ))) /
        (Z^40*R*l.totient) := by field_simp; ring
    _ ≤ 32*Z^2*Z*(10*N*R)/(Z^40*R*l.totient) := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hlog (by positivity)) h (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end SpectralChen.Boxes
end
end


/- BoxScale.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real LargeSieve SpectralChen.Matrix Mixed Filter
open scoped Classical

structure Frame (N : ℕ) (Z W : ℝ) : Prop where
  hn : 16 ≤ N
  hz : 1000 ≤ Z
  hw : Z^500 ≤ W
  room : W^2000 ≤ N
  hR : ∀ q ∈ moduli N, W^80*(q:ℝ)^2 ≤ N
  ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ W
  hlog : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ Z
  hsum : (1+log N)^4 ≤ Z

variable {N : ℕ} {Z W : ℝ}

namespace Frame

theorem zpos (p : Frame N Z W) : 0 < Z := by linarith [p.hz]
theorem zone (p : Frame N Z W) : 1 ≤ Z := by linarith [p.hz]
theorem zw (p : Frame N Z W) : Z ≤ W :=
  (le_self_pow₀ p.zone (by decide : (500:ℕ) ≠ 0)).trans p.hw
theorem wone (p : Frame N Z W) : 1 ≤ W := p.zone.trans p.zw
theorem wpos (p : Frame N Z W) : 0 < W := p.zpos.trans_le p.zw
theorem npos (p : Frame N Z W) : 0 < N := (by have := p.hn; omega)
theorem tauN (p : Frame N Z W) : tau N ≤ W := p.ht N p.npos le_rfl
theorem hL (p : Frame N Z W) : 0 ≤ log N := log_nonneg (by exact_mod_cast p.npos)
theorem log_one (p : Frame N Z W) : 1+log N ≤ Z :=
  (le_self_pow₀ (by linarith [p.hL] : 1 ≤ 1+log N) (by decide : (4:ℕ) ≠ 0)).trans p.hsum

theorem log_two (p : Frame N Z W) : (1+log N)^2 ≤ Z :=
  (pow_le_pow_right₀ (by linarith [p.hL] : 1 ≤ 1+log N) (by decide : 2 ≤ 4)).trans p.hsum

theorem harmonic (p : Frame N Z W) :
    (∑ d ∈ Icc 1 N, 1 / (d.totient:ℝ)) ≤ Z := (totient_harmonic N).trans p.log_two

theorem logs_size (p : Frame N Z W) : ((logs N).card:ℝ) ≤ Z := by
  simp only [logs, card_range, Nat.cast_add, Nat.cast_one]
  linarith [p.hlog]

theorem tau_cut (p : Frame N Z W) {M : ℕ} (hM : M ≤ N) :
    (∑ n ∈ Icc 1 M, tau n ^ 2) ≤ M*Z := by
  have hz := p.zpos
  by_cases hm : M = 0
  · simp [hm]
  refine (tau_moment M 2).trans ?_
  have h₁ := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  have h₂ := log_le_log (by positivity : 0 < (M:ℝ)) (by exact_mod_cast hM : (M:ℝ) ≤ N)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (add_le_add_right h₂ 1) 4).trans p.hsum) (by positivity)

end Frame

def powerIndex (δ : ℝ) := min (δ/2000) Mixed.exponent

theorem power_pos {δ : ℝ} (hδ : 0 < δ) : 0 < powerIndex δ :=
  lt_min (by positivity) exponent_pos

theorem large_log_scale (D : ℕ) (hd : 10 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      1000 ≤ (log N)^D ∧ ((Nat.log 2 N : ℕ):ℝ)+2 ≤ (log N)^D ∧
      (1+log N)^4 ≤ (log N)^D := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (1000+(log 2)⁻¹))] with N hN
  change 1000+(log 2)⁻¹ ≤ log N at hN
  have hx : 0 < log 2 := log_pos (by norm_num)
  have hi : 0 < (log 2)⁻¹ := by positivity
  have hp : 1 ≤ log N := by linarith
  have h := Real.natLog_le_logb N 2
  rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at h
  have h₁ : 1+log N ≤ (log N)^2 := by nlinarith
  exact ⟨(by linarith : 1000 ≤ log N).trans (le_self_pow₀ hp (by omega)),
    (by nlinarith : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ (log N)^2).trans
      (pow_le_pow_right₀ hp (by omega)),
    (pow_le_pow_left₀ (by linarith) h₁ 4).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hp (by omega))⟩

theorem frame_eventually {δ : ℝ} (hδ : 0 < δ) (D : ℕ) (hd : 10 ≤ D) :
    ∀ᶠ N : ℕ in atTop, Frame N ((log N)^D) ((N:ℝ)^powerIndex δ) := by
  filter_upwards [large_log_scale D hd, tau_subpower (power_pos hδ),
    log_loss_eventually (D*500) one_pos (power_pos hδ),eventually_ge_atTop 16]
    with N h ht hg hn
  have hp : 1 ≤ (N:ℝ) := by norm_cast; omega
  have hL := log_nonneg hp
  have hi := min_le_right (δ/2000) Mixed.exponent
  refine ⟨hn,h.1,?_,?_,?_,ht,h.2.1,h.2.2⟩
  · rw [one_mul] at hg
    rw [← pow_mul]
    exact (pow_le_pow_left₀ hL (by linarith : log N ≤ 1+log N) _).trans hg
  · rw [← rpow_natCast _ 2000, ← rpow_mul (by positivity)]
    refine (rpow_le_rpow_of_exponent_le hp ?_).trans_eq (rpow_one _)
    unfold powerIndex
    push_cast
    unfold Mixed.exponent Wave.gap at hi ⊢
    linarith
  · intro q hq
    have hq' := mem_filter.mp hq
    have hx := pow_of_len (show 2 ≤ N by omega) (mem_Icc.mp hq'.1).1 hq'.2.2
    refine exponent_bound (by omega) hx ?_
    unfold powerIndex
    push_cast
    unfold Mixed.exponent Wave.gap at hi ⊢
    linarith

end SpectralChen.Boxes
end
end
