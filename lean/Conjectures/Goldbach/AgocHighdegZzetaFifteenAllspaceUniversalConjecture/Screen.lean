import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Selberg
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Window

/- Adapted from @zhengjieji, Seven, Part 027 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/

open Seven
section
open scoped Matrix.Norms.L2Operator ComplexOrder Classical BigOperators
open Matrix Finset
open NumberField CMGold Filter
namespace Fifteen
noncomputable section
namespace ConeSelection
open Fifteen.WedgeGrid Fifteen.Screen Fifteen.Window

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

variable {m T h n d l r u : ℕ} {z : O} {ε δ c C t : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {W A J : Finset (Ideal O)} {V : Type*} (a : V → O) (j : Fin 5)

def stencil (v : V) (P : Ideal O) : SelField P :=
  -selRes P (a v + shiftedPosition z q.b₀ j)

def selDiff (n d : ℕ) (W A : Finset (Ideal O)) (x : Γ n) :=
  q.selMask n d (W ∪ A) j x - primeDensity A * q.selMask n d W j x

lemma selMask_binary (hn : h+4*d<n) (J : Finset (Ideal O)) (x : Γ n) :
    q.selMask n d J j x = 0 ∨ q.selMask n d J j x = 1 := by
  by_cases hx : x ∈ (slideCell h (d+d) q.n).image (gridMap n)
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    rw [q.selMask_val hn J j ht]
    split <;> simp
  · exact Or.inl (sum_eq_zero (fun t ht =>
      ite_eq_right (fun he => hx (mem_image.mpr ⟨t,ht,he⟩))))

lemma selDiff_le (hn : h+4*d<n) (hp : ∀ P ∈ A, Prime P) (W : Finset (Ideal O)) (x : Γ n) :
    |q.selDiff j n d W A x| ≤ 1 := by
  have h₁ : survive SelField A = primeDensity A :=
    prod_congr rfl fun P hP => by rw [selField_card (hp P hP)]
  have h₂ := survive_bounds SelField A
  rw [h₁] at h₂
  rw [selDiff,abs_le]
  have := h₂.1
  have := h₂.2
  rcases q.selMask_binary j hn W x with h₃|h₃ <;>
    rcases q.selMask_binary j hn (W ∪ A) x with h₄|h₄ <;>
    rw [h₃,h₄] <;> constructor <;> linarith

lemma mask_stencil (hn : h+4*d<n) (hp : ∀ P ∈ J, Prime P)
    (ha : ∀ v, ht (a v) ≤ d) {x : O × CubeDraw l u} (hx : selPoint x ∈ slideCell h d q.n)
    (v : V) :
    q.selMask n d J j (selCenter n x + gridMap n (a v)) =
      selAvoid J selBase (q.stencil a j) x v := by
  let t := selPoint x + a v
  have h₁ : ht (-a v) ≤ d := by rw [ht_neg]; exact ha v
  have h₂ : t ∈ slideCell h (d+d) q.n := by simpa only [sub_neg_eq_add] using slideCell_sub hx h₁
  have h₃ : selCenter n x + gridMap n (a v) = gridMap n t :=
    (map_add (gridMap n) (selPoint x) (a v)).symm
  have he (P) (hP : P ∈ J) : selBase x P = q.stencil a j v P ↔ t+shiftedPosition z q.b₀ j ∈ P := by
    unfold selBase stencil
    rw [← add_eq_zero_iff_eq_neg,← map_add,← add_assoc,selRes_zero (hp P hP)]
  rw [h₃,q.selMask_val hn J j h₂]
  symm
  split
  · rename_i h
    refine prod_eq_one fun P hP => ?_
    simp [he P hP,h P hP]
  · rename_i h
    push Not at h
    obtain ⟨P,hP,h⟩ := h
    exact prod_eq_zero hP (by simp [he P hP,h])

lemma diff_stencil (hn : h+4*d<n) (hp : ∀ P ∈ W ∪ A,Prime P) (hd : Disjoint W A)
    (ha : ∀ v, ht (a v) ≤ d) {x : O × CubeDraw l u} (hx : selPoint x ∈ slideCell h d q.n)
    (v : V) :
    q.selDiff j n d W A (selCenter n x + gridMap n (a v)) =
      localWeight W A selBase (q.stencil a j) x v := by
  have h₁ : survive SelField A = primeDensity A :=
    prod_congr rfl fun P hP => by rw [selField_card (hp P (mem_union_right _ hP))]
  rw [selDiff,q.mask_stencil a j hn hp ha hx,
    q.mask_stencil a j hn (J:=W) (fun P hP => hp P (mem_union_left _ hP)) ha hx,localWeight,h₁,
    selAvoid,prod_union hd,selAvoid,selAvoid]
  ring

variable [Fintype V] [DecidableEq V] [Nonempty V]

theorem screen_bad (hn : h+4*d<n) (hp : ∀ P ∈ W ∪ A,Prime P) (hd : Disjoint W A)
    (ha : ∀ v, ht (a v) ≤ d) (hl : 0<l) (hd' : 0<d)
    (B : Matrix V V ℂ) (hB : ‖B‖ ≤ 1)
    (hr : 100 ≤ r)
    (hc : ∀ P ∈ A, ∀ c, ‖weight (hit (q.stencil a j) P c)*B‖^2 ≤ 1/(r:ℝ)^2000)
    (hV : Real.log (Fintype.card V : ℝ) ≤ (r:ℝ)^10)
    (hA : (∑ P ∈ W ∪ A, 1/(Ideal.absNorm P:ℝ)) ≤ (r:ℝ)^2)
    (hcrt : ∀ e ⊆ W ∪ A, e.card ≤ r^600 → CRTApprox (q.selSamples d l u) (q.selPay d)
      SelField selBase e (Real.exp (-((r:ℝ)^600)))) :
    (∑ x ∈ q.selCenters d n, bad (gridMap n ∘ a) B (q.selDiff j n d W A) (1/(r:ℝ)^5) x) ≤
      q.selPrice d l u * Real.exp (-((r:ℝ)^300)) := by
  have hA' : (∑ P ∈ W ∪ A,1/(Fintype.card (SelField P):ℝ)) ≤ (r:ℝ)^2 :=
    le_trans (le_of_eq (sum_congr rfl (fun P hP => by rw [selField_card (hp P hP)]))) hA
  have h₁ := bad_mass (q.stencil a j) r hr B hB hd hc hV hA' (Real.exp_pos _).le le_rfl
    (fun x _ => q.selPay_nonneg d x) hcrt
  let f (x : Γ n) := fun v => q.selDiff j n d W A (x + gridMap n (a v))
  have he (x) (_ : x ∈ q.selSamples d l u) (hx : x.1 + cubeSum x.2 ∈ slideCell h d q.n)
      (_ : x.1 + cubeSum x.2 ∈ q.lattice) :
      f (selCenter n x) = localWeight W A selBase (q.stencil a j) x :=
    funext (q.diff_stencil a j hn hp hd ha hx)
  exact (q.sel_dom f _ he (by omega) hl hd' (fun w => if 1/(r:ℝ)^5 ≤ ‖block B w‖
    then 1 else 0) (by intro; split <;> norm_num)).trans
      (mul_le_mul_of_nonneg_left h₁ (q.selPrice_pos hd').le)

omit [Fintype V] [DecidableEq V] [Nonempty V] in
lemma screen_price (g : UnitGridChoice q) (he : 0 < ε) (he' : ε ≤ 1/1000) (hT : 0 < T)
    (n : ℕ) [Fintype (Γ n)] (hsize : (h:ℝ) + 2*(d+(u:ℝ)*l) ≤ 11/10 * g.n) :
    q.selPrice d l u ≤ totalMass (q.F n) / q.density := by
  let _ : Finite (Γ g.n) := g.finite
  let _ : Fintype (Γ g.n) := Fintype.ofFinite _
  have hρ := q.density_pos hT
  have h₁ := mul_le_mul_of_nonneg_right (q.selPrice_card g.level hsize) hρ.le
  have h₂ := q.F_mass_lower hT he he' g.level g.size
  rw [le_div_iff₀ hρ,q.F_mass,← q.F_mass (n := g.n)]
  linarith only [h₁,h₂,mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (q.Δ g.n)))]

set_option maxRecDepth 4096 in
omit [Fintype V] [DecidableEq V] [Nonempty V] in
lemma screen_crt (q : ConeSelection m z ε δ c C (scaleT t) h S)
    (ht : 100000 ≤ t^100) (ht' : 1 ≤ t)
    (hK : geoConst K ≤ Real.exp (0.0001*t^100))
    (hs : shellBudget (scaleT t) ≤ Real.exp (0.001 * slideBudget t))
    (hr : (r:ℝ)^600 ≤ t)
    (hp : ∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp t ∧ P ∉ q.selFixed)
    (e : Finset (Ideal O)) (he : e ⊆ J) (hc : e.card ≤ r^600) :
    CRTApprox (q.selSamples (inner t) (smooth t) draws) (q.selPay (inner t)) SelField selBase e
      (Real.exp (-((r:ℝ)^600))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := smooth_crt t ht hK
  refine q.selCRT (fun _ hP => (hp _ (he hP)).1)
    (disjoint_left.mpr fun _ hP => (hp _ (he hP)).2.2) h₁ h₂ h₃ ?_
      (h₄.trans (Real.exp_le_exp.mpr (neg_le_neg (hr.trans (le_self_pow₀ ht' (by decide))))))
  have hu : (e.card:ℝ) ≤ t := le_trans (by exact_mod_cast hc : (e.card:ℝ) ≤ (r:ℝ)^600) hr
  have h₅ : (∏ P ∈ e, (Ideal.absNorm P:ℝ)) ≤ Real.exp (t^100) := by
    refine (prod_le_prod₀ (fun _ _ => by positivity)
      (fun P hP => (hp _ (he hP)).2.1)).trans ?_
    rw [prod_const,← Real.exp_nat_mul,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ ht' (by decide))
  have hf : Real.exp (0.9979*t^100) ≤ (baseBox t:ℝ) := slide_floor (by linarith) (by linarith)
  have h₆ : (∏ P ∈ e, (Ideal.absNorm P:ℝ)) * splitB q.D * q.lattice.index <
      (baseBox t:ℝ)^8 := by
    rw [mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul h₅ ((fixed_level q).trans hs) (by positivity)
      (Real.exp_pos _).le) (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hf 8))
    rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_lt_exp,slideBudget]
    push_cast
    linarith only [ht]
  exact_mod_cast h₆

/-- A test vector with a sampled local synthesis and a spatial approximation. -/
def ScreenTest (n : ℕ) [Fintype (Γ n)] (t : ℝ) (r : ℕ) (j : Fin 5) (A : Finset (Ideal O))
    (H : ℝ) (g : Γ n → ℂ) : Prop :=
  let M := totalMass (q.F n)
  let p := q.density
  ∃ (V : Type) (_g : AddCommGroup V) (_f : Fintype V) (_d : DecidableEq V)
    (a : V → O) (B : Matrix V V ℂ) (g' : Γ n → ℂ),
    ‖B‖ ≤ 1 ∧
    (∀ P ∈ A, ∀ c, ‖weight (hit (q.stencil a j) P c)*B‖^2 ≤ 1/(r:ℝ)^8000) ∧
    Real.log (Fintype.card V : ℝ) ≤ (r:ℝ)^40 ∧
    (∀ v,ht (a v) ≤ inner t) ∧
    (∀ x ∉ q.selCenters (inner t) n, ∀ v,g' (x + gridMap n (a v)) = 0) ∧
    (∑ x,‖g x‖^2) ≤ H*M*p ∧
    (∑ x,‖g x-g' x‖^2) ≤ H*M*p/(r:ℝ)^20 ∧
    (∑ x,‖g' x‖^4) ≤ Real.exp ((r:ℝ)^400)*H^2*M*p^3 ∧
    leakage (gridMap n ∘ a) B g ≤ 2/(r:ℝ)^20 * ∑ x,‖g x‖^2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem screen_single (m : ℕ) (z : O) (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ)
    (c C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (b : UnitGridChoice q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ {r : ℕ}, 100 ≤ r → (r:ℝ)^2400 ≤ t →
        ∀ {W A : Finset (Ideal O)}, Disjoint W A →
        (∀ P ∈ W ∪ A, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp t ∧ P ∉ q.selFixed) →
        (∑ P ∈ W ∪ A, 1/(Ideal.absNorm P:ℝ)) ≤ (r:ℝ)^8 →
        ∀ (j : Fin 5) {H : ℝ}, 0 < H → ∀ (g : Γ n → ℂ), q.ScreenTest n t r j A H g →
        |(∑ x, q.selMask n (inner t) (W ∪ A) j x * ‖g x‖^2) -
          primeDensity A * (∑ x, q.selMask n (inner t) W j x * ‖g x‖^2)| ≤
          20*H*totalMass (q.F n)*q.density/(r:ℝ)^10 := by
  filter_upwards [grid_volume hδ,scaleT_log,slide_price_budget,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hvol hT hs ht' ht hK q b n inst hn r hr hrt W A hd hp hA j H hH g hg
  obtain ⟨V,hVg,hVf,hVd,a,B,g',hB,hc,hV,ha,hS,hg,he₂,hf,hl⟩ := hg
  have hrr : 100 ≤ r^4 := hr.trans (le_self_pow₀ (by omega) (by decide))
  have ht₁ : ((r^4:ℕ):ℝ)^600 ≤ t := by rw [Nat.cast_pow,← pow_mul]; exact hrt
  have hn' := (inner_size ht hT.2.1 b.lo).trans_le hn
  obtain ⟨hi,hsm,_⟩ := smooth_crt t ht hK
  have hu := q.screen_bad a j hn' (fun _ hP => (hp _ hP).1) hd ha hsm hi B hB hrr
    (by rw [Nat.cast_pow,← pow_mul]; exact hc)
    (by rw [Nat.cast_pow,← pow_mul]; exact hV) (by rw [Nat.cast_pow,← pow_mul]; exact hA)
    (screen_crt q ht ht' hK hs ht₁ hp)
  have hp' := q.density_pos hT.1
  have h₁ := q.screen_price b he he' hT.1 n
    (hvol (n:=b.n) (by linarith only [b.lo,sq_nonneg (unitRoom (scaleT t))]))
  have hm := (q.selPrice_pos (l:=smooth t) (r:=draws) hi).le.trans h₁
  rw [le_div_iff₀ hp',zero_mul] at hm
  have hh := hu.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  simp only [Nat.cast_pow,← pow_mul] at hh
  have h₂ := Screen.global (gridMap n ∘ a) B (q.selDiff j n (inner t) W A) g g'
    (show 2 ≤ (r:ℝ) by exact_mod_cast (show 2 ≤ r by omega))
    hH hm hp' (q.selCenters (inner t) n)
    (q.selDiff_le j hn' (fun _ hP => (hp _ (mem_union_right _ hP)).1) W) hS hh
    hg he₂ hf hl
  simp only [selDiff,sub_mul,sum_sub_distrib,mul_assoc (primeDensity A),← Finset.mul_sum] at h₂
  exact h₂

open Real

def screenRadius (L : ℕ) := ⌈exp L⌉₊
def prior (J : Finset (Ideal O)) (a : ℝ) :=
  J.filter fun P => Real.log (Ideal.absNorm P) < a
def strip (J : Finset (Ideal O)) (a b : ℝ) :=
  J.filter fun P => a ≤ Real.log (Ideal.absNorm P) ∧ Real.log (Ideal.absNorm P) < b
def screenPrefix (J : Finset (Ideal O)) (L : ℕ) := prior J ((L:ℝ)^1000)
def screenLayer (J : Finset (Ideal O)) (L : ℕ) :=
  strip J ((L:ℝ)^1000) (((L+1:ℕ):ℝ)^1000)

lemma prior_mem {P : Ideal O} {a : ℝ} :
    P ∈ prior J a ↔ P ∈ J ∧ Real.log (Ideal.absNorm P) < a := mem_filter
lemma strip_mem {P : Ideal O} {a b : ℝ} :
    P ∈ strip J a b ↔ P ∈ J ∧ a ≤ Real.log (Ideal.absNorm P) ∧
      Real.log (Ideal.absNorm P) < b := mem_filter

lemma prefix_disjoint (J : Finset (Ideal O)) (L : ℕ) :
    Disjoint (screenPrefix J L) (screenLayer J L) := by
  have he (a b : ℝ) : Disjoint (prior J a) (strip J a b) :=
    disjoint_left.mpr fun _ h h' => ((prior_mem.mp h).2).not_ge (strip_mem.mp h').2.1
  exact he _ _

lemma prefix_succ (J : Finset (Ideal O)) (L : ℕ) :
    screenPrefix J (L+1) = screenPrefix J L ∪ screenLayer J L := by
  have he (a b : ℝ) (h : a ≤ b) : prior J b = prior J a ∪ strip J a b := by
    ext P
    simp only [prior_mem,strip_mem,mem_union]
    constructor
    · rintro ⟨hP,h₁⟩
      exact (lt_or_ge (Real.log (Ideal.absNorm P)) a).imp
        (fun h₂ => ⟨hP,h₂⟩) (fun h₂ => ⟨hP,h₂,h₁⟩)
    · rintro (⟨hP,h₁⟩|⟨hP,_,h₁⟩)
      · exact ⟨hP,h₁.trans_le h⟩
      · exact ⟨hP,h₁⟩
  exact he _ _ (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ L) _)

private lemma density_point {x : ℝ} (hx : 2 ≤ x) :
    exp (-(2*(1/x))) ≤ 1-1/x := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < 1-1/x := sub_pos.mpr ((div_lt_iff₀ h₁).mpr (by linarith))
  rw [← Real.le_log_iff_exp_le h₂]
  have h₃ := Real.log_le_sub_one_of_pos (inv_pos.mpr h₂)
  rw [Real.log_inv] at h₃
  have h₄ : (1-1/x)⁻¹-1 ≤ 2*(1/x) := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ h₂]
    field_simp
    nlinarith
  linarith

lemma density_lower (hp : ∀ P ∈ J,Prime P) :
    exp (-(2*∑ P ∈ J,1/(Ideal.absNorm P:ℝ))) ≤ primeDensity J := by
  rw [Finset.mul_sum,← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun P hP => density_point (by exact_mod_cast two_le_absNorm_of_prime (hp P hP)))

lemma prefix_weight (J : Finset (Ideal O)) (hp : ∀ P ∈ J,Prime P) (a : ℝ) :
    (∑ P ∈ prior J a,1/(Ideal.absNorm P:ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp a⌋₊, mertensCoeff K n / (n : ℝ) := by
  have hp' (P) (hP : P ∈ prior J a) := hp P (mem_filter.mp hP).1
  refine (prime_weight_transfer hp' (fun n => 1/(n:ℝ)) (by intros; positivity)).trans ?_
  simp only [← mul_div_assoc,mul_one]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ =>
    div_nonneg (mertensCoeff_nonneg K _) (by positivity))
  intro n hn
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hn
  have h₁ := absNorm_pos (hp' P hP).ne_zero
  exact mem_Icc.mpr ⟨h₁,Nat.le_floor ((Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr h₁)).mp (mem_filter.mp hP).2.le)⟩

lemma prefix_bound :
    ∀ᶠ L : ℕ in atTop, ∀ J : Finset (Ideal O), (∀ P ∈ J,Prime P) →
      (∑ P ∈ screenPrefix J (L+1),1/(Ideal.absNorm P:ℝ)) ≤ (L:ℝ)/2 := by
  obtain ⟨B,_,hB⟩ := mertens_all_powers K
  have hl : Tendsto (fun L : ℕ => ((L+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hp := (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp hl
  filter_upwards [hp.eventually hB,
    hl.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/4000)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*B+1))]
    with L h h' hL J hJ
  have h₁ := (abs_le.mp (show |(∑ n ∈ Finset.Icc 1
    ⌊Real.exp (((L+1:ℕ):ℝ)^1000)⌋₊, mertensCoeff K n / (n:ℝ)) -
        Real.log (((L+1:ℕ):ℝ)^1000)| ≤ B from h)).2
  change ‖Real.log ((L+1:ℕ):ℝ)‖ ≤ 1/4000*‖((L+1:ℕ):ℝ)‖ at h'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)] at h'
  rw [Real.log_pow] at h₁
  push_cast at h'
  refine (prefix_weight J hJ (((L+1:ℕ):ℝ)^1000)).trans ?_
  push_cast at h₁ ⊢
  linarith only [hL,h₁,h']

lemma square_log :
    ∀ᶠ t : ℝ in atTop,(Real.log (t^100))^2 ≤ t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
      (by norm_num : (0:ℝ)<1/10000)] with t ht h
  rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t)] at h
  rw [Real.log_pow]
  push_cast
  linarith only [h]

set_option maxRecDepth 4096 in
lemma layer_budget {L : ℕ} (hl : 100 ≤ L) (ht : 1 ≤ t)
    (h : (L:ℝ)^1000 ≤ (Real.log (t^100))^2) :
    100 ≤ screenRadius L ∧ (screenRadius L : ℝ)^2400 ≤ t := by
  have hL : 100 ≤ (L:ℝ) := by exact_mod_cast hl
  have h₁ : exp (L:ℝ) ≤ (screenRadius L:ℝ) := Nat.le_ceil _
  have h₂ : (screenRadius L:ℝ) ≤ exp ((L:ℝ)+1) := by
    have he := Real.add_one_le_exp 1
    have he' := Real.add_one_le_exp L
    rw [Real.exp_add]
    refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
    nlinarith only [he,he',hL,exp_pos (L:ℝ)]
  refine ⟨by exact_mod_cast (show (100:ℝ) ≤ screenRadius L by
    linarith [Real.add_one_le_exp (L:ℝ)]),?_⟩
  have h₃ : (240000*((L:ℝ)+1))^2 ≤ (L:ℝ)^1000 := by
    have h₄ : (480000:ℝ)^2 ≤ (L:ℝ)^8 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 8)
    refine (pow_le_pow_left₀ (by positivity)
      (show 240000*((L:ℝ)+1) ≤ 480000*L by linarith) 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ := le_of_sq_le_sq (h₃.trans h) (Real.log_nonneg (one_le_pow₀ ht))
  rw [Real.log_pow] at h₄
  refine (pow_le_pow_left₀ (by positivity) h₂ 2400).trans ?_
  rw [← Real.exp_nat_mul,← Real.le_log_iff_exp_le (by linarith : 0<t)]
  push_cast at h₄ ⊢
  linarith only [h₄]

private lemma layer_step {L : ℕ} {X Y a b D : ℝ}
    (ha : 0 < a) (hb : exp (-(L:ℝ)) ≤ a*b)
    (h : |Y-b*X| ≤ 20*D/(screenRadius L:ℝ)^10) (hD : 0 ≤ D) :
    |Y/(a*b)-X/a| ≤ 20*D*exp (-9*L) := by
  have hp := (exp_pos _).trans_le hb
  have h₁ : Y/(a*b)-X/a = (Y-b*X)/(a*b) := by
    have hh : b ≠ 0 := right_ne_zero_of_mul hp.ne'
    field_simp
  have h₂ : exp (L:ℝ) ≤ screenRadius L := Nat.le_ceil _
  have h₃ : 0 < (screenRadius L:ℝ) := (exp_pos _).trans_le h₂
  rw [h₁,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right h hp.le).trans
    ((div_le_div_of_nonneg_left (by positivity) (exp_pos _) hb).trans ?_)
  rw [div_div]
  refine (div_le_div_of_nonneg_left (by positivity)
    (mul_pos (pow_pos (exp_pos _) 10) (exp_pos _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h₂ 10) (exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,div_eq_mul_inv,← Real.exp_neg]
  push_cast
  ring_nf

private lemma exp_steps {L₀ : ℕ} {D : ℝ} (hD : 0 ≤ D) (f : ℕ → ℝ)
    (h : ∀ L ≥ L₀, |f (L+1)-f L| ≤ 20*D*exp (-9*L)) (N : ℕ) (hN : L₀ ≤ N) :
    |f N-f L₀| ≤ 100*D*exp (-9*L₀) := by
  refine le_trans (b:=100*D*(exp (-9*L₀)-exp (-9*N))) ?_
    (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (by positivity))
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ L hL ih =>
    have hs : 2*exp (-9*((L+1:ℕ):ℝ)) ≤ exp (-9*L) := by
      have h₁ : (2:ℝ) ≤ exp 9 := by linarith [Real.add_one_le_exp 9]
      refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      push_cast
      ring_nf
    refine (abs_sub_le (f (L+1)) (f L) (f L₀)).trans ?_
    linarith only [h L hL,ih,mul_le_mul_of_nonneg_left hs hD,
      mul_nonneg hD (exp_pos (-9*(L:ℝ))).le]

lemma layer_accumulate {L₀ : ℕ} {D : ℝ} (hD : 0 ≤ D) (f : Finset (Ideal O) → ℝ)
    (hp : ∀ P ∈ J, Prime P)
    (hi : screenPrefix J L₀ = ∅) {N : ℕ} (hN : L₀ ≤ N) (he : screenPrefix J N = J)
    (hρ : ∀ L ≥ L₀, exp (-(L:ℝ)) ≤ primeDensity (screenPrefix J (L+1)))
    (h : ∀ L ≥ L₀, (screenLayer J L).Nonempty →
      |f (screenPrefix J (L+1))-primeDensity (screenLayer J L)*f (screenPrefix J L)| ≤
        20*D/(screenRadius L:ℝ)^10) :
    |f J - primeDensity J * f ∅| ≤ primeDensity J * (100*D*exp (-9*L₀)) := by
  let g L := f (screenPrefix J L)/primeDensity (screenPrefix J L)
  have hs (L) (hL : L₀ ≤ L) : |g (L+1)-g L| ≤ 20*D*exp (-9*L) := by
    by_cases hne : (screenLayer J L).Nonempty
    · have heq : primeDensity (screenPrefix J (L+1)) = primeDensity (screenPrefix J L) *
          primeDensity (screenLayer J L) := by
        rw [prefix_succ,primeDensity,prod_union (prefix_disjoint _ _)]
        rfl
      have hh := hρ L hL
      rw [heq] at hh
      unfold g
      rw [heq]
      exact layer_step (primeDensity_pos (fun P hP => hp P (mem_filter.mp hP).1))
        hh (h L hL hne) hD
    · have hh : screenPrefix J (L+1) = screenPrefix J L := by
        rw [prefix_succ,not_nonempty_iff_eq_empty.mp hne,union_empty]
      rw [show g (L+1) = g L by unfold g; rw [hh],sub_self,abs_zero]
      positivity
  have hu := exp_steps hD g hs N hN
  have h₀ : g L₀ = f ∅ := by simp [g,hi,primeDensity]
  have hh := primeDensity_pos hp
  have h₁ : g N = f J/primeDensity J := by unfold g; rw [he]
  rw [h₀,h₁] at hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu hh.le)
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh]
  congr 1
  rw [mul_sub,mul_div_cancel₀ _ hh.ne']

lemma prefix_eq_empty {a : ℝ} (hl : ∀ P ∈ J,a ≤ log (Ideal.absNorm P)) : prior J a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro P hp
  exact (prior_mem.mp hp).2.not_ge (hl P (prior_mem.mp hp).1)

lemma prefix_eq_full {a : ℝ} (hl : ∀ P ∈ J,log (Ideal.absNorm P) < a) : prior J a = J :=
  filter_true_of_mem hl

lemma strip_lower {a b t : ℝ} (h : (strip J a b).Nonempty)
    (hu : ∀ P ∈ J, log (Ideal.absNorm P) ≤ t) : a ≤ t := by
  obtain ⟨P,hP⟩ := h
  exact (strip_mem.mp hP).2.1.trans (hu P (strip_mem.mp hP).1)

private lemma prior_large {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {c : ℝ} (hc : ∀ P ∈ J, log (Ideal.absNorm P) ≤ c) :
    ∀ᶠ N : ℕ in atTop, prior J (f N) = J := by
  filter_upwards [hf.eventually (eventually_gt_atTop c)] with N h
  exact prefix_eq_full (fun P hP => (hc P hP).trans_lt h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem screen_telescope :
    ∃ Lstar : ℕ, ∀ (m : ℕ) (z : O) {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ →
      ∀ (c C : ℝ), ∀ᶠ t : ℝ in atTop, ∀ L₀ ≥ Lstar,
      ∀ (q : FiberShell m z ε δ c C t) (b : UnitGridChoice q) {n : ℕ} [Fintype (Γ n)], b.n ≤ n →
      ∀ (j : Fin 5) (J : Finset (Ideal O)) {H : ℝ}, 0 < H → ∀ (g : Γ n → ℂ),
      (∀ P ∈ J, Prime P ∧ (L₀:ℝ)^1000 ≤ log (Ideal.absNorm P) ∧
        log (Ideal.absNorm P) ≤ (log (t^100))^2 ∧ P ∉ q.selFixed) →
      (∀ L ≥ L₀, (screenLayer J L).Nonempty →
        q.ScreenTest n t (screenRadius L) j (screenLayer J L) H g) →
      |(∑ x,q.selMask n (inner t) J j x*‖g x‖^2) -
        primeDensity J*(∑ x,q.selMask n (inner t) ∅ j x*‖g x‖^2)| ≤
        primeDensity J*(100*H*totalMass (q.F n)*q.density*exp (-9*L₀)) := by
  obtain ⟨Lstar,hstar⟩ := eventually_atTop.mp prefix_bound
  refine ⟨max 100 Lstar,?_⟩
  intro m z ε δ he he' hδ c C
  filter_upwards [screen_single m z he he' hδ c C,square_log,eventually_ge_atTop (1:ℝ),
    scaleT_log] with t hu hlog ht hT L₀ hl₀ q b n inst hn j J H hH g hJ hg
  let D := H*totalMass (q.F n)*q.density
  have hM : 0 ≤ totalMass (q.F n) := by
    let _ : Finite (Γ b.n) := b.finite
    let _ : Fintype (Γ b.n) := Fintype.ofFinite _
    rw [q.F_mass,← q.F_mass (n := b.n)]
    exact le_trans (mul_nonneg (mul_nonneg (by norm_num) (q.density_pos hT.1).le)
      (Nat.cast_nonneg _)) (q.F_mass_lower hT.1 he he' b.level b.size)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hH.le hM) (q.density_pos hT.1).le
  let f (I : Finset (Ideal O)) := ∑ x,q.selMask n (inner t) I j x*‖g x‖^2
  have hp (P) (hP : P ∈ J) := (hJ P hP).1
  have h₁ (P) (hP : P ∈ J) := (hJ P hP).2.2.1
  have hseq : Tendsto (fun N : ℕ => (N:ℝ)^1000) atTop atTop :=
    (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hseq'' : ∀ᶠ N : ℕ in atTop,screenPrefix J N = J := prior_large hseq h₁
  obtain ⟨N,hN,hfull⟩ := ((eventually_ge_atTop L₀).and hseq'').exists
  have h₀ : screenPrefix J L₀ = ∅ := prefix_eq_empty (fun P hP => (hJ P hP).2.1)
  have hw (L) (hL : L₀ ≤ L) := hstar L (by omega) J hp
  rw [show 100*H*totalMass (q.F n)*q.density=100*D by unfold D; ring]
  refine layer_accumulate hD f hp h₀ hN hfull ?_ ?_
  · intro L hL
    exact (Real.exp_le_exp.mpr (by linarith only [hw L hL])).trans
      (density_lower (fun P hP => hp P (mem_filter.mp hP).1))
  · intro L hL hne
    have h₃ : (L:ℝ)^1000 ≤ (log (t^100))^2 := strip_lower hne h₁
    obtain ⟨hr,hrt⟩ := layer_budget (by omega) ht h₃
    let r := screenRadius L
    have hp' (P) (hP : P ∈ screenPrefix J L ∪ screenLayer J L) :
        Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed := by
      rw [← prefix_succ] at hP
      have h₄ := hJ P (mem_filter.mp hP).1
      exact ⟨h₄.1,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr (absNorm_pos h₄.1.ne_zero))).mp
        (h₄.2.2.1.trans hlog),h₄.2.2.2⟩
    have h₄ : (∑ P ∈ screenPrefix J L ∪ screenLayer J L,1/(Ideal.absNorm P:ℝ)) ≤
        (r:ℝ)^8 := by
      rw [← prefix_succ]
      have h₅ : exp L ≤ (r:ℝ) := Nat.le_ceil _
      refine (hw L hL).trans ((show (L:ℝ)/2 ≤ r by linarith [Real.add_one_le_exp L]).trans ?_)
      exact le_self_pow₀ (by linarith [Real.add_one_le_exp L]) (by decide)
    rw [prefix_succ,show 20*D=20*H*totalMass (q.F n)*q.density by unfold D; ring]
    exact hu q b hn hr hrt (prefix_disjoint J L) hp' h₄ j hH g (hg L hL hne)

end ConeSelection
end
end Fifteen

namespace Fifteen
noncomputable section
namespace ConeSelection
open Fifteen.WedgeGrid Real

variable {m T h n d l r u : ℕ} {z : O} {ε δ c C t : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) {J : Finset (Ideal O)}

private lemma flags {Ω : Type*} {U : Finset Ω} (G : Ω → Finset (Ideal O))
    (hG : ∀ x,G x ⊆ J) {price : ℝ} (hp : 0 ≤ price)
    (h : ∀ T ⊆ J,T.card ≤ r^5 →
      (∑ x ∈ U, if T ⊆ G x then (1:ℝ) else 0) ≤
      2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))
    (hr : 100 ≤ r) (hj : (∑ P ∈ J,1/(Ideal.absNorm P:ℝ)) ≤ r) :
    (((U.filter fun x => r^6 ≤ (G x).card).card):ℝ) ≤ exp (-((r:ℝ)^5))*price := by
  let F (T : Finset (Ideal O)) (x : Ω) : ℝ :=
    if T ⊆ G x ∧ r^6 ≤ (G x).card then 1 else 0
  have aux (k : ℕ) : ∀ T ⊆ J,T.card+k ≤ r^5 →
      (∑ x ∈ U,F T x) ≤ (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k := by
    induction k with
    | zero =>
      intro T hT hc
      rw [pow_zero,mul_one]
      refine le_trans (sum_le_sum ?_) (h T hT hc)
      intro x _
      unfold F
      split_ifs <;> norm_num
      tauto
    | succ k ih =>
      intro T hT hc
      have he (x) (_ : x ∈ U) : (4*(r:ℝ))*F T x ≤ ∑ P ∈ J \ T,F (insert P T) x := by
        by_cases hf : T ⊆ G x ∧ r^6 ≤ (G x).card
        · have hs : G x \ T ⊆ J \ T :=
            fun _ ha => mem_sdiff.mpr ⟨hG _ (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
            (fun P _ _ => by unfold F; split <;> norm_num))
          rw [sum_congr rfl (fun P hP => show F (insert P T) x = 1 from ite_eq_left
            ⟨insert_subset (mem_sdiff.mp hP).1 hf.1,hf.2⟩),sum_const,nsmul_eq_mul,
            card_sdiff_of_subset hf.1,mul_one,show F T x = 1 from ite_eq_left hf,mul_one]
          have h₁ : r^5 ≤ r^6 := pow_le_pow_right₀ (by omega) (by decide)
          have h₂ : r ≤ r^5 := le_self_pow₀ (by omega) (by decide)
          have h₃ : 5*r^5 ≤ r^6 := by
            rw [show 6=5+1 by decide,pow_succ' r 5]
            exact Nat.mul_le_mul_right _ (by omega)
          exact_mod_cast (show 4*r ≤ (G x).card - T.card by omega)
        · rw [show F T x = 0 from ite_eq_right hf,mul_zero]
          exact sum_nonneg fun _ _ => by unfold F; split <;> norm_num
      have hh := sum_le_sum he
      rw [← Finset.mul_sum,sum_comm] at hh
      apply le_of_mul_le_mul_left _ (show 0 < 4*(r:ℝ) by positivity)
      refine hh.trans ?_
      let b := (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k
      refine le_trans (b:=∑ P ∈ J \ T,(1/(Ideal.absNorm P:ℝ))*b) ?_ ?_
      · refine sum_le_sum fun P hP => ?_
        obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hP
        refine (ih _ (insert_subset hp₁ hT) (by rw [card_insert_of_notMem hp₂]; omega)).trans_eq ?_
        rw [prod_insert hp₂]
        unfold b
        ring
      rw [← sum_mul]
      have h' := (sum_le_sum_of_subset_of_nonneg (show J \ T ⊆ J from sdiff_subset)
        (fun _ _ _ => by positivity)).trans hj
      refine (mul_le_mul_of_nonneg_right h' (show 0 ≤ b by unfold b; positivity)).trans_eq ?_
      unfold b
      ring
  have hh := aux (r^5) ∅ (empty_subset _) (by simp)
  simp only [F,empty_subset,true_and,sum_boole,prod_empty,mul_one] at hh
  refine hh.trans ?_
  have h₁ : (2:ℝ)*exp ((r:ℝ)^5) ≤ (4:ℝ)^(r^5) := by
    rw [← Nat.cast_pow,show exp ((r^5:ℕ):ℝ) = exp 1 ^ (r^5) by rw [← Real.exp_nat_mul,mul_one]]
    have hr' : 3 ≤ r^5 := le_trans (by omega : 3 ≤ r) (le_self_pow₀ (by omega) (by decide))
    have h₂ : (2:ℝ) ≤ (4/3:ℝ)^(r^5) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr')
    refine (mul_le_mul h₂ (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le (r^5))
      (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  rw [Real.exp_neg,div_pow,one_pow]
  calc
    _ = (2/(4:ℝ)^(r^5))*price := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by rw [← one_div,div_le_div_iff₀ (by positivity) (exp_pos _),one_mul]; exact h₁) hp

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

lemma screen_hit_count {η : ℝ} (hn : h+4*d<n) (hl : 0 < l) (hd : 0 < d)
    (hp : ∀ P ∈ J, Prime P) (j : Fin 5) {I : Finset (Ideal O)} (hi : I ⊆ J)
    (hcrt : CRTApprox (q.selSamples d l u) (q.selPay d) SelField selBase I η)
    (he : η ≤ 1) :
    (∑ x ∈ q.selCenters d n,if I ⊆ q.selLarge n d J j x then (1:ℝ) else 0) ≤
      2*q.selPrice d l u*∏ P ∈ I,1/(Ideal.absNorm P:ℝ) := by
  let y : ∀ P,SelField P := fun P => -selRes P (shiftedPosition z q.b₀ j)
  let f := fun x => q.selLarge n d J j x
  let g := fun x : O × CubeDraw l u => J.filter fun P => selBase x P = y P
  have h₁ (x) (_ : x ∈ q.selSamples d l u) (hx : x.1 + cubeSum x.2 ∈ slideCell h d q.n)
      (_ : x.1 + cubeSum x.2 ∈ q.lattice) : f (selCenter n x) = g x := by
    have ht : selPoint x ∈ slideCell h (d+d) q.n := by
      refine slideCell_mem.mpr fun i => ?_
      have h₁ := slideCell_mem.mp hx i
      unfold selPoint
      omega
    rw [show f (selCenter n x) = q.selLarge n d J j (gridMap n (selPoint x)) from rfl,
      q.selLarge_val hn J j ht]
    refine filter_congr fun P hP => ?_
    unfold selBase y
    rw [← add_eq_zero_iff_eq_neg,← map_add,selRes_zero (hp P hP)]
  refine (q.sel_dom f g h₁ (by omega) hl hd (fun A => if I ⊆ A then 1 else 0)
    (by intro; split <;> norm_num)).trans ?_
  have h₂ (x) : I ⊆ g x ↔ ∀ P ∈ I,selBase x P = y P :=
    ⟨fun h P hP => (mem_filter.mp (h hP)).2,fun h P hP => mem_filter.mpr ⟨hi hP,h P hP⟩⟩
  have h₃ : (∏ P ∈ I,1/(Fintype.card (SelField P):ℝ)) =
      ∏ P ∈ I,1/(Ideal.absNorm P:ℝ) :=
    prod_congr rfl fun P hP => by rw [selField_card (hp _ (hi hP))]
  have h₄ := (abs_le.mp (hcrt y)).2
  rw [h₃] at h₄
  simp only [h₂,mul_comm 2 (q.selPrice _ _ _),mul_assoc (q.selPrice _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (q.selPrice_pos hd).le
  linarith only [h₄,mul_le_of_le_one_left
    (show 0 ≤ ∏ P ∈ I,1/(Ideal.absNorm P:ℝ) by positivity) he]

set_option maxRecDepth 4096 in
theorem screen_hit_tail (m : ℕ) (z : O) (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ)
    (c C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (b : UnitGridChoice q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ {r : ℕ}, 100 ≤ r → (r:ℝ)^2400 ≤ t →
      ∀ (j : Fin 5) (J : Finset (Ideal O)),
      (∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) →
      (∑ P ∈ J,1/(Ideal.absNorm P:ℝ)) ≤ r →
      (((q.selCenters (inner t) n).filter fun x =>
        r^6 ≤ (q.selLarge n (inner t) J j x).card).card:ℝ) ≤
      exp (-((r:ℝ)^5))*totalMass (q.F n)/q.density := by
  filter_upwards [grid_volume hδ,scaleT_log,slide_price_budget,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hvol hT hs ht' ht hK q b n inst hn r hr hrt j J hp hJ
  have hn' := (inner_size ht hT.2.1 b.lo).trans_le hn
  obtain ⟨hi,hsm,_⟩ := smooth_crt t ht hK
  have h₁ := q.screen_price b he he' hT.1 n
    (hvol (n:=b.n) (by linarith only [b.lo,sq_nonneg (unitRoom (scaleT t))]))
  rw [mul_div_assoc]
  refine (flags (q.selLarge n (inner t) J j) (fun _ => filter_subset _ _)
    (q.selPrice_pos hi).le ?_ hr hJ).trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  intro I hi' hI
  have h₂ : ((r^4:ℕ):ℝ)^600 ≤ t := by rw [Nat.cast_pow,← pow_mul]; exact hrt
  have h₃ : r^5 ≤ (r^4)^600 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by omega) (by decide)
  exact q.screen_hit_count hn' hsm hi (fun _ hP => (hp _ hP).1) j hi'
    (screen_crt q ht ht' hK hs h₂ hp I hi' (hI.trans h₃)) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end ConeSelection
end
end Fifteen
end

