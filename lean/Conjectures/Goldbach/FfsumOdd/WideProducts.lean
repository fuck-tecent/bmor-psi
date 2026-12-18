import Conjectures.Goldbach.FfsumOdd.WideSample
import Conjectures.Goldbach.FfsumOdd.WideSecond
import Conjectures.Goldbach.FfsumOdd.WideVariance
import Conjectures.Goldbach.FfsumOdd.WindowSupply

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Moving a weight along a shift on which a frequency is trivial
preserves its contribution. A weight invariant on a shift detected
by the frequency contributes zero.
-/

variable {B M D G X Y Z : Poly} {k s r m l : ℕ} {f : Frequency} {V W : Poly → ℝ}

theorem tone_step (hb : B.Monic) (hm : M.Monic) (f : Frequency) (X Y Z : Poly) :
    fieldTone B M f X (Y+jump B M Z) =
      fieldTone B M f X Y * phase f (cartier (X*Z)) := by
  rw [fieldTone,fieldTone,jump,reading_step hb,phase_add]
  congr 1
  rw [phase,phase,lift_mul hm]

theorem part_sub (B M : Poly) (k : ℕ) (f : Frequency) (W V : Poly → ℝ) (X Y : Poly) :
    part B M k f (W-V) X Y = part B M k f W X Y - part B M k f V X Y := by
  simp only [part,stripe,sampleTone,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem part_shift (hb : B.Monic) (hm : M.Monic) (hz : Z ∈ vectors k)
    (hf : f (cartier (X*Z)) = 0) (W : Poly → ℝ) (Y : Poly) :
    part B M k f (fun y => W (y+jump B M Z)) X Y = part B M k f W X Y := by
  rw [part,part,← stripe_shift hz B M (sampleTone B M f W X)]
  refine sum_congr rfl fun t _ => ?_
  rw [sampleTone,sampleTone,add_right_comm Y (jump B M Z),tone_step hb hm f X
    (Y+jump B M t),phase_one f _ hf,mul_one]

theorem part_mean (hb : B.Monic) (hm : M.Monic)
    (ht : ∀ t ∈ vectors s, G*t ∈ vectors k)
    (hf : ∀ t ∈ vectors s, f (cartier (X*(G*t))) = 0) (W : Poly → ℝ) (Y : Poly) :
    part B M k f (mean (B^2*M^𝓹*G) s W) X Y = part B M k f W X Y := by
  calc
    _ = ((𝓺:ℂ)^s)⁻¹ * ∑ t ∈ vectors s,
        part B M k f (fun y => W (y+jump B M (G*t))) X Y := by
      simp only [part,stripe,sampleTone,mean,Complex.ofReal_mul,Complex.ofReal_inv,
        Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sum,Finset.sum_mul,
        Finset.mul_sum,jump,mul_assoc]
      rw [sum_comm]
    _ = _ := by
      rw [sum_congr rfl (fun t ht' => part_shift hb hm (ht t ht') (hf t ht') W Y),
        sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow,inv_mul_cancel_left₀ (pow_ne_zero s (by exact_mod_cast order_pos.ne' : (𝓺:ℂ) ≠ 0))]

theorem part_fixed (hb : B.Monic) (hm : M.Monic)
    (hz : Z ∈ vectors k) (hf : phase f (cartier (X*Z)) ≠ 1)
    (hw : ∀ y, W (y+jump B M Z)=W y) (Y : Poly) :
    part B M k f W X Y = 0 := by
  apply fixed_phase_zero hf
  conv_rhs => rw [part,← stripe_shift hz B M (sampleTone B M f W X)]
  rw [part,stripe,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sampleTone,sampleTone,add_right_comm Y (jump B M Z),hw,
    tone_step hb hm f X (Y+jump B M t)]
  ring

theorem part_cube (hp : 5 ≤ 𝓹) (hb : B.Monic) (hm : M.Monic) (hd : D.Monic)
    (h : Relation (pullForm f) (m+k) r (D^𝓹))
    (hr : r ≤ width (pullForm f) (m+k)) (hr₀ : 0 < r) (hl : r ≤ m)
    (hk : r ≤ k) (hx : monicAt m X) (hs : Squarefree X) (W : Poly → ℝ) (Y : Poly) :
    part B M k f (mean (B^2*M^𝓹*D^3) (k-(D^3).natDegree) W) X Y = 0 := by
  obtain ⟨z,hz,⟨t,rfl⟩,h₀⟩ := detect_cube hp h hr hr₀ hl hk hx hs
  obtain ⟨c,hc⟩ := phase_scale f h₀
  have he : cartier (X*(c^𝓹 • (D^3*t))) = c • cartier (X*(D^3*t)) := by
    rw [smul_eq_C_mul,map_pow,show X*(C c^𝓹*(D^3*t))=X*(D^3*t)*C c^𝓹 by ring,
      cartier_mul_flat,mul_comm _ (C c),← smul_eq_C_mul]
  rw [← he] at hc
  refine part_fixed hb hm (vector_scale hz (c^𝓹)) hc ?_ Y
  have ht : t ∈ vectors (k-(D^3).natDegree) := by
    rw [← vector_mul (hd.pow 3).ne_zero]
    exact vectors_le hz (by omega)
  intro y
  rw [jump,← mul_smul_comm,← mul_assoc]
  exact steady_mean _ _ W _ (vector_scale ht (c^𝓹)) y


def quiet (l : ℕ) := extendFreq (0 : ShortDual l)

theorem quiet_mem (l : ℕ) : quiet l ∈ modes l :=
  mem_image.mpr ⟨0,mem_univ _,rfl⟩

theorem quiet_eq (hz : Z ∈ vectors l) : quiet l Z = 0 :=
  extend_apply (0 : ShortDual l) ⟨Z,mem_degreeLT.mpr (mem_vectors.mp hz)⟩

theorem quiet_rel (hl : (m+k)/𝓹=l) : Relation (pullForm (quiet l)) (m+k) 0 (1^𝓹) := by
  have hz : Relation (quiet l) l 0 1 :=
    ⟨one_ne_zero,by simp,fun t ht => by rw [one_mul];exact quiet_eq ht⟩
  simpa only [mul_zero] using pull_rel hz hl

theorem quiet_width (l : ℕ) : width (quiet l) l = 0 :=
  Nat.eq_zero_of_le_zero (Relation.min (D := 1) ⟨one_ne_zero,by simp,
    fun t ht => by rw [one_mul];exact quiet_eq ht⟩)

theorem quiet_pull (hl : (m+k)/𝓹=l) : width (pullForm (quiet l)) (m+k) = 0 :=
  Nat.eq_zero_of_le_zero (quiet_rel hl).min

theorem loud_pull (hl : (m+k)/𝓹=l) (hf : f ∈ modes l) (hn : f ≠ quiet l) :
    0 < width (pullForm f) (m+k) := by
  obtain ⟨z,hz,he⟩ := modes_separate hf (quiet_mem l) hn
  rw [LinearMap.sub_apply,quiet_eq hz,sub_zero] at he
  exact pull_pos hl ⟨z,hz,he⟩

theorem part_rel (hb : B.Monic) (hm : M.Monic) (hd : D.Monic)
    (h : Relation (pullForm f) (m+k) r (D^𝓹)) (hr : r ≤ k)
    (hx : monicAt m X) (W : Poly → ℝ) (Y : Poly) :
    part B M k f (mean (B^2*M^𝓹*D^𝓹) (k-r) W) X Y = part B M k f W X Y := by
  refine part_mean hb hm (fun t ht => vectors_le ((vector_mul (hd.pow 𝓹).ne_zero).mpr ht)
    (by have := h.deg;omega)) ?_ W Y
  intro t ht
  rw [mul_left_comm X,← pull_zero]
  exact h.vanishes _ (vectors_le ((vector_mul hx.1.ne_zero).mpr ht) (by rw [hx.2];omega))

theorem part_quiet (hb : B.Monic) (hm : M.Monic) (hl : (m+k)/𝓹=l)
    (hx : monicAt m X) (W : Poly → ℝ) (Y : Poly) :
    part B M k (quiet l) (mean (B^2*M^𝓹) k W) X Y = part B M k (quiet l) W X Y := by
  simpa only [one_pow,mul_one,Nat.sub_zero] using
    part_rel hb hm monic_one (quiet_rel hl) (Nat.zero_le _) hx W Y

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Weights adapted to the conductor of each frequency. Low frequencies
have representatives of bounded energy, while on squarefree inputs
only the constant frequency pays the centering cost.
-/

open Windows

variable {M B D Y X : Poly} {j x n k l m t G U r : ℕ} {f : Frequency}
    {u : BoxData (M^𝓹) j}

theorem monic_relation (f : Frequency) (h : 2*width (pullForm f) n ≤ n) :
    ∃ D : Poly, D.Monic ∧ Relation (pullForm f) n (width (pullForm f) n) (D^𝓹) := by
  obtain ⟨D,hD⟩ := pull_minimal f h
  have hd : D ≠ 0 := by intro he;exact hD.ne (by rw [he,zero_pow char_pos.ne'])
  have hm := monic_normalize hd
  refine ⟨normalize D,hm,(hm.pow _).ne_zero,?_,?_⟩
  · rw [natDegree_pow,natDegree_normalize,← natDegree_pow]
    exact hD.deg
  intro t ht
  have hdv : D^𝓹 ∣ (normalize D)^𝓹*t :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_normalize_iff.mpr dvd_rfl) _) _
  obtain ⟨z,hz⟩ := hdv
  rw [hz]
  apply hD.vanishes
  rw [← vector_mul hD.ne,← hz,show (D^𝓹).natDegree = ((normalize D)^𝓹).natDegree by
    rw [natDegree_pow,natDegree_pow,natDegree_normalize],
    vector_mul (hm.pow _).ne_zero]
  exact ht

def rootAt (f : Frequency) (n : ℕ) : Poly :=
  if h : 2*width (pullForm f) n ≤ n then (monic_relation f h).choose else 1

theorem root_spec (f : Frequency) (h : 2*width (pullForm f) n ≤ n) :
    (rootAt f n).Monic ∧ Relation (pullForm f) n (width (pullForm f) n) ((rootAt f n)^𝓹) := by
  rw [rootAt,dite_eq_left h]
  exact (monic_relation f h).choose_spec

def cubeDeviation (B M D : Poly) (k : ℕ) (W : Poly → ℝ) :=
  deviation (B^2*M^𝓹*D^3) (k-(D^3).natDegree) W

def weights (M : Poly) (x n k l G m t : ℕ) (u : BoxData (M^𝓹) j) : Table :=
  fun B f =>
  if f = quiet l then centered B m t n u
  else if width f l ≤ G then cubeDeviation B M (rootAt f (x+k)) k (raw B m t n u)
  else raw B m t n u

theorem weights_small (M : Poly) (x n k l G m t : ℕ) (u : BoxData (M^𝓹) j)
    (B : Poly) (f : Frequency) (Y : Poly) :
    |weights M x n k l G m t u B f Y| ≤ 1 := by
  have h := raw_range B m t n u Y
  have diff (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      |a-b| ≤ 1 := by rw [abs_le];constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  unfold weights
  split
  · exact diff _ _ h (base_range _ _ _ _ _ _)
  split
  · exact diff _ _ h ⟨mean_nonneg (fun y => (raw_range B m t n u y).1) _ _ _,
      mean_le (fun y => (raw_range B m t n u y).2) _ _ _⟩
  rw [abs_of_nonneg h.1]
  exact h.2

structure Dimensions (M : Poly) (j x n k l G m t U : ℕ) : Prop where
  monic : M.Monic
  prime : 5 ≤ 𝓹
  fit : Fit m t n
  fee : samplePrice m t n ^ 2 ≤ 𝓺^U
  dual : (x+k)/𝓹 = l
  shift : 𝓹*G ≤ k
  size : 𝓹*G ≤ x

variable (d : Dimensions M j x n k l G m t U)

include d in
theorem Dimensions.narrow (hg : width f l ≤ G) :
    width (pullForm f) (x+k) ≤ k ∧ width (pullForm f) (x+k) ≤ x := by
  have h := (pull_width_le f d.dual).trans (Nat.mul_le_mul_left 𝓹 hg)
  exact ⟨h.trans d.shift,h.trans d.size⟩

include d in
theorem Dimensions.read (hb : B.Monic) (hf : f ∈ modes l) (hn : f ≠ quiet l)
    (hx : monicAt x X) (hs : Squarefree X) (u : BoxData (M^𝓹) j) (Y : Poly) :
    part B M k f (weights M x n k l G m t u B f) X Y =
      part B M k f (raw B m t n u) X Y := by
  rw [weights,ite_eq_right hn]
  split
  next hg =>
    obtain ⟨hk,hl⟩ := d.narrow hg
    obtain ⟨hd,hr⟩ := root_spec f (n := x+k) (by omega)
    rw [cubeDeviation,deviation,part_sub,part_cube d.prime hb d.monic hd hr le_rfl
      (loud_pull d.dual hf hn) hl hk hx hs,sub_zero]
  rfl


include d in
theorem Dimensions.project (hb : B.Monic) (hn : j+(B^2*M^𝓹).natDegree+k=n)
    (hf : f ∈ modes l) (hg : width f l ≤ G) (u : BoxData (M^𝓹) j) :
    ∃ V : Poly → ℝ, (∀ y, V y ≠ 0 → IsCoprime B y) ∧
      (∑ y ∈ monics n, V y^2) ≤ (𝓺:ℝ)^(n+width (pullForm f) (x+k)+U-k) ∧
      ∀ X Y, monicAt x X → monicAt n Y →
        part B M k f (weights M x n k l G m t u B f) X Y = part B M k f V X Y := by
  have hm := (hb.pow 2).mul (d.monic.pow 𝓹)
  by_cases hq : f = quiet l
  · subst f
    obtain ⟨h₁,h₂⟩ := centered_ok hm hn d.fit d.fee u
    refine ⟨_,h₁,?_,fun X Y hx _ => ?_⟩
    · rw [quiet_pull d.dual,show n+0+U-k=n-k+U by omega]
      exact h₂
    · rw [weights,ite_eq_left rfl,part_quiet hb d.monic d.dual hx]
  obtain ⟨hk,hl⟩ := d.narrow hg
  obtain ⟨hd,hr⟩ := root_spec f (n := x+k) (by omega)
  let D := rootAt f (x+k)
  change D.Monic at hd
  let r := width (pullForm f) (x+k)
  let J := j+(r-(D^𝓹).natDegree)
  have hdg : (D^𝓹).natDegree ≤ r := hr.deg
  have hle : (D^3).natDegree ≤ r := by
    refine le_trans ?_ hdg
    rw [natDegree_pow,natDegree_pow]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 3 ≤ 5) d.prime)
  have hkr : r ≤ k := hk
  have hJ : J+(B^2*M^𝓹*D^𝓹).natDegree+(k-r)=n := by
    rw [natDegree_mul hm.ne_zero (hd.pow 𝓹).ne_zero]
    unfold J
    omega
  have hj : j+(B^2*M^𝓹*D^3).natDegree+(k-(D^3).natDegree) ≤ n := by
    rw [natDegree_mul hm.ne_zero (hd.pow 3).ne_zero]
    omega
  obtain ⟨h₁,h₂⟩ := deviation_ok (hm.mul (hd.pow 𝓹)) (hm.mul (hd.pow 3)) hJ
    (Nat.le_add_right _ _) hj d.fit d.fee u
  refine ⟨_,h₁,?_,fun X Y hx _ => ?_⟩
  · rw [show n+width (pullForm f) (x+k)+U-k=n-(k-r)+U by change n+r+U-k=_;omega]
    exact h₂
  rw [weights,ite_eq_right hq,ite_eq_left hg,cubeDeviation]
  exact (part_rel hb d.monic hd hr hk hx _ Y).symm

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Second moment for the concrete weights, uniform in every choice
of extra residue and leading coefficients.
-/

open Windows

variable {b w h k a l m t e U G τ j c r : ℕ} {M B X Y K Z : Poly}
    {A : Family b e} {u : BoxData (M^𝓹) j}

theorem weights_bound (A : Family b e) (M : Poly) (x n k l G m t U : ℕ)
    (u : BoxData (M^𝓹) j) :
    weightBound A l U (weights M x n k l G m t u) := by
  intro B _ f _ y
  exact (weights_small ..).trans (one_le_pow₀ order_gt_one_real.le)

theorem Budget.dimensions (p : Budget M b w h k a l m t e U G τ)
    (hm : M.Monic) (hf : Fit c r (b+h)) (hp : samplePrice c r (b+h) ^ 2 ≤ 𝓺^U) (j : ℕ) :
    Dimensions M j (b+w) (b+h) k l G c r U :=
  ⟨hm,p.prime,hf,hp,p.obs,p.little,by have := p.room;omega⟩

theorem shift_length (hb : monicAt b B) (hm : M.Monic)
    (hj : j+b+𝓹*M.natDegree+k=h) :
    j+(B^2*M^𝓹).natDegree+k=b+h := by
  rw [natDegree_mul (hb.1.pow 2).ne_zero (hm.pow _).ne_zero,natDegree_pow,natDegree_pow,hb.2]
  omega

theorem Dimensions.projected_weights (d : Dimensions M j (b+w) (b+h) k l G c r U)
    (hj : j+b+𝓹*M.natDegree+k=h) (A : Family b e) (u : BoxData (M^𝓹) j) :
    projected A M w h k l U G (weights M (b+w) (b+h) k l G c r u) := by
  intro f hf hg B hb
  exact d.project (A.monic hb).1 (shift_length (A.monic hb) d.monic hj) hf hg u

theorem weighted_moment (p : Budget M b w h k a l m t e U G τ)
    (hm : M.Monic) (hf : Fit c r (b+h)) (hp : samplePrice c r (b+h) ^ 2 ≤ 𝓺^U)
    (hj : j+b+𝓹*M.natDegree+k=h) (hd : divisorBound (b+w) U)
    (A : Family b e) (u : BoxData (M^𝓹) j) :
    totalEnergy A M w h k l (weights M (b+w) (b+h) k l G c r u) *
      (𝓺:ℝ)^τ ≤ (𝓺:ℝ)^massExp b w h k :=
  moment_bound p hm hd (weights_bound A M (b+w) (b+h) k l G c r U u) ((p.dimensions hm hf hp j).projected_weights hj A u)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Evaluate the Fourier discrepancy in a prescribed full residue class.
The fixed product K may be any critical center.
-/

open Windows

variable {B M K X Y Z R : Poly} {j x n k l m t G U : ℕ}
    {u : BoxData (M^𝓹) j} {f : Frequency}

def Placed (B M K X Y : Poly) (x k : ℕ) :=
  Digits (B^2*M^𝓹) (x+k) (X*Y-K)

theorem jump_outer (hb : B.Monic) (hm : M.Monic)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hy : Y ∈ outer B n u) (hz : Z ∈ vectors k) :
    Y+jump B M Z ∈ outer B n u := by
  refine outer_shift hy (by omega) (dvd_mul_right _ _) ?_
  exact vectors_le ((vector_mul ((hb.pow 2).mul (hm.pow 𝓹)).ne_zero).mpr hz) (by omega)

theorem Placed.shift (hy : Placed B M K X Y x k) (hb : B.Monic) (hm : M.Monic)
    (hx : monicAt x X) (hz : Z ∈ vectors k) :
    Placed B M K X (Y+jump B M Z) x k := by
  unfold Placed
  rw [show X*(Y+jump B M Z)-K=X*Y-K+B^2*M^𝓹*(X*Z) by unfold jump;ring]
  refine Digits.add hy ((digits_iff ((hb.pow 2).mul (hm.pow 𝓹)).ne_zero).mpr ⟨X*Z,?_,rfl⟩)
  rw [← hx.2,vector_mul hx.1.ne_zero]
  exact hz

theorem short_cartier (hl : (x+k)/𝓹=l) (hr : R ∈ vectors (x+k)) : cartier R ∈ vectors l := by
  by_cases h : cartier R = 0
  · simp [h,mem_vectors]
  have hd := cartier_degree h
  have he := short_degree hr (show R ≠ 0 by intro hn;exact h (by rw [hn,cartier_zero]))
  rw [mem_vectors,degree_eq_natDegree h]
  norm_cast
  rw [← hl,Nat.lt_div_iff_mul_lt char_pos]
  have := char_pos
  omega

theorem Placed.evaluation (hy : Placed B M K X Y x k) (hb : B.Monic) (hm : M.Monic)
    (hc : cartier (polar B*K)=0) (hl : (x+k)/𝓹=l) :
    ∃ T ∈ vectors l, cartier (polar B*(X*Y))=B*(M*T) ∧
      ∀ f, fieldTone B M f X Y = phase f T := by
  obtain ⟨R,hr,he⟩ := (digits_iff ((hb.pow 2).mul (hm.pow 𝓹)).ne_zero).mp hy
  have h : cartier (polar B*(X*Y))=B*(M*cartier R) := by
    rw [show X*Y=K+B^2*M^𝓹*R by rw [← he,add_sub_cancel],mul_add,cartier_add,hc,zero_add,
      show polar B*(B^2*M^𝓹*R) = R*M^𝓹*(polar B*B^2) by ring,
      polar_square,cartier_mul_flat,cartier_mul_flat]
    ring
  refine ⟨cartier R,short_cartier hl hr,h,fun f => ?_⟩
  rw [fieldTone,reading,h,mul_divByMonic_cancel_left _ hb,phase,phase,lift_mul hm]

def hits (B M X Y : Poly) (m t n k : ℕ) :=
  (vectors k).filter fun z => Y+jump B M z ∈ draws (M^𝓹) m t n ∧
    cartier (polar B*(X*(Y+jump B M z))) = 0

theorem at_point (hp : Placed B M K X Y x k) (hb : B.Monic) (hm : M.Monic)
    (hc : cartier (polar B*K)=0) (hl : (x+k)/𝓹=l) (hy : Y ∈ outer B n u)
    (m t : ℕ) :
    (∑ f ∈ modes l, sampleTone B M f (raw B m t n u) X Y) =
      if Y ∈ draws (M^𝓹) m t n ∧ cartier (polar B*(X*Y)) = 0 then (𝓺:ℂ)^l else 0 := by
  obtain ⟨T,ht,he,hf⟩ := hp.evaluation hb hm hc hl
  simp only [sampleTone,hf,← mul_sum,sum_modes ht,he,mul_eq_zero,or_iff_right hb.ne_zero,
    or_iff_right hm.ne_zero,raw,inner,mem_filter,hy,true_and]
  by_cases hz : T = 0 <;> by_cases h : Y ∈ draws (M^𝓹) m t n <;> simp [hz,h]

theorem hits_eq (hp : Placed B M K X Y x k) (hb : B.Monic) (hm : M.Monic)
    (hc : cartier (polar B*K)=0) (hl : (x+k)/𝓹=l) (hx : monicAt x X)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hy : Y ∈ outer B n u) (m t : ℕ) :
    (∑ f ∈ modes l, part B M k f (raw B m t n u) X Y) =
      ((hits B M X Y m t n k).card:ℂ) * (𝓺:ℂ)^l := by
  unfold part stripe
  rw [sum_comm,← nsmul_eq_mul,← sum_const,hits,sum_filter]
  exact sum_congr rfl fun z hz => at_point (hp.shift hb hm hx hz) hb hm hc hl
    (jump_outer hb hm hn hy hz) m t

theorem base_eq (hp : Placed B M K X Y x k) (hb : B.Monic) (hm : M.Monic)
    (hc : cartier (polar B*K)=0) (hl : (x+k)/𝓹=l) (hx : monicAt x X)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hy : Y ∈ outer B n u) (m t : ℕ) :
    part B M k (quiet l) (baseline B m t n u) X Y =
      (𝓺:ℂ)^k * rate B m t n u := by
  unfold part stripe
  rw [← Nat.cast_pow,← card_vectors,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨T,ht,_,hf⟩ := (hp.shift hb hm hx hz).evaluation hb hm hc hl
  rw [sampleTone,hf,phase_one _ _ (quiet_eq ht),mul_one,baseline,
    ite_eq_left (jump_outer hb hm hn hy hz)]


theorem discrepancy_shift (B M X Y : Poly) (l : ℕ) (W : Table) (hz : Z ∈ vectors k) :
    discrepancySum B M k l W X (Y+jump B M Z) = discrepancySum B M k l W X Y := by
  exact sum_congr rfl fun _ _ => stripe_shift hz _ _ _ _

theorem Dimensions.exact_count (d : Dimensions M j x n k l G m t U)
    (hp : Placed B M K X Y x k) (hb : B.Monic)
    (hc : cartier (polar B*K)=0) (hx : monicAt x X) (hs : Squarefree X)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hy : Y ∈ outer B n u) :
    discrepancySum B M k l (weights M x n k l G m t u) X Y =
      ((hits B M X Y m t n k).card:ℂ) * (𝓺:ℂ)^l - (𝓺:ℂ)^k * rate B m t n u := by
  have he (f) (hf : f ∈ modes l) :
      part B M k f (weights M x n k l G m t u B f) X Y =
      part B M k f (raw B m t n u) X Y -
        if f=quiet l then (𝓺:ℂ)^k * rate B m t n u else 0 := by
    by_cases hq : f=quiet l
    · subst f
      rw [weights,ite_eq_left rfl,ite_eq_left rfl,centered,part_sub,
        base_eq hp hb d.monic hc d.dual hx hn hy]
    rw [ite_eq_right hq,sub_zero,d.read hb hf hq hx hs]
  rw [discrepancySum,sum_congr rfl he,sum_sub_distrib,hits_eq hp hb d.monic hc d.dual hx hn hy]
  simp [quiet_mem]

theorem Dimensions.error (d : Dimensions M j x n k l G m t U)
    (hp : Placed B M K X Y x k) (hb : B.Monic)
    (hc : cartier (polar B*K)=0) (hx : monicAt x X) (hs : Squarefree X)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hy : Y ∈ outer B n u) :
    (𝓺:ℝ)^k * rate B m t n u ≤ ((hits B M X Y m t n k).card:ℝ) * (𝓺:ℝ)^l +
      ‖discrepancySum B M k l (weights M x n k l G m t u) X Y‖ := by
  rw [d.exact_count hp hb hc hx hs hn hy]
  have he : ((hits B M X Y m t n k).card:ℂ) * (𝓺:ℂ)^l - (𝓺:ℂ)^k * rate B m t n u =
      (((hits B M X Y m t n k).card:ℝ) * (𝓺:ℝ)^l - (𝓺:ℝ)^k * rate B m t n u : ℝ) := by
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,← sub_le_iff_le_add']
  exact le_abs_self _

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
For fixed coprime X solve the two digit conditions with the full
finite modulus B² I. They force the first-order equation on Y.
-/

open Windows

variable {B M K X Y Z U T : Poly} {x n j N k a b w h m t : ℕ}

structure Center (B : Poly) (N : ℕ) (K : Poly) : Prop where
  size : monicAt N K
  valid : cartier (polar B*K)=0
  unit : IsCoprime B K

def products (B M K : Poly) (N j a : ℕ) :=
  (criticalClass B (B^2*M^𝓹) K N (N-j-(B^2*M^𝓹).natDegree)).filter (regularSample B a)

theorem products_sub (B M K : Poly) (N j a : ℕ) :
    products B M K N j a ⊆ monics N := (filter_subset _ _).trans (filter_subset _ _)

theorem Placed.low (hp : Placed B M K X Y x k) : B ∣ X*Y-K :=
  (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _).trans hp.1

theorem Placed.key (hp : Placed B M K X Y x k) :
    AdjoinRoot.mk B (X*Y) = AdjoinRoot.mk B K := AdjoinRoot.mk_eq_mk.mpr hp.low

theorem Placed.unit (hp : Placed B M K X Y x k) (hc : IsCoprime B K) : IsCoprime B Y :=
  (IsCoprime.mul_right_iff.mp (isCoprime_transfer hc.symm
    (show B ∣ K-X*Y by rw [← neg_sub];exact dvd_neg.mpr hp.low)).symm).2

theorem Placed.jet (hp : Placed B M K X Y x k) (hb : B.Monic) (hs : Squarefree B)
    (hd : dual B 0 T) (hc : cartier (polar B*K)=0)
    (hx : IsCoprime B X) (hj : Critical.jet B U X) : Critical.jet B (T-U) Y := by
  have hh : Critical.jet B T (X*Y) := by
    have h₂ : B^2 ∣ X*Y-K := (dvd_mul_right _ _).trans hp.1
    obtain ⟨z,hz⟩ := h₂
    have h := (jet_square_multiple B T z).add (jet_of_cartier hb hs hd hc)
    rwa [← hz,sub_add_cancel] at h
  apply hx.dvd_of_dvd_mul_left
  rw [show X*(derivative Y-(T-U)*Y) = derivative (X*Y)-T*(X*Y)-
    (derivative X-U*X)*Y by rw [derivative_mul];ring]
  exact dvd_sub hh (dvd_mul_of_dvd_left hj _)

theorem place_center (hb : B.Monic) (hm : M.Monic)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hc : Center B (x+n) K)
    (hx : monicAt x X) (he : IsCoprime B X) (hi : IsCoprime M X) :
    ∃ Y, Placed B M K X Y x k ∧ Y ∈ outer B n (digits (M^𝓹) j Y) := by
  obtain ⟨Y,hY⟩ := digits_origin ((hb.pow 2).mul (hm.pow 𝓹)).ne_zero
    hx.1.ne_zero (he.pow_left.mul_left hi.pow_left) K k
  rw [hx.2] at hY
  have hp : Placed B M K X Y x k := hY
  have hz := monic_of_digits hc.size (by omega) hY
  rw [← hx.2] at hz
  exact ⟨Y,hp,mem_outer.mpr ⟨monic_right hx.1 hz,rfl,hp.unit hc.unit⟩⟩

theorem Placed.monics (hp : Placed B M K X Y x k)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hc : Center B (x+n) K) :
    monicAt (x+n) (X*Y) :=
  monic_of_digits hc.size (by omega) hp

theorem count_products (hp : Placed B M K X Y x k)
    (hb : B.Monic) (hm : M.Monic)
    (hn : j+(B^2*M^𝓹).natDegree+k=n) (hc : Center B (x+n) K)
    (hx : monicAt x X) (he : IsCoprime B X) (ha : smoothAt a X)
    (hf : Fit m t n) (ht : cap m t ≤ a) :
    (hits B M X Y m t n k).card ≤ ((products B M K (x+n) j a).filter (X ∣ ·)).card := by
  apply card_le_card_of_injOn (fun z => X*(Y+jump B M z))
  · intro z hz
    obtain ⟨hz,hs,hg⟩ := mem_filter.mp hz
    have hp' := hp.shift hb hm hx hz
    have hl : x+n-j-(B^2*M^𝓹).natDegree=x+k := by omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_monics.mpr (hp'.monics hn hc),?_,hg⟩,
      he.mul_right (hp'.unit hc.unit),ha.mul ((draw_smooth hf hs).mono ht)⟩,dvd_mul_right _ _⟩
    rw [hl]
    exact hp'
  · intro z _ z' _ h
    exact mul_left_cancel₀ ((hb.pow 2).mul (hm.pow 𝓹)).ne_zero
      (add_left_cancel (mul_left_cancel₀ hx.1.ne_zero h))

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Discard the left factors in unbalanced first-order classes and
those sharing a prime with the modulus.
-/

open Windows

variable {B M X : Poly} {b w e y m t : ℕ} {A : Family b e}

def moduli (b y : ℕ) :=
  (monics b).filter fun B => Squarefree B ∧ rough y B

structure Complete (A : Family b e) (y : ℕ) : Prop where
  all : A.mods = moduli b y
  short : ∀ B ∈ A.mods, A.center B ∈ vectors B.natDegree
  both : ∀ B ∈ A.mods, ∀ u ∈ vectors B.natDegree, Both B (A.center B) u e → u ∈ A.sets B

theorem complete_family (b e y : ℕ) : ∃ A : Family b e, Complete A y := by
  have hh (B) (hb : B ∈ moduli b y) := dual_center
    (mem_monics.mp (mem_filter.mp hb).1).1 (mem_filter.mp hb).2.1
  choose! T hT hd using hh
  let A : Family b e :=
    { mods := moduli b y
      sets := fun B => (vectors B.natDegree).filter fun u => Both B (T B) u e
      center := T
      standard := filter_subset _ _
      free := fun _ hb => (mem_filter.mp hb).2.1
      matchAt := hd
      params := fun _ h => by rw [(mem_monics.mp (mem_filter.mp h).1).2];exact filter_subset _ _
      balanced := fun _ _ _ hu => (mem_filter.mp hu).2 }
  exact ⟨A,rfl,hT,fun _ _ _ hu hh => mem_filter.mpr ⟨hu,hh⟩⟩

theorem Complete.rough (p : Complete A y) (hb : B ∈ A.mods) : OddGoldbach.rough y B := by
  rw [p.all] at hb
  exact (mem_filter.mp hb).2.2

def selected (A : Family b e) (B : Poly) (w m t : ℕ) :=
  (leftPool B m t (b+w)).filter fun X => ∃ u ∈ A.sets B, jet B u X

theorem selected_spec (hf : Fit m t (b+w)) (hm : M.Monic) (ht : M.natDegree < t)
    (hx : X ∈ selected A B w m t) :
    monicAt (b+w) X ∧ Squarefree X ∧ IsCoprime B X ∧ IsCoprime M X ∧
    smoothAt (cap m t) X ∧ ∀ a < t, rough a X := by
  obtain ⟨hx,hb⟩ := mem_filter.mp (mem_filter.mp hx).1
  have h := sample_property hf residual_primes hx
  exact ⟨h.1,sample_squarefree hf hx,hb,(rough_small (sample_rough hf hx ht)
    hm le_rfl).symm,h.2,fun _ ha => sample_rough hf hx ha⟩

theorem Complete.left_cover (p : Complete A y) (hb : B ∈ A.mods) (hf : Fit m t (b+w)) :
    leftPool B m t (b+w) ⊆ selected A B w m t ∪ badMonics B (A.center B) e w := by
  intro X hx
  have hB := A.monic hb
  obtain ⟨hx',hc⟩ := mem_filter.mp hx
  obtain ⟨u,hu,hj⟩ := parameter_exists hB.1.ne_zero hc
  by_cases h : Both B (A.center B) u e
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,u,p.both B hb u hu h,hj⟩)
  refine mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,
    mem_monicJet.mpr ⟨?_,hj⟩⟩)
  rw [hB.2]
  exact (sample_property hf residual_primes hx').1

def leftLoss (b y : ℕ) := b*(2*2^(b/(y+1))*𝓺+1)

theorem Complete.left_loss (p : Complete A y) (hb : B ∈ A.mods)
    (he : y ≤ e) (hw : y ≤ w) :
    (badMonics B (A.center B) e w).card + B.natDegree*𝓺^(b+w-y) ≤
      leftLoss b y * 𝓺^(b+w-y) := by
  have hB := A.monic hb
  have hd : (monicDivs B).card ≤ 2^(b/(y+1)) := by
    rw [← hB.2]
    apply rough_divisors hB.1.ne_zero
    intro D hD
    obtain ⟨hm,hdiv⟩ := (mem_monicDivs hB.1.ne_zero).mp hD
    exact ⟨hm,hdiv,fun P hp hh => p.rough hb P hp (hh.trans hdiv)⟩
  have h := bad_monics_count hB.1 (A.free B hb) (p.short B hb) (A.matchAt B hb) e w
  rw [hB.2] at h ⊢
  unfold leftLoss
  rw [mul_add,mul_one,add_mul]
  refine Nat.add_le_add_right (h.trans ?_) _
  calc
    _ ≤ b*(2*2^(b/(y+1))*𝓺^(1+(b+w-y))) := by
      gcongr
      · exact Nat.sub_le _ _
      · omega
    _ = _ := by rw [pow_add,pow_one];ring

theorem Complete.left_lower (p : Complete A y) (hb : B ∈ A.mods) (hf : Fit m t (b+w))
    (he : y ≤ e) (hw : y ≤ w) (hcost : 2*leftPrice m t * leftLoss b y ≤ 𝓺^y) :
    𝓺^(b+w) ≤ 2*leftPrice m t * (selected A B w m t).card := by
  have h := left_floor (A.monic hb).1 (p.rough hb) hf
  have h₁ := (card_le_card (p.left_cover hb hf)).trans (card_union_le _ _)
  have h₂ := p.left_loss hb he hw
  have h₃ := Nat.mul_le_mul_right (𝓺^(b+w-y)) hcost
  rw [mul_assoc _ (leftLoss _ _),mul_assoc 2,← pow_add,Nat.add_sub_of_le (by omega : y ≤ b+w)] at h₃
  have h₄ : 𝓺^(b+w) ≤ leftPrice m t * ((selected A B w m t).card + leftLoss b y * 𝓺^(b+w-y)) :=
    h.trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_add] at h₄
  rw [mul_assoc]
  omega

end
end OddGoldbach.Critical.Wide

end
